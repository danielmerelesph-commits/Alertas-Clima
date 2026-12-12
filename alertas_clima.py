"""
Bot de clima para guardavidas (Posadas, Misiones) con datos oficiales del
Servicio Meteorologico Nacional (SMN).

Fuentes (las dos son publicas y oficiales del SMN):
  1. Alertas meteorologicas en formato CAP (ssl.smn.gob.ar), para cualquier zona de Misiones.
  2. Pronostico del modelo numerico WRF del SMN (datos abiertos en AWS, resolucion 4 km):
     temperatura, viento y lluvia hora por hora para 9 puntos que cubren toda Misiones.

Uso:
    export TELEGRAM_TOKEN="123456:ABC..."
    export TELEGRAM_CHAT_ID="-1005841011134"
    python alertas_clima.py                                # revisa alertas oficiales
    python alertas_clima.py --pronostico                   # pronostico del dia (8 AM)
    python alertas_clima.py --pronostico --actualizacion   # actualizacion (13 hs)
    python alertas_clima.py --test                         # mensaje de prueba + diagnostico
    python alertas_clima.py --diagnostico                  # solo diagnostico (no manda nada)

El pronostico necesita:  pip install netCDF4 numpy
"""

import hashlib
import json
import os
import re
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from html import escape
from math import cos, radians, sqrt
from pathlib import Path

# ---------- Configuracion ----------
NOMBRE_LUGAR = "Misiones"

# Puntos del pronostico (nombre, latitud, longitud), ordenados de mayor a menor cantidad de
# habitantes (poblacion de cada municipio, Censo 2022 / IPEC Misiones). Posadas debe ir primero:
# es el punto de referencia de las alertas. Con estos 9 puntos, cualquier lugar de la provincia
# queda a menos de ~60 km de uno de ellos.
PUNTOS = [
    ("Posadas", -27.367, -55.897),               # 328.879 hab.
    ("Oberá", -27.487, -55.120),                 # 77.803
    ("Eldorado", -26.400, -54.640),              # 75.692
    ("Puerto Iguazú", -25.600, -54.580),         # 54.903
    ("El Soberbio", -27.300, -54.200),           # 27.166
    ("San Pedro", -26.617, -54.117),             # 26.762
    ("Aristóbulo del Valle", -27.100, -54.900),  # 20.475
    ("San Javier", -27.870, -55.140),            # 15.557
    ("San Antonio", -26.067, -53.733),           # municipio chico (no encontre la cifra exacta)
]
MAX_CARACTERES_MENSAJE = 3600        # si el pronostico es mas largo, se divide en varios mensajes
ARCHIVO_ESTADO = Path(__file__).with_name("ultimos_avisos.json")

# Alertas oficiales (CAP)
FEEDS_SMN = [
    "https://ssl.smn.gob.ar/CAP/AR.php",
    "https://ssl.smn.gob.ar/feeds/CAP/avisocortoplazo/rss_acpCAP.xml",
]
MAX_ALERTAS_SMN_A_LEER = 40
PALABRAS_ZONA = ("misiones", "posadas")
URL_ALERTAS_SMN = "https://www.smn.gob.ar/alertas"

# Pronostico: modelo WRF del SMN en datos abiertos de AWS
BUCKET_WRF = "https://smn-ar-wrf.s3-us-west-2.amazonaws.com"
VARIABLES = ("T2", "HR2", "magViento10", "dirViento10", "PP")
BLOQUES = (("Mañana", 6, 12), ("Tarde", 12, 19), ("Noche", 19, 24))  # horas locales
# -----------------------------------

TOKEN = os.environ.get("TELEGRAM_TOKEN")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID")

NS = {"cap": "urn:oasis:names:tc:emergency:cap:1.2"}
CABECERAS = {"User-Agent": "Mozilla/5.0 (alertas-clima-guardavidas)"}
SEVERIDAD = {"Minor": "Leve", "Moderate": "Moderada", "Severe": "Severa", "Extreme": "Extrema"}
UTC = timezone.utc
HUSO_ARG = timezone(timedelta(hours=-3))


# ======================= Utilidades =======================

def descargar(url, cabeceras=None):
    req = urllib.request.Request(url, headers={**CABECERAS, **(cabeceras or {})})
    with urllib.request.urlopen(req, timeout=25) as r:
        return r.read().decode("utf-8", errors="replace")


def enviar_telegram(texto, html=False):
    url = f"https://api.telegram.org/bot{TOKEN}/sendMessage"
    campos = {"chat_id": CHAT_ID, "text": texto[:4000]}
    if html:
        campos["parse_mode"] = "HTML"      # solo para negritas en el pronostico
    datos = urllib.parse.urlencode(campos).encode()
    with urllib.request.urlopen(url, data=datos, timeout=20) as r:
        r.read()


def cargar_estado():
    try:
        return json.loads(ARCHIVO_ESTADO.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def guardar_estado(estado):
    ARCHIVO_ESTADO.write_text(json.dumps(estado))


# ======================= Alertas oficiales (CAP) =======================

def punto_en_poligono(lat, lon, puntos):
    dentro = False
    j = len(puntos) - 1
    for i in range(len(puntos)):
        lat_i, lon_i = puntos[i]
        lat_j, lon_j = puntos[j]
        if (lat_i > lat) != (lat_j > lat):
            lon_cruce = (lon_j - lon_i) * (lat - lat_i) / (lat_j - lat_i) + lon_i
            if lon < lon_cruce:
                dentro = not dentro
        j = i
    return dentro


def parsear_poligono(texto):
    puntos = []
    for par in texto.split():
        try:
            la, lo = par.split(",")
            puntos.append((float(la), float(lo)))
        except ValueError:
            continue
    return puntos


def _texto(elem, etiqueta):
    e = elem.find(f"cap:{etiqueta}", NS)
    return (e.text or "").strip() if e is not None and e.text else ""


def _fecha(iso):
    try:
        return datetime.fromisoformat(iso)
    except ValueError:
        return None


def _fecha_corta(iso):
    f = _fecha(iso)
    return f.strftime("%d/%m %H:%M") if f else ""


# Contorno APROXIMADO de Misiones (lat, lon). Sirve para saber si un aviso del SMN toca la provincia
# y a que zona (area alrededor de cada punto del pronostico) afecta.
CONTORNO_MISIONES = [
    (-27.55, -55.90), (-28.00, -55.62), (-28.15, -55.05), (-27.87, -55.05), (-27.58, -54.60),
    (-27.30, -54.10), (-27.15, -53.75), (-26.60, -53.65), (-26.20, -53.62), (-25.80, -53.75),
    (-25.55, -53.95), (-25.50, -54.55), (-25.60, -54.60), (-25.97, -54.60), (-26.40, -54.68),
    (-26.80, -55.05), (-27.26, -55.55), (-27.37, -55.97),
]
_CELDAS = None


def _punto_cercano(lat, lon):
    """Indice del punto de PUNTOS mas cercano a (lat, lon)."""
    mejor, k_mejor = None, 0
    for k, (_, plat, plon) in enumerate(PUNTOS):
        d = (lat - plat) ** 2 + ((lon - plon) * cos(radians(plat))) ** 2
        if mejor is None or d < mejor:
            mejor, k_mejor = d, k
    return k_mejor


def _celdas():
    """Celdas de ~5 km dentro de Misiones, cada una asignada a su punto de pronostico mas cercano."""
    global _CELDAS
    if _CELDAS is None:
        celdas = []
        for i in range(60):
            lat = -28.30 + 0.05 * i
            for j in range(54):
                lon = -56.10 + 0.05 * j
                if punto_en_poligono(lat, lon, CONTORNO_MISIONES):
                    celdas.append((lat, lon, _punto_cercano(lat, lon)))
        _CELDAS = celdas
    return _CELDAS


def zonas_en_poligono(puntos):
    """{punto: fraccion de su zona cubierta por el poligono del aviso} para los puntos tocados."""
    celdas = _celdas()
    lats = [p[0] for p in puntos]
    lons = [p[1] for p in puntos]
    lat0, lat1, lon0, lon1 = min(lats), max(lats), min(lons), max(lons)
    total = [0] * len(PUNTOS)
    dentro = [0] * len(PUNTOS)
    for la, lo, k in celdas:
        total[k] += 1
        if lat0 <= la <= lat1 and lon0 <= lo <= lon1 and punto_en_poligono(la, lo, puntos):
            dentro[k] += 1
    zonas = {PUNTOS[k][0]: dentro[k] / total[k] for k in range(len(PUNTOS)) if dentro[k] and total[k]}
    if not zonas:                       # poligono chico: se usan sus vertices
        for la, lo in puntos:
            if punto_en_poligono(la, lo, CONTORNO_MISIONES):
                nombre = PUNTOS[_punto_cercano(la, lo)][0]
                zonas[nombre] = max(zonas.get(nombre, 0), 0.1)
    return zonas


def texto_zonas(zonas):
    """Lista de zonas alcanzadas (cada zona es el area que rodea a un punto del pronostico)."""
    if not zonas:
        return ""
    if all(zonas.get(n, 0) >= 0.5 for n, _, _ in PUNTOS):
        return "toda Misiones"
    partes = [n if zonas[n] >= 0.5 else f"{n} (parcial)" for n, _, _ in PUNTOS if n in zonas]
    return ", ".join(partes)


URGENCIA = {"Immediate": "inmediata", "Expected": "esperada", "Future": "futura", "Past": "pasada"}
CERTEZA = {"Observed": "observado", "Likely": "probable", "Possible": "posible", "Unlikely": "poco probable"}

ETIQUETAS_CAP_VISTAS = set()   # campos que el SMN incluye en sus alertas (se muestran en el diagnostico)
PARAMETROS_CAP_VISTOS = {}


def _local(etiqueta):
    return etiqueta.split("}")[-1]


def leer_cap(xml_texto):
    """Alertas vigentes de un archivo CAP que afectan a alguna zona de Misiones."""
    try:
        raiz = ET.fromstring(xml_texto)
    except ET.ParseError:
        return []
    if not raiz.tag.endswith("}alert") and raiz.tag != "alert":
        return []
    if _texto(raiz, "status") != "Actual" or _texto(raiz, "msgType") == "Cancel":
        return []

    ident = _texto(raiz, "identifier")
    ahora = datetime.now(UTC)
    resultado = []

    for info in raiz.findall("cap:info", NS):
        expira = _fecha(_texto(info, "expires"))
        if expira and expira.tzinfo and expira < ahora:
            continue

        for hijo in info:
            ETIQUETAS_CAP_VISTAS.add(_local(hijo.tag))
        for par in info.findall("cap:parameter", NS):
            PARAMETROS_CAP_VISTOS[_texto(par, "valueName")] = _texto(par, "value")

        afecta = False
        zonas = {}
        for area in info.findall("cap:area", NS):
            nombre = _texto(area, "areaDesc").lower()
            if any(p in nombre for p in PALABRAS_ZONA):
                afecta = True
            for pol in area.findall("cap:polygon", NS):
                puntos = parsear_poligono(pol.text or "")
                if len(puntos) >= 3:
                    for n, f in zonas_en_poligono(puntos).items():
                        zonas[n] = max(zonas.get(n, 0), f)
        if zonas:
            afecta = True
        if not afecta:
            continue

        resultado.append({
            "id": ident,
            "evento": _texto(info, "event") or "Alerta",
            "severidad": SEVERIDAD.get(_texto(info, "severity"), _texto(info, "severity")),
            "titulo": _texto(info, "headline"),
            "descripcion": _texto(info, "description"),
            "zonas": zonas,
            "urgencia": URGENCIA.get(_texto(info, "urgency"), ""),
            "certeza": CERTEZA.get(_texto(info, "certainty"), ""),
            "instruccion": _texto(info, "instruction"),   # recomendaciones, si el SMN las incluye
            "web": _texto(info, "web"),
            "desde_iso": _texto(info, "onset"),
            "hasta_iso": expira.isoformat() if expira else "",
        })
    return resultado


DIAS_CORTOS = ("Lun", "Mar", "Mié", "Jue", "Vie", "Sáb", "Dom")


def _a_local(iso):
    f = _fecha(iso) if iso else None
    if f and f.tzinfo:
        f = f.astimezone(HUSO_ARG)
    return f


def consolidar_vigencias(intervalos):
    """Junta tramos que se superponen o son seguidos. Recibe [(desde_iso, hasta_iso)]; devuelve [(inicio, fin)]."""
    tramos = []
    for desde, hasta in intervalos:
        ini, fin = _a_local(desde), _a_local(hasta)
        if ini or fin:
            tramos.append((ini or fin, fin or ini))
    tramos.sort(key=lambda t: t[0])
    unidos = []
    for ini, fin in tramos:
        if unidos and ini <= unidos[-1][1] + timedelta(minutes=2):
            unidos[-1] = (unidos[-1][0], max(unidos[-1][1], fin))
        else:
            unidos.append((ini, fin))
    return unidos


def texto_periodo(ini, fin):
    """'Dom 13/12 21:00 → Lun 14/12 20:59' (si es el mismo dia, 'Dom 13/12 09:00 → 14:59')."""
    primero = f"{DIAS_CORTOS[ini.weekday()]} {ini:%d/%m} {ini:%H:%M}"
    if ini.date() == fin.date():
        return f"{primero} → {fin:%H:%M}"
    return f"{primero} → {DIAS_CORTOS[fin.weekday()]} {fin:%d/%m} {fin:%H:%M}"


def separar_numeradas(texto):
    """Parte '1- ... 2- ... 3- ...' en una lista de pasos. None si el texto no es una enumeracion."""
    t = " ".join(texto.split())
    marcas, esperado = [], 1
    for m in re.finditer(r"(?<![\w/.,])(\d{1,2})\s*[-–.)]\s+(?=\S)", t):
        if int(m.group(1)) == esperado:
            marcas.append(m)
            esperado += 1
    if len(marcas) < 2:
        return None
    pasos = []
    previo = t[:marcas[0].start()].strip()
    for k, m in enumerate(marcas):
        fin = marcas[k + 1].start() if k + 1 < len(marcas) else len(t)
        paso = t[m.end():fin].strip()
        if paso and paso[-1] not in ".!?;:":
            paso += "."
        pasos.append(paso)
    return previo, pasos


def oraciones(texto):
    """Texto de corrido, una oracion por renglon (el SMN corta las lineas a mitad de frase)."""
    t = " ".join(texto.split())
    return re.split(r"(?<=[.!?])\s+(?=[A-ZÁÉÍÓÚÑ¡¿0-9])", t)


def mensaje_alerta(a, periodos, zonas):
    """Texto (HTML) de una alerta. 'periodos' = tramos horarios ya consolidados."""
    encabezado = [f"🚨 <b>ALERTA OFICIAL SMN: {escape(a['evento'])}</b> (severidad {escape(a['severidad'])})"]
    if a["titulo"] and a["titulo"].strip().lower() != a["evento"].strip().lower():
        encabezado.append(escape(a["titulo"]))
    detalle = []
    if a["certeza"]:
        detalle.append(f"Certeza: {a['certeza']}")
    if a["urgencia"]:
        detalle.append(f"Urgencia: {a['urgencia']}")
    if detalle:
        encabezado.append(" · ".join(detalle))
    if zonas:
        encabezado.append(f"📍 <b>Zonas afectadas:</b> {escape(texto_zonas(zonas))}")
    if len(periodos) == 1:
        encabezado.append(f"🕐 <b>Cuándo:</b> {periodos[0]}")
    elif periodos:
        encabezado.append("🕐 <b>Cuándo:</b>")
        encabezado += [f"• {p}" for p in periodos]

    secciones = ["\n".join(encabezado)]
    if a["descripcion"]:
        secciones.append("⚠️ <b>Qué informa el SMN:</b>\n" + "\n".join(escape(o) for o in oraciones(a["descripcion"][:700])))
    if a["instruccion"]:
        pasos = separar_numeradas(a["instruccion"][:1200])
        if pasos:
            previo, lista = pasos
            lineas = ([escape(previo)] if previo else []) + [f"{n}. {escape(p)}" for n, p in enumerate(lista, 1)]
        else:
            lineas = [escape(o) for o in oraciones(a["instruccion"][:1200])]
        secciones.append("✅ <b>Recomendaciones del SMN:</b>\n" + "\n".join(lineas))
    enlace = a["web"] if a["web"].startswith("http") else URL_ALERTAS_SMN
    secciones.append(f"Más info: {escape(enlace)}")
    return "\n\n".join(secciones)


def alertas_smn():
    """Alertas oficiales vigentes para Misiones: lista de {'ids': [...], 'mensaje': texto}.

    Si el SMN publica el mismo aviso en varios tramos horarios, se junta en un solo mensaje.
    """
    enlaces, directos = [], []
    for feed in FEEDS_SMN:
        try:
            texto = descargar(feed)
        except Exception as e:
            print(f"SMN alertas: no pude leer {feed} ({e})")
            continue
        muestra = " ".join(texto[:300].split())
        print(f"SMN alertas: {feed} -> {len(texto)} caracteres. Muestra: {muestra}")
        if "<alert" in texto[:2000] and "urn:oasis:names:tc:emergency:cap" in texto[:3000]:
            directos.append(texto)
        candidatos = re.findall(r"[^\s\"'<>=]*CAP_[^\s\"'<>]*?\.xml", texto)
        candidatos += re.findall(r"<link[^>]*>\s*(?:<!\[CDATA\[)?\s*([^<\s\]]+)", texto)
        candidatos += re.findall(r"<link[^>]+href=[\"']([^\"']+)", texto)
        candidatos += re.findall(r"<guid[^>]*>\s*(?:<!\[CDATA\[)?\s*(https?://[^<\s\]]+)", texto)
        for c in candidatos:
            u = urllib.parse.urljoin(feed, c.strip())
            if u.startswith("http") and u != feed:
                enlaces.append(u)

    unicos = sorted(set(enlaces), key=lambda u: u.rsplit("/", 1)[-1], reverse=True)
    con_cap = [u for u in unicos if "CAP_" in u]
    otros = [u for u in unicos if "CAP_" not in u]
    enlaces = (con_cap + otros)[:MAX_ALERTAS_SMN_A_LEER]
    print(f"SMN alertas: {len(enlaces)} enlaces para revisar en los feeds ({len(con_cap)} con nombre CAP_).")

    cruda = []
    for texto in directos:
        cruda += leer_cap(texto)
    for url in enlaces:
        try:
            cruda += leer_cap(descargar(url))
        except Exception as e:
            print(f"SMN alertas: no pude leer {url} ({e})")

    # Junta los avisos identicos que solo difieren en el tramo horario
    grupos = {}
    for a in cruda:
        clave = (a["evento"], a["severidad"], a["titulo"], a["descripcion"], a["instruccion"])
        g = grupos.setdefault(clave, {"datos": a, "ids": [], "vigencias": [], "zonas": {}})
        if a["id"] not in g["ids"]:
            g["ids"].append(a["id"])
        g["vigencias"].append((a["desde_iso"], a["hasta_iso"]))
        for n, f in a["zonas"].items():
            g["zonas"][n] = max(g["zonas"].get(n, 0), f)

    resultado = []
    for g in grupos.values():
        periodos = consolidar_vigencias(g["vigencias"])
        resultado.append({
            "ids": g["ids"],
            "orden": periodos[0][0].isoformat() if periodos else "",
            "mensaje": mensaje_alerta(g["datos"], [texto_periodo(i, f) for i, f in periodos], g["zonas"]),
        })
    resultado.sort(key=lambda r: r["orden"])

    print(f"SMN alertas: {len(resultado)} alertas vigentes para Misiones.")
    return resultado


def revisar_alertas():
    try:
        grupos = alertas_smn()
    except Exception as e:
        print(f"SMN alertas: error inesperado ({e})")
        grupos = []

    ahora = time.time()
    estado = cargar_estado()
    estado = {k: v for k, v in estado.items() if ahora - v < 7 * 86400}

    nuevas = []
    for g in grupos:
        # Una alerta se publica una sola vez. Se vuelve a publicar solo si cambia lo que se lee
        # (por ejemplo, el SMN suma un tramo horario nuevo); si solo repite datos, no se avisa de nuevo.
        huella = "smnmsg:" + hashlib.sha1(g["mensaje"].encode("utf-8")).hexdigest()[:16]
        conocidos = [i for i in g["ids"] if "smn:" + i in estado]
        if huella not in estado:
            if len(conocidos) == len(g["ids"]):
                pass                                  # ya se habia publicado antes de este formato: no se repite
            else:
                texto = g["mensaje"]
                if conocidos:
                    texto = ("🔄 <b>Aviso actualizado:</b> el SMN agregó tramos horarios a una alerta ya publicada.\n\n"
                             + texto)
                nuevas.append(texto)
        estado[huella] = ahora
        for i in g["ids"]:
            estado["smn:" + i] = ahora

    if nuevas:
        enviar_telegram("⚠️ <b>ALERTA SMN - Misiones</b>\n\n" + "\n\n".join(nuevas), html=True)
        print(f"Enviadas {len(nuevas)} alertas.")
    else:
        print("Sin alertas nuevas.")
    guardar_estado(estado)


# ======================= Pronostico (modelo WRF del SMN) =======================

def url_wrf(ciclo, lead):
    """Archivo horario del modelo: ciclo (datetime UTC 00 o 12) y hora de pronostico."""
    return (f"{BUCKET_WRF}/DATA/WRF/DET/{ciclo:%Y/%m/%d/%H}/"
            f"WRFDETAR_01H_{ciclo:%Y%m%d_%H}_{lead:03d}.nc")


def instantes_locales(desde):
    """Horas locales (Argentina) de hoy desde 'desde' hasta las 24 (= 00 de manana)."""
    hoy = datetime.now(HUSO_ARG).date()
    base = datetime(hoy.year, hoy.month, hoy.day, tzinfo=HUSO_ARG)
    return [base + timedelta(hours=h) for h in range(desde, 25)]


def ciclos_candidatos(ahora_utc):
    """Ciclos 00 y 12 UTC, del mas reciente al mas viejo."""
    base = ahora_utc.replace(minute=0, second=0, microsecond=0)
    base = base.replace(hour=12 if base.hour >= 12 else 0)
    return [base - timedelta(hours=12 * k) for k in range(4)]


def lead_de(instante, ciclo):
    return int((instante.astimezone(UTC) - ciclo).total_seconds() // 3600)


def tamano_remoto(url):
    """Tamano en bytes si el archivo existe, None si no."""
    try:
        req = urllib.request.Request(url, method="HEAD", headers=CABECERAS)
        with urllib.request.urlopen(req, timeout=20) as r:
            return int(r.headers.get("Content-Length", 0))
    except Exception:
        return None


def elegir_ciclo(instantes):
    """Primer ciclo (el mas nuevo) que ya tiene publicadas todas las horas necesarias."""
    for ciclo in ciclos_candidatos(datetime.now(UTC)):
        leads = [lead_de(i, ciclo) for i in instantes]
        if min(leads) < 1 or max(leads) > 72:
            continue
        if tamano_remoto(url_wrf(ciclo, max(leads))) is not None:
            return ciclo, leads
    return None, None


def descargar_archivo(url, destino):
    req = urllib.request.Request(url, headers=CABECERAS)
    for intento in range(2):
        try:
            with urllib.request.urlopen(req, timeout=90) as r, open(destino, "wb") as f:
                while True:
                    bloque = r.read(1 << 20)
                    if not bloque:
                        break
                    f.write(bloque)
            return
        except Exception:
            if intento == 1:
                raise
            time.sleep(2)


def abrir_nc(ruta):
    try:
        import netCDF4
    except ImportError:
        import subprocess
        print("Instalando netCDF4 (solo la primera vez en cada ejecucion)...")
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "netCDF4", "numpy"], check=True)
        import netCDF4
    return netCDF4.Dataset(ruta)


def puntos_mas_cercanos(ds):
    """Para cada punto de PUNTOS: (fila, columna, lat, lon, distancia_km) de la celda mas cercana."""
    import numpy as np
    lat = np.ma.filled(ds.variables["lat"][:], np.nan).astype("float64")
    lon = np.ma.filled(ds.variables["lon"][:], np.nan).astype("float64")
    if lat.ndim == 3:
        lat, lon = lat[0], lon[0]
    resultado = []
    for _, plat, plon in PUNTOS:
        if lat.ndim == 1:                  # grilla regular
            j = int(np.nanargmin(np.abs(lat - plat)))
            i = int(np.nanargmin(np.abs(lon - plon)))
            d2 = (lat[j] - plat) ** 2 + ((lon[i] - plon) * cos(radians(plat))) ** 2
            resultado.append((j, i, float(lat[j]), float(lon[i]), 111.19 * sqrt(d2)))
        else:
            d = (lat - plat) ** 2 + ((lon - plon) * cos(radians(plat))) ** 2
            j, i = np.unravel_index(np.nanargmin(d), d.shape)
            resultado.append((int(j), int(i), float(lat[j, i]), float(lon[j, i]),
                              111.19 * sqrt(float(d[j, i]))))
    return resultado


def _valor(ds, nombre, j, i):
    import numpy as np
    v = ds.variables.get(nombre)
    if v is None:
        return None
    x = v[0, j, i] if v.ndim == 3 else v[j, i]
    f = float(np.ma.filled(x, np.nan))
    return None if f != f else f


def leer_instante(ruta, idx=None):
    """Valores de todos los puntos en un archivo: ({punto: {variable: valor}}, idx)."""
    ds = abrir_nc(ruta)
    try:
        if idx is None:
            idx = puntos_mas_cercanos(ds)
        datos = {}
        for (nombre, _, _), (j, i, *_) in zip(PUNTOS, idx):
            datos[nombre] = {v: _valor(ds, v, j, i) for v in VARIABLES}
        return datos, idx
    finally:
        ds.close()


def obtener_series(ciclo, leads):
    """Descarga los archivos horarios y devuelve {lead: {punto: valores}}.

    Las descargas van en paralelo, pero la lectura de los archivos NetCDF se hace de a uno
    en el hilo principal: la libreria netCDF4/HDF5 no es segura entre hilos (se cuelga).
    """
    resultados, idx = {}, None
    with tempfile.TemporaryDirectory() as tmp:
        def bajar(lead):
            ruta = os.path.join(tmp, f"{lead:03d}.nc")
            descargar_archivo(url_wrf(ciclo, lead), ruta)
            return ruta

        with ThreadPoolExecutor(max_workers=4) as ex:
            for lead, ruta in zip(leads, ex.map(bajar, leads)):
                try:
                    datos, idx = leer_instante(ruta, idx)
                finally:
                    if os.path.exists(ruta):
                        os.remove(ruta)
                resultados[lead] = datos
    return resultados, idx


def cardinal(grados):
    puntos = ("N", "NE", "E", "SE", "S", "SO", "O", "NO")
    return puntos[int((grados % 360 + 22.5) // 45) % 8]


def _num(x):
    return f"{x:.0f}"


def _rango(a, b):
    """'22–29' o '22' si ambos valores redondean igual."""
    return _num(a) if _num(a) == _num(b) else f"{_num(a)}–{_num(b)}"


def analizar_tramo(ini, fin, desde, por_hora):
    """Datos de un tramo del dia para un punto (dict), o None si ya paso / no hay datos."""
    inst = [por_hora[h] for h in range(max(ini, desde), fin) if h in por_hora]
    if not inst:
        return None
    temps = [d["T2"] for d in inst if d["T2"] is not None]
    vientos = [(d["magViento10"] * 3.6, d["dirViento10"]) for d in inst if d["magViento10"] is not None]
    lluvias = [por_hora[h]["PP"] for h in range(max(ini + 1, desde + 1), fin + 1)
               if h in por_hora and por_hora[h]["PP"] is not None]
    vmax, dmax = max(vientos, key=lambda x: x[0]) if vientos else (None, None)
    return {
        "tmin": min(temps) if temps else None,
        "tmax": max(temps) if temps else None,
        "vmin": min(v for v, _ in vientos) if vientos else None,
        "vmax": vmax,
        "dir": dmax,
        "lluvia": sum(lluvias),
        "lluvia_max": max(lluvias) if lluvias else 0.0,
    }


def analizar_punto(por_hora, desde):
    """Temperatura del dia y tramos restantes de un punto. None si no hay datos."""
    temps = [d["T2"] for h, d in por_hora.items() if h < 24 and d["T2"] is not None]
    tramos = []
    for nombre, ini, fin in BLOQUES:
        t = analizar_tramo(ini, fin, desde, por_hora)
        if t:
            t["nombre"] = nombre
            tramos.append(t)
    if not tramos:
        return None
    return {"tmin": min(temps) if temps else None, "tmax": max(temps) if temps else None, "tramos": tramos}


def _mm(x):
    return f"{x:.1f}" if x < 10 else f"{x:.0f}"


def texto_punto(nombre, info):
    """Bloque de un punto: titulo con la temperatura del dia y una linea por tramo."""
    titulo = f"<b>📍 {escape(nombre)}</b>"
    if info["tmin"] is not None:
        titulo += f" · {_rango(info['tmin'], info['tmax']).replace('–', ' a ')} °C"
    lineas = [titulo]
    for t in info["tramos"]:
        partes = []
        if t["tmin"] is not None:
            partes.append(f"{_rango(t['tmin'], t['tmax'])}°")
        if t["vmax"] is not None:
            viento = f"💨 {_rango(t['vmin'], t['vmax'])} km/h"
            if t["dir"] is not None:
                viento += f" del {cardinal(t['dir'])}"
            partes.append(viento)
        if t["lluvia"] >= 0.2:
            lluvia = f"🌧️ {_mm(t['lluvia'])} mm"
            if t["lluvia_max"] >= 5:
                lluvia += f" (máx. {t['lluvia_max']:.0f} mm/h)"
            partes.append(lluvia)
        lineas.append(f"{t['nombre']}: " + " · ".join(partes))
    return "\n".join(lineas)


def texto_resumen(infos):
    """Resumen de toda la provincia para leer de un vistazo (lluvia, viento y temperaturas)."""
    lineas = ["<b>Resumen</b>"]

    con_lluvia = []
    for nombre, info in infos.items():
        total = sum(t["lluvia"] for t in info["tramos"])
        if total >= 0.2:
            pico = max(info["tramos"], key=lambda t: t["lluvia"])
            con_lluvia.append(f"{escape(nombre)} {_mm(total)} mm ({pico['nombre'].lower()})")
    if con_lluvia:
        lineas.append("🌧️ Lluvia: " + ", ".join(con_lluvia))
    else:
        lineas.append("🌧️ Sin lluvia prevista en ningún punto")

    vientos = [(t["vmax"], t["dir"], nombre, t["nombre"])
               for nombre, info in infos.items() for t in info["tramos"] if t["vmax"] is not None]
    if vientos:
        v, d, nombre, tramo = max(vientos, key=lambda x: x[0])
        dirtxt = f" del {cardinal(d)}" if d is not None else ""
        lineas.append(f"💨 Viento más fuerte: {_num(v)} km/h{dirtxt} ({escape(nombre)}, {tramo.lower()})")

    con_temp = [(info["tmax"], info["tmin"], nombre) for nombre, info in infos.items()
                if info["tmax"] is not None]
    if con_temp:
        tmax, _, n_max = max(con_temp, key=lambda x: x[0])
        tmin, n_min = min(((i, n) for _, i, n in con_temp), key=lambda x: x[0])
        lineas.append(f"🌡️ Máx. {_num(tmax)} °C ({escape(n_max)}) · Mín. {_num(tmin)} °C ({escape(n_min)})")
    return "\n".join(lineas)


def armar_mensajes(series, leads, horas, ciclo, desde, actualizacion):
    """Lista de mensajes (normalmente uno; se divide si supera el limite de Telegram)."""
    hoy_txt = datetime.now(HUSO_ARG).strftime("%d/%m")
    if actualizacion:
        titulo = f"🔄 <b>Actualización del pronóstico del SMN</b> ({hoy_txt}, {desde} hs) - {NOMBRE_LUGAR}"
    else:
        titulo = f"📅 <b>Pronóstico del SMN para hoy</b> ({hoy_txt}) - {NOMBRE_LUGAR}"
    tramos = [f"{n} {max(ini, desde)}–{fin} h" for n, ini, fin in BLOQUES if fin > desde]
    encabezado = titulo + "\n" + " · ".join(tramos)

    infos = {}
    for nombre, _, _ in PUNTOS:          # el orden de PUNTOS es de mayor a menor cantidad de habitantes
        por_hora = {h: series[l][nombre] for h, l in zip(horas, leads)}
        info = analizar_punto(por_hora, desde)
        if info:
            infos[nombre] = info
    if not infos:
        return None

    pie = (f"Fuente: modelo numérico oficial del SMN (ciclo {ciclo:%H} UTC, 4 km). "
           "La lluvia solo aparece donde el modelo la prevé. Es un pronóstico de modelo: "
           "no incluye ráfagas ni probabilidad de tormenta.")

    mensajes, actual = [], encabezado + "\n\n" + texto_resumen(infos)
    cabecera_cont = titulo + " (continuación)"
    for nombre, info in infos.items():
        b = texto_punto(nombre, info)
        if len(actual) + len(b) + 2 > MAX_CARACTERES_MENSAJE:
            mensajes.append(actual)
            actual = cabecera_cont
        actual += "\n\n" + b
    mensajes.append(actual + "\n\n" + pie)
    return mensajes


def calcular_pronostico(actualizacion=False):
    """Devuelve la lista de mensajes del pronostico para todos los puntos."""
    ahora_arg = datetime.now(HUSO_ARG)
    desde = max(ahora_arg.hour, 6) if actualizacion else 6
    instantes = instantes_locales(desde)
    horas = list(range(desde, 25))

    ciclo, leads = elegir_ciclo(instantes)
    if ciclo is None:
        raise RuntimeError("No encontre un ciclo del modelo del SMN con todas las horas necesarias.")
    print(f"Pronostico: usando el ciclo {ciclo:%Y-%m-%d %H} UTC, horas {min(leads)} a {max(leads)}.")

    series, idx = obtener_series(ciclo, leads)
    for (nombre, _, _), (_, _, glat, glon, dist) in zip(PUNTOS, idx):
        print(f"Pronostico: {nombre}: celda del modelo a {dist:.1f} km (lat {glat:.3f}, lon {glon:.3f}).")
    mensajes = armar_mensajes(series, leads, horas, ciclo, desde, actualizacion)
    if not mensajes:
        raise RuntimeError("El modelo no devolvio datos utilizables para armar el pronostico.")
    return mensajes


def pronostico_diario(actualizacion=False):
    try:
        mensajes = calcular_pronostico(actualizacion)
    except Exception as e:
        print(f"Pronostico: {type(e).__name__}: {e}")
        sys.exit(1)

    try:
        vigentes = alertas_smn()
    except Exception:
        vigentes = {}
    if vigentes:
        mensajes[-1] += (f"\n\n⚠️ Hay {len(vigentes)} alerta(s) oficial(es) vigente(s) para Misiones. "
                         f"Más info: {URL_ALERTAS_SMN}")

    for k, mensaje in enumerate(mensajes):
        if k:
            time.sleep(1)
        enviar_telegram(mensaje, html=True)
    print(f"Pronostico enviado ({len(mensajes)} mensaje/s).")


# ======================= Diagnostico =======================

def diagnostico():
    """Muestra en el registro que datos entrega el SMN. No publica nada en el canal."""
    print("\n===== DIAGNOSTICO DE DATOS DEL SMN =====")

    print("\n[1] Modelo oficial del SMN en AWS (pronostico)")
    try:
        instantes = instantes_locales(6)
        ciclo, leads = elegir_ciclo(instantes)
        if ciclo is None:
            print("FALLO: no hay un ciclo del modelo con todas las horas necesarias.")
        else:
            print(f"OK: ciclo {ciclo:%Y-%m-%d %H} UTC, horas de pronostico {min(leads)} a {max(leads)}")
            url = url_wrf(ciclo, leads[0])
            tam = tamano_remoto(url)
            print(f"Archivo de ejemplo: {url} ({(tam or 0) / 1e6:.1f} MB)")
            with tempfile.TemporaryDirectory() as tmp:
                ruta = os.path.join(tmp, "ejemplo.nc")
                t0 = time.time()
                descargar_archivo(url, ruta)
                print(f"Descarga: {time.time() - t0:.1f} s")
                ds = abrir_nc(ruta)
                try:
                    print("Variables:", ", ".join(ds.variables.keys()))
                    print("Dimensiones:", {k: len(v) for k, v in ds.dimensions.items()})
                    idx = puntos_mas_cercanos(ds)
                    for (nombre, plat, plon), (j, i, glat, glon, dist) in zip(PUNTOS, idx):
                        vals = {v: _valor(ds, v, j, i) for v in VARIABLES}
                        print(f"{nombre} ({plat}, {plon}): celda a {dist:.1f} km (lat {glat:.3f}, lon {glon:.3f}) -> {vals}")
                finally:
                    ds.close()
            print("\n--- Asi quedaria el pronostico de las 8 ---")
            for m in calcular_pronostico(False):
                print(m)
                print("--- (fin del mensaje) ---")
    except (Exception, SystemExit) as e:
        print(f"FALLO: {type(e).__name__}: {e}")

    print("\n[2] Alertas oficiales (CAP)")
    try:
        for g in alertas_smn():
            print("---")
            print(g["mensaje"])
        print("Campos que el SMN incluye en sus alertas:", ", ".join(sorted(ETIQUETAS_CAP_VISTAS)) or "(ninguna alerta vigente para ver)")
        if PARAMETROS_CAP_VISTOS:
            print("Parametros extra de las alertas:", PARAMETROS_CAP_VISTOS)
    except Exception as e:
        print(f"FALLO: {e}")
    print("\n===== FIN DEL DIAGNOSTICO =====")


# ======================= Principal =======================

def main():
    try:
        sys.stdout.reconfigure(line_buffering=True)   # que el registro no se pierda si algo se cuelga
    except Exception:
        pass

    if "--diagnostico" in sys.argv:
        diagnostico()
        return

    if not TOKEN or not CHAT_ID:
        sys.exit("Faltan las variables TELEGRAM_TOKEN y TELEGRAM_CHAT_ID.")

    if "--test" in sys.argv:
        enviar_telegram("✅ Prueba: el bot de alertas del clima funciona.")
        print("Mensaje de prueba enviado.")
        diagnostico()
    elif "--pronostico" in sys.argv:
        pronostico_diario("--actualizacion" in sys.argv)
    else:
        revisar_alertas()


if __name__ == "__main__":
    main()
