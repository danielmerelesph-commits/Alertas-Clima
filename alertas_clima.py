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
    python alertas_clima.py --pronostico                   # pronostico del dia (8 AM, en silencio)
    python alertas_clima.py --pronostico --actualizacion   # version "actualizacion" (opcional)
    python alertas_clima.py --pronostico --forzar          # lo envia aunque ya se haya enviado hoy
    python alertas_clima.py --test                         # mensaje de prueba + diagnostico
    python alertas_clima.py --diagnostico                  # solo diagnostico (no manda nada)

Comandos (los administradores del canal le escriben al bot en un chat privado):
    /alertas  (o /estado)   revisa los avisos del SMN y te cuenta alertas encontradas y clima (no publica nada)
    /revisar                igual que /alertas, y ademas publica en el canal TODAS las alertas encontradas
    /publicar               solo publica en el canal las alertas encontradas (o /publicar 2 para una sola)
    /ceses                  muestra los ceses de alerta pendientes de publicar y los que estan en observacion
    /publicarcese 1         publica en el canal un cese pendiente (o /publicarcese todos)
    /descartarcese 1        descarta un cese pendiente sin publicarlo
    /simulacro              manda al canal un aviso de PRUEBA con sonido (pide confirmacion) para comprobar las notificaciones
Se atienden en la siguiente revision automatica de alertas.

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
PALABRAS_ZONA = ("misiones", "posadas", "oberá", "obera", "eldorado", "iguazú", "iguazu", "apóstoles", "apostoles",
                 "cainguás", "cainguas", "candelaria", "guaraní", "guarani", "montecarlo", "san ignacio",
                 "san javier", "leandro n. alem")
URL_ALERTAS_SMN = "https://www.smn.gob.ar/alertas"

# Pronostico: modelo WRF del SMN en datos abiertos de AWS
BUCKET_WRF = "https://smn-ar-wrf.s3-us-west-2.amazonaws.com"
VARIABLES = ("T2", "HR2", "magViento10", "dirViento10", "PP")
BLOQUES = (("Mañana", 6, 12), ("Tarde", 12, 19), ("Noche", 19, 24))  # horas locales
UMBRAL_VIENTO_FUERTE_KMH = 30      # se marca "viento fuerte" si el modelo prevé viento medio >= a esto
UMBRAL_LLUVIA_INTENSA_MMH = 10     # se marca "lluvia intensa" si el modelo prevé >= a esto en una hora
UMBRAL_LLUVIA_NOTABLE_MM = 1.0     # el pronóstico solo menciona lluvias de al menos estos milimetros en el dia
# Linea fija opcional para las alertas por tormenta (NO viene del SMN: tiene que salir del protocolo de los
# guardavidas). Vacia = no se muestra. Ejemplo: "Con tormenta eléctrica: fuera del agua."
LINEA_SEGURIDAD_TORMENTA = ""
RECORDATORIO_MINUTOS = 120         # se avisa que una alerta empieza cuando faltan hasta ~2 horas
VENTANA_ALERTAS_HORAS = 12         # solo se publican alertas activas o que empiezan dentro de estas horas
ESPERA_FIN_MINUTOS = 30            # el aviso de fin espera este tiempo, por si el SMN publica una alerta que continua
CONFIRMACION_FIN_MINUTOS = 10      # el fin se confirma con dos revisiones separadas por al menos este tiempo
AVISAR_CESES = False               # False: no se avisan ceses ni fines de alerta (se quito de los mensajes)
APROBAR_CESES = True               # (solo si AVISAR_CESES = True) el cese va primero a tu contacto y solo se publica si lo pedis
VENCER_CESE_PENDIENTE_HORAS = 48   # un cese pendiente que nadie responde se descarta pasado este tiempo
# Ids de Telegram a los que se avisa de un posible cese (separados por coma). Vacio = administradores del canal.
CONTACTOS_CESES = os.environ.get("TELEGRAM_CONTACTOS_CESES", "")
# Color de cada alerta del SMN segun la severidad del aviso (campo "severity" del CAP)
COLOR_ALERTA = {"Minor": ("⚪", "leve"), "Moderate": ("🟡", "amarilla"),
                "Severe": ("🟠", "naranja"), "Extreme": ("🔴", "roja")}
ORDEN_SEVERIDAD = {"Minor": 1, "Moderate": 2, "Severe": 3, "Extreme": 4}
# -----------------------------------

TOKEN = os.environ.get("TELEGRAM_TOKEN")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID")
# Monitor externo (por ejemplo healthchecks.io): si el bot deja de avisar que funciona, el monitor te avisa a vos.
MONITOR_ALERTAS = os.environ.get("HEALTHCHECK_ALERTAS", "")
MONITOR_PRONOSTICO = os.environ.get("HEALTHCHECK_PRONOSTICO", "")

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


def enviar_telegram(texto, html=False, silencioso=False, chat_id=None):
    url = f"https://api.telegram.org/bot{TOKEN}/sendMessage"
    campos = {"chat_id": chat_id or CHAT_ID, "text": texto[:4000]}
    if html:
        campos["parse_mode"] = "HTML"      # negritas
    if silencioso:
        campos["disable_notification"] = "true"   # llega sin sonido (pronostico de rutina)
    campos["disable_web_page_preview"] = "true"   # el enlace se puede tocar, pero no agranda el mensaje con una tarjeta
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
    """Localidades alcanzadas (cada una representa la zona que la rodea): 'A, B · parcial: C, D' o 'toda Misiones'."""
    if not zonas:
        return ""
    if all(zonas.get(n, 0) >= 0.5 for n, _, _ in PUNTOS):
        return "toda Misiones"
    completas = [n for n, _, _ in PUNTOS if zonas.get(n, 0) >= 0.5]
    parciales = [n for n, _, _ in PUNTOS if n in zonas and zonas[n] < 0.5]
    partes = []
    if completas:
        partes.append(", ".join(completas))
    if parciales:
        partes.append("parcial: " + ", ".join(parciales))
    return " · ".join(partes)


URGENCIA = {"Immediate": "inmediata", "Expected": "esperada", "Future": "futura", "Past": "pasada"}
CERTEZA = {"Observed": "observado", "Likely": "probable", "Possible": "posible", "Unlikely": "poco probable"}

CANCELADOS_VISTOS = set()   # avisos que el SMN cancelo de forma explicita (ceses)
RESUMEN_CAP = {"archivos": 0, "vencidas": 0, "otra_zona": 0, "otros": 0, "ilegibles": 0}   # que descarto la ultima consulta
ETIQUETAS_RAIZ_VISTAS = set()  # campos de la raiz de cada aviso (para el diagnostico)
ETIQUETAS_CAP_VISTAS = set()   # campos que el SMN incluye en sus alertas (se muestran en el diagnostico)
PARAMETROS_CAP_VISTOS = {}


def _local(etiqueta):
    return etiqueta.split("}")[-1]


def leer_cap(xml_texto, origen=""):
    """Alertas vigentes de un archivo CAP que afectan a alguna zona de Misiones.

    Deja en el registro que hizo con cada aviso (aceptado o descartado y por que).
    """
    nombre_arch = origen.rsplit("/", 1)[-1][:60] if origen else "listado"
    try:
        raiz = ET.fromstring(xml_texto)
    except ET.ParseError:
        print(f"SMN alertas: {nombre_arch}: no es un aviso CAP (no se pudo leer como XML)")
        if "CAP_" in origen or origen.endswith(".xml"):
            RESUMEN_CAP["ilegibles"] += 1          # un aviso que no se pudo leer: queda la duda
        return []
    if not raiz.tag.endswith("}alert") and raiz.tag != "alert":
        print(f"SMN alertas: {nombre_arch}: no es un aviso CAP")
        return []
    RESUMEN_CAP["archivos"] += 1
    for hijo in raiz:
        ETIQUETAS_RAIZ_VISTAS.add(_local(hijo.tag))
    # <references> = avisos anteriores que este reemplaza (formato "emisor,identificador,fecha")
    referencias = [t.split(",")[1] for t in _texto(raiz, "references").split() if t.count(",") >= 2]
    estado_cap, tipo_cap = _texto(raiz, "status"), _texto(raiz, "msgType")
    if estado_cap == "Actual" and tipo_cap == "Cancel":
        CANCELADOS_VISTOS.update(referencias)
        print(f"SMN alertas: {nombre_arch}: cancelacion (cese) de {len(referencias)} aviso(s)")
        return []
    if estado_cap != "Actual" or tipo_cap == "Cancel":
        RESUMEN_CAP["otros"] += 1
        print(f"SMN alertas: {nombre_arch}: descartado (estado {estado_cap}, tipo {tipo_cap})")
        return []

    ident = _texto(raiz, "identifier")
    ahora = datetime.now(UTC)
    resultado = []

    for info in raiz.findall("cap:info", NS):
        evento = _texto(info, "event") or "Alerta"
        sev = _texto(info, "severity")
        etiqueta = f"{nombre_arch}: {evento} (severidad {sev})"
        expira = _fecha(_texto(info, "expires"))
        if expira and expira.tzinfo and expira < ahora:
            RESUMEN_CAP["vencidas"] += 1
            print(f"SMN alertas: {etiqueta} descartado: ya vencio ({_fecha_corta(expira.isoformat())})")
            continue

        for hijo in info:
            ETIQUETAS_CAP_VISTAS.add(_local(hijo.tag))
        for par in info.findall("cap:parameter", NS):
            PARAMETROS_CAP_VISTOS[_texto(par, "valueName")] = _texto(par, "value")

        afecta = False
        zonas = {}
        puntos_area, nombres_area = [], []
        for area in info.findall("cap:area", NS):
            nombre = _texto(area, "areaDesc")
            if nombre:
                nombres_area.append(nombre)
            if any(p in nombre.lower() for p in PALABRAS_ZONA):
                afecta = True
            for pol in area.findall("cap:polygon", NS):
                puntos = parsear_poligono(pol.text or "")
                if len(puntos) >= 3:
                    puntos_area += puntos
                    for n, f in zonas_en_poligono(puntos).items():
                        zonas[n] = max(zonas.get(n, 0), f)
        if zonas:
            afecta = True
        if not afecta:
            RESUMEN_CAP["otra_zona"] += 1
            if puntos_area:
                las, los = [p[0] for p in puntos_area], [p[1] for p in puntos_area]
                donde = f"area lat {min(las):.1f} a {max(las):.1f}, lon {min(los):.1f} a {max(los):.1f}"
            else:
                donde = "sin poligono"
            texto_area = f" | areaDesc: {', '.join(nombres_area)[:120]}" if nombres_area else ""
            print(f"SMN alertas: {etiqueta} descartado: no alcanza a Misiones ({donde}{texto_area})")
            continue
        print(f"SMN alertas: {etiqueta} ACEPTADO, zonas: {', '.join(zonas) or 'por nombre del area'}")

        resultado.append({
            "id": ident,
            "evento": evento,
            "severidad": SEVERIDAD.get(sev, sev),
            "sev_raw": sev,
            "titulo": _texto(info, "headline"),
            "descripcion": _texto(info, "description"),
            "zonas": zonas,
            "urgencia": URGENCIA.get(_texto(info, "urgency"), ""),
            "certeza": CERTEZA.get(_texto(info, "certainty"), ""),
            "instruccion": _texto(info, "instruction"),   # recomendaciones, si el SMN las incluye
            "web": _texto(info, "web"),
            "referencias": referencias,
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


def _dia_rel(d, hoy):
    delta = (d.date() - hoy).days
    if delta == 0:
        return "Hoy"
    if delta == 1:
        return "Mañana"
    return f"{DIAS_CORTOS[d.weekday()]} {d:%d/%m}"


def texto_periodo(ini, fin):
    """'Hoy 09:21 → 14:59', 'Mañana 21:00 → Mar 15/12 14:59'."""
    hoy = datetime.now(HUSO_ARG).date()
    primero = f"{_dia_rel(ini, hoy)} {ini:%H:%M}"
    if ini.date() == fin.date():
        return f"{primero} → {fin:%H:%M}"
    return f"{primero} → {_dia_rel(fin, hoy)} {fin:%H:%M}"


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


def color_alerta(sev_raw):
    """(emoji, nombre) del color de la alerta segun la severidad del aviso."""
    return COLOR_ALERTA.get(sev_raw, ("⚠️", "oficial"))


def icono_evento(evento):
    e = evento.lower()
    if "tormenta" in e:
        return "⚡"
    if "viento" in e or "zonda" in e:
        return "💨"
    if "lluvia" in e:
        return "🌧️"
    if "calor" in e or "temperatura" in e:
        return "🥵"
    if "frío" in e or "frio" in e or "helada" in e:
        return "🥶"
    return "🚨"


def claves_alerta(a):
    """Lo mas importante del aviso, tomado del texto oficial: actividad electrica, viento y lluvia."""
    texto = f"{a['evento']} {a['descripcion']}".lower()
    es_tormenta = "tormenta" in a["evento"].lower()
    lineas = []
    if "tormenta" in texto:
        extras = []
        if "eléctric" in texto or "electric" in texto:
            extras.append("actividad eléctrica")
        if "granizo" in texto:
            extras.append("granizo")
        if es_tormenta:
            if extras:                       # el encabezado ya dice "tormentas"
                lineas.append("⚡ " + " y ".join(extras).capitalize())
        else:
            lineas.append("⚡ Tormentas" + (" con " + " y ".join(extras) if extras else ""))
    m = re.search(r"ráfagas?([^.]{0,50}?)(\d{2,3})\s*km/h", texto)
    if m:
        modo = "de más de" if re.search(r"superar|más de|mayor", m.group(1)) else "de hasta"
        lineas.append(f"💨 Ráfagas {modo} {m.group(2)} km/h")
    elif "viento" in a["evento"].lower():
        lineas.append("💨 Viento fuerte")
    m = re.search(r"entre\s+(\d{1,3})\s+y\s+(\d{1,3})\s*(?:mm|milímetros)", texto)
    if m:
        lineas.append(f"🌧️ Lluvia {m.group(1)} a {m.group(2)} mm")
    return lineas


def texto_faltan(minutos):
    minutos = max(int(round(minutos)), 1)
    if minutos < 60:
        return f"{minutos} min"
    h, m = divmod(minutos, 60)
    return f"{h} h" + (f" {m} min" if m else "")


def mensaje_alerta(a, periodos, zonas):
    """Texto (HTML) de una alerta, en formato practico: nivel, donde, cuando, lo clave y que hacer."""
    emoji, color = color_alerta(a["sev_raw"])
    cabecera = [f"{icono_evento(a['evento'])}{emoji} <b>ALERTA {color.upper()} · {escape(a['evento'].upper())}</b>"]
    if zonas:
        cabecera.append(f"📍 {escape(texto_zonas(zonas))}")
    if len(periodos) == 1:
        cabecera.append(f"🕐 {periodos[0]}")
    elif periodos:
        cabecera.append("🕐 Cuándo:")
        cabecera += [f"• {p}" for p in periodos]
    if a["urgencia"] == "inmediata":
        cabecera.append("⏱️ <b>Inmediata</b>")
    claves = claves_alerta(a)
    cabecera += [escape(c) for c in claves]
    if not claves and a["descripcion"]:           # tipos de aviso sin datos claros: un resumen corto del texto oficial
        resumen = " ".join(a["descripcion"].split())
        cabecera.append("<i>" + escape(resumen[:260] + ("…" if len(resumen) > 260 else "")) + "</i>")
    if LINEA_SEGURIDAD_TORMENTA and "tormenta" in a["evento"].lower():
        cabecera.append(f"🛟 {escape(LINEA_SEGURIDAD_TORMENTA)}")
    secciones = ["\n".join(cabecera)]

    # Recomendaciones completas solo en alertas naranja y roja (o de nivel desconocido, por precaucion).
    # En las amarillas (y leves) solo se remite al enlace oficial.
    completas = a["sev_raw"] not in ("Minor", "Moderate")
    if a["instruccion"] and completas:
        pasos = separar_numeradas(a["instruccion"][:1200])
        if pasos:
            previo, lista = pasos
            lineas = ([escape(previo)] if previo else []) + [f"{n}. {escape(p)}" for n, p in enumerate(lista, 1)]
        else:
            lineas = [escape(o) for o in oraciones(a["instruccion"][:1200])]
        secciones.append("✅ <b>Qué hacer (SMN)</b>\n" + "\n".join(lineas) + f"\n🔗 Aviso oficial: {URL_ALERTAS_SMN}")
    else:
        secciones.append(f"✅ <b>Qué hacer (SMN):</b>\n🔗 {URL_ALERTAS_SMN}")
    return "\n\n".join(secciones)


ESTADO_FEEDS = {"leidos": 0, "fallidos": 0, "archivos_fallidos": 0}   # cuantos listados del SMN se pudieron leer en la ultima consulta


def alertas_smn():
    """Alertas oficiales vigentes que alcanzan a Misiones (una por aviso, con sus tramos horarios juntos)."""
    ESTADO_FEEDS["leidos"] = ESTADO_FEEDS["fallidos"] = ESTADO_FEEDS["archivos_fallidos"] = 0
    CANCELADOS_VISTOS.clear()
    for k in RESUMEN_CAP:
        RESUMEN_CAP[k] = 0
    enlaces, directos = [], []
    for feed in FEEDS_SMN:
        try:
            texto = descargar(feed)
        except Exception as e:
            ESTADO_FEEDS["fallidos"] += 1
            print(f"SMN alertas: no pude leer {feed} ({e})")
            continue
        ESTADO_FEEDS["leidos"] += 1
        muestra = " ".join(texto[:1500 if len(texto) <= 2000 else 600].split())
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
        cruda += leer_cap(texto, "listado")
    for url in enlaces:
        try:
            cruda += leer_cap(descargar(url), url)
        except Exception as e:
            print(f"SMN alertas: no pude leer {url} ({e})")
            if "CAP_" in url or url.endswith(".xml"):
                ESTADO_FEEDS["archivos_fallidos"] += 1    # podria ser un aviso: queda la duda

    # Si el SMN publico una actualizacion que reemplaza a otros avisos, se descartan los reemplazados
    reemplazados = {ref for a in cruda for ref in a.get("referencias", [])} | CANCELADOS_VISTOS
    antes = len(cruda)
    cruda = [a for a in cruda if a["id"] not in reemplazados]
    if len(cruda) != antes:
        print(f"SMN alertas: {antes - len(cruda)} aviso(s) reemplazado(s) por una actualizacion del SMN.")

    # Junta los avisos que dicen lo mismo y solo difieren en el tramo horario, la urgencia o espacios en el texto
    norm = lambda t: " ".join((t or "").split())
    grupos = {}
    for a in cruda:
        titulo = norm(a["titulo"])
        if titulo.lower() == a["evento"].strip().lower():
            titulo = ""                                   # el titulo repetido o vacio no distingue avisos
        clave = (a["evento"], a["severidad"], titulo, norm(a["descripcion"]), norm(a["instruccion"]))
        g = grupos.setdefault(clave, {"datos": a, "ids": [], "vigencias": [], "zonas": {}, "antiguos": set(), "urgencias": set(), "refs": set()})
        if a["id"] not in g["ids"]:
            g["ids"].append(a["id"])
        g["vigencias"].append((a["desde_iso"], a["hasta_iso"]))
        for n, f in a["zonas"].items():
            g["zonas"][n] = max(g["zonas"].get(n, 0), f)
        if a["urgencia"]:
            g["urgencias"].add(a["urgencia"])
        g["refs"].update(a.get("referencias", []))
        # identificador que se usaba antes (sin normalizar el texto): permite reconocer lo ya publicado
        g["antiguos"].add(hashlib.sha1(repr((a["evento"], a["severidad"], a["titulo"], a["descripcion"],
                                              a["instruccion"])).encode("utf-8")).hexdigest()[:12])

    ORDEN_URGENCIA = {"inmediata": 4, "esperada": 3, "futura": 2, "pasada": 1}
    resultado = []
    for clave, g in grupos.items():
        periodos = consolidar_vigencias(g["vigencias"])
        datos = dict(g["datos"])
        if g["urgencias"]:
            datos["urgencia"] = max(g["urgencias"], key=lambda u: ORDEN_URGENCIA.get(u, 0))   # la mas urgente
        grupo = hashlib.sha1(repr(clave).encode("utf-8")).hexdigest()[:12]
        resultado.append({
            "ids": g["ids"],
            "grupo": grupo,
            "hashes_antiguos": sorted(g["antiguos"] - {grupo}),
            "referencias": sorted(g["refs"]),
            "orden": periodos[0][0].isoformat() if periodos else "",
            "evento": datos["evento"],
            "sev": datos["sev_raw"],
            "sev_es": datos["severidad"],
            "periodos": periodos,
            "zonas": g["zonas"],
            "datos": datos,
            "mensaje": mensaje_alerta(datos, [texto_periodo(i, f) for i, f in periodos], g["zonas"]),
        })
    resultado.sort(key=lambda r: r["orden"])

    print(f"SMN alertas: {len(resultado)} alertas vigentes para Misiones.")
    return resultado


def consultar_alertas():
    """Alertas vigentes + si se pudieron leer los listados del SMN y si queda alguna duda en la lectura."""
    dudas = []
    try:
        grupos = alertas_smn()
        leido = ESTADO_FEEDS["leidos"] > 0
        if not leido:
            dudas.append("no se pudo leer ningún listado del SMN")
        if ESTADO_FEEDS["fallidos"]:
            dudas.append(f"{ESTADO_FEEDS['fallidos']} listado(s) del SMN sin leer")
        if ESTADO_FEEDS["archivos_fallidos"]:
            dudas.append(f"{ESTADO_FEEDS['archivos_fallidos']} aviso(s) que no se pudieron descargar")
        if RESUMEN_CAP["ilegibles"]:
            dudas.append(f"{RESUMEN_CAP['ilegibles']} aviso(s) que no se pudieron interpretar")
    except Exception as e:
        print(f"SMN alertas: error inesperado ({e})")
        grupos, leido = [], False
        dudas.append("error inesperado al leer los avisos")
    return {"leido": leido, "grupos": grupos, "dudas": dudas, "cancelados": set(CANCELADOS_VISTOS),
            "hora": datetime.now(HUSO_ARG).strftime("%H:%M")}


def _dia_hora(d):
    return f"{DIAS_CORTOS[d.weekday()]} {d:%d/%m %H:%M}"


def texto_otra(g2, ahora):
    """Una linea que describe otra alerta vigente: color, fenomeno, zonas y cuando."""
    emoji, color = color_alerta(g2["sev"])
    zonas = texto_zonas(g2["zonas"]) or "Misiones"
    ini, fin = periodos_en_ventana(g2, ahora)[0]
    cuando = f"hasta {_dia_hora(fin)}" if ini <= ahora else f"desde {_dia_hora(ini)} hasta {_dia_hora(fin)}"
    return f"{emoji} Alerta {color} por {escape(g2['evento'].lower())} · {escape(zonas)} · {cuando}"


def contexto_alerta(g, grupos, seguimiento, ahora, publicadas_antes=None):
    """Aclara como se relaciona una alerta con las que ya estaban vigentes.

    Devuelve (encabezado, seccion_de_otras_alertas, registros_reemplazados).
    """
    otras = [x for x in grupos if x["grupo"] != g["grupo"] and periodos_en_ventana(x, ahora)]
    refs = set(g.get("referencias", []))
    previas = [r for r in (seguimiento or {}).values() if refs & set(r.get("ids", []))]
    encabezado = ""
    if previas:
        r = previas[0]
        e, c = color_alerta(r.get("sev", ""))
        _, c2 = color_alerta(g["sev"])
        fin = _a_local(r.get("fin", ""))
        hasta = f" (estaba prevista hasta {_dia_hora(fin)})" if fin else ""
        viejo, nuevo = ORDEN_SEVERIDAD.get(r.get("sev", ""), 0), ORDEN_SEVERIDAD.get(g["sev"], 0)
        cambio = (f" <b>Sube de alerta {c} a alerta {c2}.</b>" if nuevo > viejo
                  else f" <b>Baja de alerta {c} a alerta {c2}.</b>" if nuevo < viejo else "")
        encabezado = (f"🔄 <b>Esta alerta actualiza y reemplaza a una anterior:</b> {e} alerta {c} por "
                      f"{escape(r.get('evento', '').lower())}{hasta}.{cambio}")
    elif otras and (publicadas_antes is None or any(x["grupo"] in publicadas_antes for x in otras)):
        encabezado = "🆕 <b>Alerta nueva:</b> se suma a las que ya están vigentes (abajo). Las anteriores siguen en pie."
    elif otras:
        encabezado = "ℹ️ <b>Hay más de una alerta vigente a la vez</b> (abajo)."
    seccion = ""
    if otras:
        seccion = "📌 <b>Otras alertas vigentes ahora:</b>\n" + "\n".join("• " + texto_otra(x, ahora) for x in otras)
    return encabezado, seccion, previas


def mensaje_recordatorio(g, ini, fin, minutos):
    a = g["datos"]
    emoji, color = color_alerta(a["sev_raw"])
    lineas = [f"⏰ <b>Empieza en {texto_faltan(minutos)}:</b> {icono_evento(a['evento'])}{emoji} alerta {color} por {escape(a['evento'].lower())}"]
    if g["zonas"]:
        lineas.append(f"📍 <b>Zonas afectadas:</b> {emoji} {escape(texto_zonas(g['zonas']))}")
    lineas.append(f"🕐 {texto_periodo(ini, fin)}")
    lineas += [escape(c) for c in claves_alerta(a)]
    lineas.append(f"🔗 Recomendaciones oficiales: {URL_ALERTAS_SMN}")
    return "\n".join(lineas)


def item_cese(rec, fin, anticipado=False, grupo=""):
    return {"evento": rec.get("evento", ""), "sev": rec.get("sev", ""), "zonas": rec.get("zonas", ""),
            "fin": fin.isoformat(), "anticipado": anticipado, "grupo": grupo}


def mensaje_cese(items, hora, otras=None):
    """Mensaje que se publicaria en el canal. 'items' = alertas que terminaron; 'otras' = alertas que siguen vigentes."""
    filas = []
    for it in items:
        emoji, color = color_alerta(it["sev"])
        donde = f" · {escape(it['zonas'])}" if it["zonas"] else ""
        filas.append((it, emoji, f"alerta {color} por {escape(it['evento'].lower())}{donde}", _a_local(it["fin"])))
    if len(filas) == 1:
        it, emoji, texto, fin = filas[0]
        if it["anticipado"]:
            lineas = [f"✅ <b>El SMN dio por terminada la {texto}</b>",
                      f"Estaba prevista hasta el {DIAS_CORTOS[fin.weekday()]} {fin:%d/%m} a las {fin:%H:%M} (cese anticipado)."]
        else:
            lineas = [f"✅ <b>Terminó la {texto}</b>",
                      f"Según la vigencia informada, finalizó el {DIAS_CORTOS[fin.weekday()]} {fin:%d/%m} a las {fin:%H:%M}."]
    else:
        lineas = ["✅ <b>Terminaron las alertas del SMN</b>"]
        for it, emoji, texto, fin in filas:
            extra = " · cese anticipado" if it["anticipado"] else ""
            lineas.append(f"• {emoji} {texto} (hasta {DIAS_CORTOS[fin.weekday()]} {fin:%d/%m %H:%M}){extra}")
    if otras:
        lineas.append("\n⚠️ <b>Siguen vigentes:</b>")
        for g in otras:
            e, c = color_alerta(g["sev"])
            hasta = max(f for _, f in g["periodos"])
            lineas.append(f"{e} {escape(g['evento'])} (alerta {c}) · hasta {DIAS_CORTOS[hasta.weekday()]} {hasta:%d/%m %H:%M}")
    else:
        lineas.append(f"El SMN no informa otras alertas vigentes para las próximas {VENTANA_ALERTAS_HORAS} h "
                      f"(comprobado dos veces, última a las {hora}).")
    return "\n".join(lineas)


def registrar_cese_pendiente(estado, tipo, items, ts):
    n = estado.get("_ceses_contador", 0) + 1
    estado["_ceses_contador"] = n
    estado.setdefault("_ceses", []).append({"n": n, "tipo": tipo, "items": items, "creado": ts})
    return n


def contactos_configurados():
    ids = set()
    for x in CONTACTOS_CESES.replace(" ", "").split(","):
        if x.lstrip("-").isdigit():
            ids.add(int(x))
    return ids


def avisar_contactos(texto):
    """Mensaje privado a los contactos de los ceses (los configurados, o los administradores del canal)."""
    for uid in (contactos_configurados() or admins_del_canal()):
        try:
            enviar_telegram(texto, html=True, chat_id=uid)
        except Exception as e:
            print(f"Aviso de cese: no se pudo enviar a {uid} ({e}). Tiene que haber iniciado el chat con el bot.")


def texto_aviso_cese(n, tipo, mensaje_canal):
    motivo = ("Terminó el horario de vigencia y comprobé dos veces que no hay otras alertas vigentes."
              if tipo == "vencimiento" else "El SMN dejó de informar esta alerta antes de su horario de fin.")
    return ("🔔 <b>Posible cese de alerta · todavía NO publicado en el canal</b>\n"
            f"{motivo}\n\nAsí quedaría el mensaje en el canal:\n———\n{mensaje_canal}\n———\n"
            f"Para publicarlo: /publicarcese {n}\nPara descartarlo: /descartarcese {n}\nVer pendientes: /ceses")


def periodos_en_ventana(g, ahora, horas=None):
    """Tramos de la alerta que estan activos ahora o empiezan dentro de las proximas 'horas' horas."""
    limite = ahora + timedelta(hours=horas or VENTANA_ALERTAS_HORAS)
    return [(i, f) for i, f in g["periodos"] if i <= limite and f >= ahora]


def clave_tramo(g, ini):
    return f"tramo:{g['grupo']}:{ini.isoformat()}"


def huella_grupo(g):
    return "smnmsg:" + hashlib.sha1(g["mensaje"].encode("utf-8")).hexdigest()[:16]


def ping_monitor(url, ok=True):
    """Avisa a un monitor externo que el bot sigue funcionando (ok) o que algo fallo (no ok). Es opcional."""
    if not url or not url.startswith("https://"):
        return
    destino = url.rstrip("/") + ("" if ok else "/fail")
    try:
        with urllib.request.urlopen(urllib.request.Request(destino, headers=CABECERAS), timeout=10) as r:
            r.read()
    except Exception as e:
        print(f"Monitor: no pude avisar ({type(e).__name__}: {e})")


def mensaje_simulacro():
    """Aviso de PRUEBA para comprobar que las notificaciones suenan. Debe ser imposible confundirlo con uno real."""
    ahora = datetime.now(HUSO_ARG)
    return (
        "🧪🧪 <b>SIMULACRO · ESTO ES UNA PRUEBA</b> 🧪🧪\n"
        "<b>No hay ninguna alerta real.</b> Este mensaje sirve para comprobar que las notificaciones suenan en tu celular.\n"
        f"Enviado el {DIAS_CORTOS[ahora.weekday()]} {ahora:%d/%m} a las {ahora:%H:%M}.\n\n"
        "Así se ve una alerta (todo lo que sigue es un ejemplo):\n\n"
        "⚡🟡 <b>ALERTA AMARILLA · TORMENTAS</b> (ejemplo)\n"
        "📍 toda Misiones\n"
        "🕐 Hoy 18:00 → 23:59\n"
        "⚡ Actividad eléctrica\n"
        "💨 Ráfagas de hasta 70 km/h\n\n"
        "✅ <b>Qué hacer (SMN):</b> ver el enlace oficial\n\n"
        "🔔 <b>¿Te sonó este mensaje?</b> Si NO sonó, revisá:\n"
        "• Que el canal no esté silenciado (tocá el nombre del canal y revisá Notificaciones).\n"
        "• Que Telegram tenga permiso para notificar y no esté limitado por el ahorro de batería.\n"
        "• Que el celular no esté en modo \"No molestar\".\n"
        "El pronóstico de las 8 llega sin sonido a propósito: solo las alertas suenan.\n"
        f"🔗 Información oficial: {URL_ALERTAS_SMN}"
    )


def api_telegram(metodo, parametros=None):
    url = f"https://api.telegram.org/bot{TOKEN}/{metodo}"
    datos = urllib.parse.urlencode(parametros or {}).encode()
    with urllib.request.urlopen(url, data=datos, timeout=20) as r:
        return json.load(r)


def admins_del_canal():
    """Ids de las personas administradoras del canal (el bot no cuenta)."""
    try:
        r = api_telegram("getChatAdministrators", {"chat_id": CHAT_ID})
        return {a["user"]["id"] for a in r.get("result", []) if not a["user"].get("is_bot")}
    except Exception as e:
        print(f"Comandos: no pude obtener los administradores del canal ({e})")
        return set()


def avisar_admins(texto):
    """Mensaje privado a los administradores (solo llega a quien ya inicio el chat con el bot)."""
    for uid in admins_del_canal():
        try:
            enviar_telegram(texto, html=True, chat_id=uid)
        except Exception as e:
            print(f"Aviso privado: no se pudo enviar a {uid} ({e})")


def reporte_estado(info, estado, publicadas=None):
    ahora = datetime.now(HUSO_ARG)
    lineas = [f"🔎 <b>Revisión de alertas del SMN</b> · {DIAS_CORTOS[ahora.weekday()]} {ahora:%d/%m %H:%M}"]
    total = ESTADO_FEEDS["leidos"] + ESTADO_FEEDS["fallidos"]
    if not info["leido"]:
        lineas.append("⚠️ <b>No pude leer los listados del SMN.</b> Revisá smn.gob.ar/alertas")
    else:
        lineas.append(f"Listados del SMN leídos: {ESTADO_FEEDS['leidos']} de {total} · avisos revisados: {RESUMEN_CAP['archivos']}")
    if info.get("dudas") and info["leido"]:
        lineas.append("⚠️ Dudas en esta lectura: " + "; ".join(info["dudas"]) + ". Por eso no se avisaría ningún fin de alerta.")
    grupos = info["grupos"]
    if grupos:
        lineas.append(f"\n<b>Alertas vigentes para Misiones: {len(grupos)}</b>")
        for n, g in enumerate(grupos, 1):
            emoji, color = color_alerta(g["sev"])
            zonas = texto_zonas(g["zonas"]) or "Misiones"
            periodos = "\n".join("      " + texto_periodo(i, f) for i, f in g["periodos"])
            situacion = (publicadas or {}).get(g["grupo"], "fuera")
            if situacion == "publicada":
                estado_pub = "✅ ya publicada en el canal"
            elif situacion == "parcial":
                estado_pub = "✅ publicada; los tramos posteriores se publican cuando falten menos de 12 h"
            else:
                limite = ahora + timedelta(hours=VENTANA_ALERTAS_HORAS)
                futuros = [i for i, _ in g["periodos"] if i > limite]
                cuando = ""
                if futuros:
                    t = min(futuros) - timedelta(hours=VENTANA_ALERTAS_HORAS)
                    cuando = f" (desde el {DIAS_CORTOS[t.weekday()]} {t:%d/%m %H:%M})"
                estado_pub = f"🕒 empieza en más de {VENTANA_ALERTAS_HORAS} h: se publicará sola{cuando}"
            lineas.append(f"{n}. {emoji} {escape(g['evento'])} (alerta {color}) · {escape(zonas)}\n   {estado_pub}\n{periodos}")
        lineas.append("\nPara enviarla(s) al canal: /publicar (todas) o /publicar 1 (solo la 1).")
    else:
        lineas.append("\n🟢 Ninguna alerta vigente para Misiones en los listados del SMN.")
        lineas.append("Si en la web ves una, todavía no está en esos listados o viene en un formato que el bot no reconoce. "
                      "En ese caso podés publicarla vos directamente en el canal.")
    lineas.append(f"\nDescartados: {RESUMEN_CAP['vencidas']} vencidos · {RESUMEN_CAP['otra_zona']} de otras zonas · {RESUMEN_CAP['otros']} de prueba o cancelados")
    if estado.get("_ceses"):
        lineas.append(f"🔔 Ceses de alerta pendientes de publicar: {len(estado['_ceses'])} (escribí /ceses)")
    monitor = "✅ configurado" if MONITOR_ALERTAS else "⚠️ sin configurar (si el bot se cae, nadie se entera)"
    lineas.append(f"Monitor externo: {monitor}")
    lineas.append(f"Último pronóstico enviado: {estado.get('_pronostico') or 'ninguno registrado'}")
    return "\n".join(lineas)


AYUDA_BOT = ("Hola. Este bot publica en el canal el pronóstico y las alertas oficiales del SMN para Misiones.\n\n"
             "Comandos para administradores del canal:\n"
             "/alertas → te cuenta qué alertas hay y cómo está el clima (no publica nada)\n"
             "/revisar → lo mismo y además publica en el canal todas las alertas que encuentre\n"
             "/publicar → solo publica en el canal las alertas encontradas (o /publicar 2 para una sola)\n"

             "/simulacro → manda al canal un aviso de PRUEBA con sonido (pide confirmación)\n\n"
             "La respuesta llega en la próxima revisión automática, en unos minutos.")


def publicar_alertas(elegidos, estado, publicadas, info=None):
    """Publica avisos en el canal (con sonido) sin importar la ventana de 12 h ni lo que ya se publico solo."""
    ts_pub = time.time()
    ahora = datetime.now(UTC)
    publicadas = dict(publicadas or {})
    for g in elegidos:
        texto = g["mensaje"]
        if info:
            _, seccion_otras, _ = contexto_alerta(g, info["grupos"], {}, ahora)
            if seccion_otras:
                texto += "\n\n" + seccion_otras
        enviar_telegram(texto, html=True)
        for i, _ in g["periodos"]:                  # la revision automatica no repite estos tramos
            estado[clave_tramo(g, i)] = ts_pub
        publicadas[g["grupo"]] = "publicada"
    return publicadas


def enviar_clima_privado(destino, info):
    """Pronostico de lo que queda del dia, en privado, para quien lo pidio."""
    try:
        mensajes = calcular_pronostico(True, info)
    except Exception as e:
        enviar_telegram(f"No pude armar el pronóstico del clima ahora ({type(e).__name__}: {e}).", chat_id=destino)
        return
    for k, mensaje in enumerate(mensajes):
        if k:
            time.sleep(1)
        enviar_telegram(mensaje, html=True, chat_id=destino)


def gestionar_ceses(comando, texto, destino, estado, info, seguimiento):
    """/ceses, /publicarcese y /descartarcese."""
    if not AVISAR_CESES:
        enviar_telegram("Los avisos de cese de alerta están desactivados: el bot ya no los detecta ni los publica. "
                        "Para saber si una alerta terminó, consultá " + URL_ALERTAS_SMN, chat_id=destino)
        return
    ahora = datetime.now(UTC)
    pendientes = estado.get("_ceses", [])
    args = texto.split()[1:]
    if comando == "/ceses":
        lineas = ["🔔 <b>Ceses de alerta</b>"]
        if pendientes:
            lineas.append(f"\n<b>Pendientes de publicar: {len(pendientes)}</b>")
            for c in pendientes:
                hace = (ahora.timestamp() - c["creado"]) / 60
                tipo = "Fin por horario" if c["tipo"] == "vencimiento" else "Cese anticipado (posible)"
                detalle = "; ".join(f"{color_alerta(it['sev'])[0]} {escape(it['evento'])}" for it in c["items"])
                lineas.append(f"{c['n']}. {tipo} · {detalle} · hace {texto_faltan(hace)}\n   /publicarcese {c['n']} · /descartarcese {c['n']}")
        else:
            lineas.append("\nNo hay ceses pendientes de publicar.")
        observadas = [r for r in (seguimiento or {}).values() if r.get("ausente_desde") and not r.get("fin_avisado")]
        if observadas:
            lineas.append("\n<b>En observación (todavía sin confirmar):</b>")
            for r in observadas:
                emoji, _ = color_alerta(r.get("sev", ""))
                fin = _a_local(r.get("fin", ""))
                prevista = f", prevista hasta {DIAS_CORTOS[fin.weekday()]} {fin:%d/%m %H:%M}" if fin else ""
                lineas.append(f"• {emoji} {escape(r.get('evento', ''))}: dejó de aparecer en los listados hace "
                              f"{texto_faltan((ahora.timestamp() - r['ausente_desde']) / 60)}{prevista}")
        enviar_telegram("\n".join(lineas), html=True, chat_id=destino)
        return

    if not pendientes:
        enviar_telegram("No hay ceses pendientes.", chat_id=destino)
        return
    numeros = [int(a) for a in args if a.isdigit()]
    if numeros:
        elegidos = [c for c in pendientes if c["n"] in numeros]
        if not elegidos:
            enviar_telegram(f"No existe el cese {', '.join(map(str, numeros))}. Escribí /ceses para ver los pendientes.", chat_id=destino)
            return
    elif "todos" in args or "todas" in args or len(pendientes) == 1:
        elegidos = list(pendientes)
    else:
        enviar_telegram("Hay varios ceses pendientes: indicá el número (por ejemplo /publicarcese 2) o escribí /publicarcese todos.",
                        chat_id=destino)
        return

    if comando == "/descartarcese":
        for c in elegidos:
            pendientes.remove(c)
        enviar_telegram(f"🗑️ Descarté {len(elegidos)} cese(s) sin publicarlos.", chat_id=destino)
        return

    # /publicarcese: se vuelve a mirar el estado actual antes de publicar
    igual = "igual" in args
    relev = [g for g in info["grupos"] if periodos_en_ventana(g, ahora)]
    presentes = {g["grupo"] for g in info["grupos"]}
    publicados = []
    for c in elegidos:
        problemas = []
        if not info["leido"] or info.get("dudas"):
            problemas.append("ahora no pude leer bien los listados del SMN")
        if c["tipo"] == "vencimiento" and relev:
            problemas.append("ahora hay alertas vigentes: " + ", ".join(g["evento"] for g in relev))
        if c["tipo"] == "anticipado" and any(it.get("grupo") in presentes for it in c["items"]):
            problemas.append("la alerta volvió a aparecer en los listados del SMN")
        if problemas and not igual:
            enviar_telegram(f"⚠️ No publiqué el cese {c['n']}: " + "; ".join(problemas) +
                            f".\nSi querés publicarlo igual: /publicarcese {c['n']} igual", chat_id=destino)
            continue
        enviar_telegram(mensaje_cese(c["items"], info["hora"], relev or None), html=True, silencioso=True)   # al canal
        pendientes.remove(c)
        publicados.append(c["n"])
    if publicados:
        enviar_telegram(f"✅ Publiqué en el canal el cese {', '.join(map(str, publicados))}.", chat_id=destino)


def procesar_comandos(estado, info, publicadas=None, seguimiento=None):
    """Atiende /alertas, /revisar y /publicar de los administradores. No debe romper nunca la revision de alertas."""
    try:
        r = api_telegram("getUpdates", {"offset": estado.get("_update_offset", 0), "timeout": 0,
                                         "allowed_updates": json.dumps(["message"])})
    except Exception as e:
        print(f"Comandos: no pude leer los mensajes ({e})")
        return
    admins = None
    for u in r.get("result", []):
        estado["_update_offset"] = u["update_id"] + 1
        m = u.get("message") or {}
        chat = m.get("chat") or {}
        texto = (m.get("text") or "").strip().lower()
        if chat.get("type") != "private" or not texto.startswith("/"):
            continue
        comando = texto.split()[0].split("@")[0]
        destino, usuario = chat["id"], (m.get("from") or {}).get("id")
        try:
            if comando not in ("/alertas", "/estado", "/revisar", "/publicar", "/ceses", "/publicarcese", "/descartarcese", "/simulacro"):
                enviar_telegram(AYUDA_BOT, chat_id=destino)
                continue
            if admins is None:
                admins = admins_del_canal() | contactos_configurados()
            if usuario not in admins:
                enviar_telegram("Este comando es solo para administradores del canal.", chat_id=destino)
                continue

            if comando == "/simulacro":
                if "confirmar" in texto.split()[1:]:
                    enviar_telegram(mensaje_simulacro(), html=True)       # al canal, con sonido
                    enviar_telegram("🧪 Mandé el simulacro al canal, con sonido. Pedile a los guardavidas que confirmen si les sonó.",
                                    chat_id=destino)
                    print(f"Comandos: {usuario} envio un simulacro al canal.")
                else:
                    enviar_telegram("🧪 Esto manda al canal un aviso de PRUEBA, con sonido, a todas las personas que lo reciben. "
                                    "Está marcado de forma clara como simulacro.\nPara confirmar, escribí: /simulacro confirmar",
                                    chat_id=destino)
                continue
            if comando in ("/ceses", "/publicarcese", "/descartarcese"):
                gestionar_ceses(comando, texto, destino, estado, info, seguimiento)
                continue
            grupos = info["grupos"]
            if comando in ("/alertas", "/estado", "/revisar"):
                aviso = None
                if comando == "/revisar":
                    if not info["leido"]:
                        aviso = ("⚠️ No pude leer los listados del SMN, así que no publiqué nada. "
                                 "Si ves una alerta en la web, publicala vos directamente en el canal.")
                    elif not grupos:
                        aviso = "No había alertas vigentes para Misiones: no publiqué nada en el canal."
                    else:
                        publicadas = publicar_alertas(grupos, estado, publicadas, info)
                        aviso = f"✅ Publiqué en el canal {len(grupos)} alerta(s): " + ", ".join(g["evento"] for g in grupos) + "."
                if aviso:
                    enviar_telegram(aviso, chat_id=destino)
                enviar_telegram(reporte_estado(info, estado, publicadas), html=True, chat_id=destino)
                enviar_clima_privado(destino, info)
                print(f"Comandos: respondi {comando} a {usuario}.")
            else:   # /publicar
                if not info["leido"]:
                    enviar_telegram("Ahora no pude leer los listados del SMN, así que no tengo alertas para publicar. "
                                    "Si la ves en la web, publicala vos directamente en el canal.", chat_id=destino)
                    continue
                if not grupos:
                    enviar_telegram("No hay alertas vigentes para Misiones en los listados del SMN para publicar.", chat_id=destino)
                    continue
                partes = texto.split()
                elegidos = grupos
                if len(partes) > 1 and partes[1].isdigit():
                    n = int(partes[1])
                    if not 1 <= n <= len(grupos):
                        enviar_telegram(f"No existe la alerta {n}. Hay {len(grupos)} (escribí /alertas para verlas).", chat_id=destino)
                        continue
                    elegidos = [grupos[n - 1]]
                publicadas = publicar_alertas(elegidos, estado, publicadas, info)
                enviar_telegram(f"✅ Publiqué en el canal {len(elegidos)} alerta(s): " + ", ".join(g["evento"] for g in elegidos) + ".",
                                chat_id=destino)
                print(f"Comandos: {usuario} publico {len(elegidos)} alerta(s) en el canal.")
        except Exception as e:
            print(f"Comandos: no pude responder a {destino} ({e})")


def vigilar_lectura(estado, info):
    """Si el bot no puede leer los listados del SMN varias veces seguidas, avisa en privado a los administradores."""
    if info["leido"]:
        if estado.get("_aviso_falla"):
            avisar_admins("✅ Se recuperó la lectura de los listados del SMN.")
        estado["_fallos"], estado["_aviso_falla"] = 0, False
        return
    estado["_fallos"] = estado.get("_fallos", 0) + 1
    if estado["_fallos"] >= 3 and not estado.get("_aviso_falla"):
        avisar_admins(f"⚠️ <b>El bot no pudo leer los listados del SMN en las últimas {estado['_fallos']} revisiones.</b> "
                      "Mientras tanto, revisá smn.gob.ar/alertas.")
        estado["_aviso_falla"] = True


def revisar_alertas():
    info = consultar_alertas()
    grupos = info["grupos"]
    ahora = datetime.now(UTC)
    ts = time.time()
    estado = cargar_estado()
    seguimiento = estado.pop("_alertas", {})      # recordatorios y fines de cada alerta
    estado = {k: v for k, v in estado.items()
              if k.startswith("_") or (isinstance(v, (int, float)) and ts - v < 7 * 86400)}

    try:
        vigilar_lectura(estado, info)
    except Exception as e:
        print(f"Vigilancia: error inesperado ({e})")

    nuevas, con_sonido, silenciosos = [], [], []
    publicadas = {}             # situacion de cada aviso: publicada / parcial / fuera (empieza despues de la ventana)
    # avisos que ya estaban publicados en el canal antes de esta revision
    publicadas_antes = {g["grupo"] for g in grupos
                        if any(k.startswith(f"tramo:{h}:") for h in [g["grupo"]] + g.get("hashes_antiguos", []) for k in estado)}
    limite = ahora + timedelta(hours=VENTANA_ALERTAS_HORAS)
    for g in grupos:
        # Solo se publican los tramos activos o que empiezan dentro de las proximas VENTANA_ALERTAS_HORAS horas.
        # Los que empiezan despues esperan y se publican solos cuando entren en la ventana.
        ventana = periodos_en_ventana(g, ahora)
        claves = [clave_tramo(g, i) for i, _ in g["periodos"]]
        hashes = [g["grupo"]] + g.get("hashes_antiguos", [])     # incluye como se identificaba el aviso antes
        for h in hashes[1:]:                                       # seguimiento (recordatorios/fin) de la identificacion anterior
            previo = seguimiento.pop(h, None)
            if previo and g["grupo"] not in seguimiento:
                seguimiento[g["grupo"]] = previo
        tramo_publicado = lambda ini: any(f"tramo:{h}:{ini.isoformat()}" in estado for h in hashes)
        ya_algun_tramo = any(k.startswith(f"tramo:{h}:") for h in hashes for k in estado)
        recien_publicada = False

        if not ya_algun_tramo and all("smn:" + i in estado for i in g["ids"]):
            for c in claves:                       # aviso publicado antes de esta version: se registra sin repetirlo
                estado[c] = ts
        else:
            pendientes = [(i, f) for i, f in ventana if not tramo_publicado(i)]
            if pendientes:
                texto = mensaje_alerta(g["datos"], [texto_periodo(i, f) for i, f in ventana], g["zonas"])
                encabezado_ctx, seccion_otras, previas = contexto_alerta(g, grupos, seguimiento, ahora, publicadas_antes)
                if ya_algun_tramo:
                    texto = ("🔄 <b>Aviso actualizado:</b> un nuevo tramo horario de esta alerta entra en las próximas "
                             f"{VENTANA_ALERTAS_HORAS} h.\n\n" + texto)
                elif encabezado_ctx:
                    texto = encabezado_ctx + "\n\n" + texto
                if seccion_otras:
                    texto += "\n\n" + seccion_otras
                for r in previas:
                    r["fin_avisado"] = True            # la alerta anterior quedo reemplazada: no se avisa su fin por separado
                nuevas.append((-ORDEN_SEVERIDAD.get(g["sev"], 0), g["orden"], texto))
                recien_publicada = True
                for i, _ in pendientes:
                    estado[clave_tramo(g, i)] = ts

        hay_publicado = any(tramo_publicado(i) for i, _ in g["periodos"])
        hay_futuro = any(i > limite for i, _ in g["periodos"])
        publicadas[g["grupo"]] = ("parcial" if hay_futuro else "publicada") if hay_publicado else "fuera"
        if not hay_publicado:
            continue                               # todavia no se publico nada de este aviso: sin recordatorios ni fin

        # Seguimiento: recordatorio antes de cada tramo y registro del fin
        rec = seguimiento.setdefault(g["grupo"], {"recordados": [], "fin_avisado": False})
        rec["evento"] = g["evento"]
        rec["fin"] = max((f for _, f in g["periodos"]), default=None).isoformat() if g["periodos"] else ""
        rec["fin_avisado"] = False
        rec["sev"] = g["sev"]
        rec["zonas"] = texto_zonas(g["zonas"])
        rec["ids"] = sorted(set(rec.get("ids", [])) | set(g["ids"]))
        rec.pop("ausente_desde", None)             # esta presente en los listados
        for ini, fin in g["periodos"]:
            minutos = (ini - ahora).total_seconds() / 60
            if 0 < minutos <= RECORDATORIO_MINUTOS and ini.isoformat() not in rec["recordados"]:
                rec["recordados"].append(ini.isoformat())
                if not recien_publicada:          # si recien se publico, el aviso completo ya lo dice
                    con_sonido.append(mensaje_recordatorio(g, ini, fin, minutos))

    # Alertas que ya terminaron segun su vigencia (solo si pude leer los listados del SMN)
    vigentes = {g["grupo"] for g in grupos}
    relevantes = [g for g in grupos if periodos_en_ventana(g, ahora)]    # activas ahora o en las proximas horas
    avisos_privados = []                       # posibles ceses: primero se avisa a los contactos, antes de publicar nada
    estado["_ceses"] = [c for c in estado.get("_ceses", []) if ts - c["creado"] < VENCER_CESE_PENDIENTE_HORAS * 3600]

    def cese_confirmado(tipo, items, hora, otras=None):
        """Con aprobacion (APROBAR_CESES) el cese queda pendiente y se avisa a los contactos; sin ella, se publica."""
        mensaje = mensaje_cese(items, hora, otras)
        if APROBAR_CESES:
            n = registrar_cese_pendiente(estado, tipo, items, ts)
            avisos_privados.append(texto_aviso_cese(n, tipo, mensaje))
        else:
            silenciosos.append(mensaje)

    terminadas = []                                                       # vencidas y todavia sin avisar
    for clave, rec in list(seguimiento.items()):
        fin = _a_local(rec.get("fin", ""))
        if clave in vigentes or fin is None:
            continue
        if fin < ahora:
            if not rec.get("fin_avisado"):
                if AVISAR_CESES:
                    terminadas.append((rec, fin))
            if ahora - fin > timedelta(days=2):
                del seguimiento[clave]

    # El fin se avisa solo con certeza: ninguna alerta activa ni por empezar en las proximas horas, sin dudas
    # en la lectura, pasada la espera, y confirmado por dos comprobaciones separadas en el tiempo.
    despejado = (info["leido"] and not info.get("dudas") and not relevantes
                 and all(ahora >= f + timedelta(minutes=ESPERA_FIN_MINUTOS) for _, f in terminadas))
    if terminadas and despejado:
        primera = estado.get("_fin_primera_comprobacion")
        if primera is None:
            estado["_fin_primera_comprobacion"] = ahora.timestamp()       # primera comprobacion; falta la segunda
        elif ahora.timestamp() - primera >= CONFIRMACION_FIN_MINUTOS * 60:
            info2 = consultar_alertas()                                   # segunda comprobacion, con una lectura nueva
            sigue_despejado = (info2["leido"] and not info2.get("dudas")
                               and not [g for g in info2["grupos"] if periodos_en_ventana(g, ahora)])
            estado.pop("_fin_primera_comprobacion", None)
            if sigue_despejado:
                cese_confirmado("vencimiento", [item_cese(r, f) for r, f in terminadas], info2["hora"])
                for rec, _ in terminadas:
                    rec["fin_avisado"] = True
            else:
                print("Fin de alerta: la segunda comprobacion dejo dudas o encontro alertas; no se avisa.")
    else:
        estado.pop("_fin_primera_comprobacion", None)                     # algo cambio: se reinicia la confirmacion
        if terminadas:
            print("Fin de alerta pendiente: todavia hay alertas vigentes, dudas o falta esperar; no se avisa.")

    # Cese anticipado: una alerta ya publicada, que deberia seguir vigente, dejo de aparecer en los listados
    # (o el SMN la cancelo de forma explicita). Solo se detecta con lectura sin dudas y se confirma con una lectura nueva.
    seguros = info["leido"] and not info.get("dudas")
    cancelados = info.get("cancelados", set())
    por_confirmar = []
    for clave, rec in list(seguimiento.items()):
        fin = _a_local(rec.get("fin", ""))
        if clave in vigentes or fin is None or fin <= ahora or rec.get("fin_avisado") or not seguros or not AVISAR_CESES:
            continue
        evento = rec.get("evento", "").strip().lower()
        cancelada = any(i in cancelados for i in rec.get("ids", []))
        if not cancelada and any(g["evento"].strip().lower() == evento for g in relevantes):
            rec.pop("ausente_desde", None)         # probablemente la reemplazo otra alerta del mismo fenomeno
            continue
        desde = rec.get("ausente_desde")
        if cancelada:
            por_confirmar.append((clave, rec, fin))
        elif desde is None:
            rec["ausente_desde"] = ahora.timestamp()                      # en observacion
        elif ahora.timestamp() - desde >= CONFIRMACION_FIN_MINUTOS * 60:
            por_confirmar.append((clave, rec, fin))
    if por_confirmar:
        info2 = consultar_alertas()                                       # lectura nueva para confirmar
        presentes2 = {g["grupo"] for g in info2["grupos"]}
        seguros2 = info2["leido"] and not info2.get("dudas")
        otras2 = [g for g in info2["grupos"] if periodos_en_ventana(g, ahora)]
        for clave, rec, fin in por_confirmar:
            if seguros2 and clave not in presentes2:
                cese_confirmado("anticipado", [item_cese(rec, fin, True, clave)], info2["hora"], otras2)
                rec["fin_avisado"] = True
            rec.pop("ausente_desde", None)

    nuevas = [t for _, _, t in sorted(nuevas, key=lambda x: (x[0], x[1]))]      # la mas grave primero
    for texto in nuevas + con_sonido:             # alertas y recordatorios: suenan
        enviar_telegram(texto, html=True)
    for texto in silenciosos:                      # fin de alerta (si no se pide aprobacion): llega en silencio
        enviar_telegram(texto, html=True, silencioso=True)
    for texto in avisos_privados:                  # posibles ceses: solo a los contactos, no al canal
        try:
            avisar_contactos(texto)
        except Exception as e:
            print(f"Aviso de cese: error inesperado ({e})")
    enviados = len(nuevas) + len(con_sonido) + len(silenciosos)
    print(f"Enviados {enviados} mensajes ({len(nuevas)} alertas, {len(con_sonido)} recordatorios, {len(silenciosos)} fines)." if enviados else "Sin novedades en las alertas.")
    if avisos_privados:
        print(f"Posibles ceses avisados a los contactos (sin publicar en el canal): {len(avisos_privados)}")
    esperando = [g["evento"] for g in grupos if publicadas.get(g["grupo"]) == "fuera"]
    if esperando:
        print(f"Alertas que empiezan en mas de {VENTANA_ALERTAS_HORAS} h (esperando para publicarse): {', '.join(esperando)}")

    try:
        procesar_comandos(estado, info, publicadas, seguimiento)    # despues de lo automatico, para que el informe sea exacto
    except Exception as e:
        print(f"Comandos: error inesperado ({e})")

    estado["_alertas"] = seguimiento
    guardar_estado(estado)
    return bool(info["leido"])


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


def linea_semaforo(alertas):
    """Primera linea del pronostico: estado de las alertas oficiales del SMN en las proximas horas, con color."""
    if alertas is None:
        return None
    if not alertas["leido"]:
        return "⚪ <b>No pude consultar las alertas del SMN.</b> Revisá smn.gob.ar/alertas"
    ahora = datetime.now(HUSO_ARG)
    en_ventana = [(g, periodos_en_ventana(g, ahora)) for g in alertas["grupos"]]
    en_ventana = [(g, p) for g, p in en_ventana if p]
    if not en_ventana:
        return (f"🟢 <b>Sin alertas del SMN para las próximas {VENTANA_ALERTAS_HORAS} h</b> en Misiones "
                f"(revisado {alertas['hora']})")
    activas = [g for g, p in en_ventana if any(i <= ahora <= f for i, f in p)]
    base = activas or [g for g, _ in en_ventana]
    peor = max(base, key=lambda g: ORDEN_SEVERIDAD.get(g["sev"], 0))
    emoji, color = color_alerta(peor["sev"])
    eventos = ", ".join(dict.fromkeys(g["evento"] for g in base))
    if activas:
        return f"{emoji} <b>Alerta {color} activa del SMN:</b> {escape(eventos)}. Ver el aviso completo."
    inicios = [i for _, p in en_ventana for i, _ in p if i > ahora]
    cuando = f" desde {_dia_rel(min(inicios), ahora.date()).lower()} {min(inicios):%H:%M}" if inicios else ""
    return f"{emoji} <b>Alerta {color} próxima del SMN:</b> {escape(eventos)}{cuando}. Ver el aviso completo."


def alertas_de_hoy_por_zona(alertas):
    """{zona: aviso mas severo que la toca en las proximas horas}."""
    if not alertas or not alertas["leido"]:
        return {}
    ahora = datetime.now(HUSO_ARG)
    resultado = {}
    for g in alertas["grupos"]:
        if not periodos_en_ventana(g, ahora):
            continue
        for zona in g["zonas"]:
            previo = resultado.get(zona)
            if previo is None or ORDEN_SEVERIDAD.get(g["sev"], 0) > ORDEN_SEVERIDAD.get(previo["sev"], 0):
                resultado[zona] = g
    return resultado


def texto_punto(nombre, info, marca="⚪", alerta_hoy=""):
    """Dos lineas por punto: color de la zona, nombre y temperatura; y el viento y la lluvia mas importantes."""
    titulo = f"{marca} <b>{escape(nombre)}</b>"
    if info["tmin"] is not None:
        titulo += f" · {_rango(info['tmin'], info['tmax']).replace('–', ' a ')} °C"
    if alerta_hoy:
        titulo += f" · {escape(alerta_hoy)}"

    partes = []
    vientos = [(t["vmax"], t["dir"], t["nombre"]) for t in info["tramos"] if t["vmax"] is not None]
    if vientos:
        v, d, tramo = max(vientos, key=lambda x: x[0])
        txt = f"💨 hasta {_num(v)} km/h" + (f" del {cardinal(d)}" if d is not None else "") + f" ({tramo.lower()})"
        partes.append(f"<b>{txt}</b>" if v >= UMBRAL_VIENTO_FUERTE_KMH else txt)

    total = sum(t["lluvia"] for t in info["tramos"])
    if total >= 0.2:
        pico = max(info["tramos"], key=lambda t: t["lluvia"])
        txt = f"🌧️ {_mm(total)} mm ({pico['nombre'].lower()})"
        mx = max(t["lluvia_max"] for t in info["tramos"])
        if mx >= UMBRAL_LLUVIA_INTENSA_MMH:
            txt = f"<b>{txt}, hasta {mx:.0f} mm/h</b>"
        partes.append(txt)
    else:
        partes.append("sin lluvia")
    return titulo + "\n" + " · ".join(partes)


def texto_resumen(infos):
    """Resumen de toda la provincia, en orden de prioridad: viento fuerte, lluvia y temperaturas."""
    lineas = ["<b>Resumen del día</b>"]

    fuertes = []
    for nombre, info in infos.items():
        cand = [(t["vmax"], t["dir"], t["nombre"]) for t in info["tramos"] if t["vmax"] is not None]
        if cand:
            v, d, tramo = max(cand, key=lambda x: x[0])
            if v >= UMBRAL_VIENTO_FUERTE_KMH:
                fuertes.append(f"{escape(nombre)} {_num(v)} km/h" + (f" del {cardinal(d)}" if d is not None else "")
                               + f" ({tramo.lower()})")
    if fuertes:
        lineas.append("💨 <b>Viento fuerte previsto:</b> " + ", ".join(fuertes))
    else:
        todos = [t["vmax"] for info in infos.values() for t in info["tramos"] if t["vmax"] is not None]
        if todos:
            lineas.append(f"💨 Sin viento fuerte previsto (máx. {_num(max(todos))} km/h)")

    intensa = []
    for nombre, info in infos.items():
        pico = max(info["tramos"], key=lambda t: t["lluvia_max"])
        if pico["lluvia_max"] >= UMBRAL_LLUVIA_INTENSA_MMH:
            intensa.append(f"{escape(nombre)} hasta {pico['lluvia_max']:.0f} mm/h ({pico['nombre'].lower()})")
    if intensa:
        lineas.append("🌧️ <b>Lluvia intensa prevista:</b> " + ", ".join(intensa))

    con_lluvia, hay_lluvia = [], False
    for nombre, info in infos.items():
        total = sum(t["lluvia"] for t in info["tramos"])
        if total >= 0.2:
            hay_lluvia = True
            pico = max(info["tramos"], key=lambda t: t["lluvia"])
            if pico["lluvia_max"] < UMBRAL_LLUVIA_INTENSA_MMH:       # los de lluvia intensa ya estan arriba
                con_lluvia.append(f"{escape(nombre)} {_mm(total)} mm ({pico['nombre'].lower()})")
    if con_lluvia:
        lineas.append("🌧️ Lluvia: " + ", ".join(con_lluvia))
    elif not hay_lluvia:
        lineas.append("🌧️ Sin lluvia prevista en ningún punto")

    con_temp = [(info["tmax"], info["tmin"], nombre) for nombre, info in infos.items()
                if info["tmax"] is not None]
    if con_temp:
        tmax, _, n_max = max(con_temp, key=lambda x: x[0])
        tmin, n_min = min(((i, n) for _, i, n in con_temp), key=lambda x: x[0])
        lineas.append(f"🌡️ Máx. {_num(tmax)} °C ({escape(n_max)}) · Mín. {_num(tmin)} °C ({escape(n_min)})")
    return "\n".join(lineas)


def lineas_zonas_con_alerta(alertas):
    """Una linea por color con las localidades que tienen alerta en las proximas horas."""
    por_zona = alertas_de_hoy_por_zona(alertas)
    lineas = []
    for sev in sorted({g["sev"] for g in por_zona.values()}, key=lambda x: -ORDEN_SEVERIDAD.get(x, 0)):
        zonas = [n for n, _, _ in PUNTOS if n in por_zona and por_zona[n]["sev"] == sev]
        emoji, color = color_alerta(sev)
        eventos = ", ".join(dict.fromkeys(por_zona[n]["evento"].lower() for n in zonas))
        donde = "toda Misiones" if len(zonas) == len(PUNTOS) else ", ".join(zonas)
        lineas.append(f"{emoji} {color.capitalize()}: {escape(donde)} ({escape(eventos)})")
    return lineas


def armar_mensajes(series, leads, horas, ciclo, desde, actualizacion, alertas=None):
    """Pronostico en un solo mensaje corto: alertas, viento fuerte, lluvia y temperaturas."""
    ahora = datetime.now(HUSO_ARG)
    dia_txt = f"{DIAS_CORTOS[ahora.weekday()]} {ahora:%d/%m}"
    if actualizacion:
        titulo = f"🔄 <b>{dia_txt} · Actualización del pronóstico SMN</b> ({desde} hs)"
    else:
        titulo = f"📅 <b>{dia_txt} · Pronóstico SMN · {NOMBRE_LUGAR}</b>"

    infos = {}
    for nombre, _, _ in PUNTOS:          # el orden de PUNTOS es de mayor a menor cantidad de habitantes
        por_hora = {h: series[l][nombre] for h, l in zip(horas, leads)}
        info = analizar_punto(por_hora, desde)
        if info:
            infos[nombre] = info
    if not infos:
        return None

    cabecera = [titulo]
    semaforo = linea_semaforo(alertas)
    if semaforo:
        cabecera.append(semaforo)
    cabecera += lineas_zonas_con_alerta(alertas)

    novedades = set(alertas_de_hoy_por_zona(alertas))      # las localidades con alerta ya estan arriba
    cuerpo = []

    fuertes = []
    for nombre, info in infos.items():
        cand = [(t["vmax"], t["dir"], t["nombre"]) for t in info["tramos"] if t["vmax"] is not None]
        if cand:
            v, d, tramo = max(cand, key=lambda x: x[0])
            if v >= UMBRAL_VIENTO_FUERTE_KMH:
                novedades.add(nombre)
                fuertes.append(f"{escape(nombre)} {_num(v)} km/h" + (f" del {cardinal(d)}" if d is not None else "")
                               + f" ({tramo.lower()})")
    if fuertes:
        cuerpo.append("💨 <b>Viento fuerte:</b> " + ", ".join(fuertes))
    else:
        todos = [t["vmax"] for info in infos.values() for t in info["tramos"] if t["vmax"] is not None]
        if todos:
            cuerpo.append(f"💨 Sin viento fuerte (máx. {_num(max(todos))} km/h)")

    intensa, con_lluvia = [], []
    for nombre, info in infos.items():
        total = sum(t["lluvia"] for t in info["tramos"])
        if total >= UMBRAL_LLUVIA_NOTABLE_MM:
            novedades.add(nombre)
            pico = max(info["tramos"], key=lambda t: t["lluvia"])
            texto = f"{escape(nombre)} {_mm(total)} mm ({pico['nombre'].lower()})"
            (intensa if max(t["lluvia_max"] for t in info["tramos"]) >= UMBRAL_LLUVIA_INTENSA_MMH else con_lluvia).append(texto)
    if intensa:
        cuerpo.append("🌧️ <b>Lluvia intensa:</b> " + ", ".join(intensa))
    if con_lluvia:
        cuerpo.append("🌧️ Lluvia: " + ", ".join(con_lluvia))
    if not intensa and not con_lluvia:
        cuerpo.append("🌧️ Sin lluvia prevista")

    mins = [i["tmin"] for i in infos.values() if i["tmin"] is not None]
    maxs = [i["tmax"] for i in infos.values() if i["tmax"] is not None]
    if mins and maxs:
        cuerpo.append(f"🌡️ {_rango(min(mins), max(maxs)).replace('–', ' a ')} °C")

    calmas = [n for n in infos if n not in novedades]
    if calmas and len(calmas) < len(infos):
        cuerpo.append("✅ Sin novedades: " + ", ".join(escape(n) for n in calmas))

    pie = ["ℹ️ El modelo no informa tormentas eléctricas ni ráfagas: eso lo avisan las alertas del SMN.",
           f"🔗 Alertas y recomendaciones oficiales: {URL_ALERTAS_SMN}"]
    return ["\n".join(cabecera) + "\n\n" + "\n".join(cuerpo) + "\n\n" + "\n".join(pie)]


def calcular_pronostico(actualizacion=False, alertas=None):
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
    mensajes = armar_mensajes(series, leads, horas, ciclo, desde, actualizacion, alertas)
    if not mensajes:
        raise RuntimeError("El modelo no devolvio datos utilizables para armar el pronostico.")
    return mensajes


def pronostico_diario(actualizacion=False, forzar=False):
    hoy = datetime.now(HUSO_ARG).strftime("%Y-%m-%d")
    marca = "_pronostico_actualizacion" if actualizacion else "_pronostico"
    estado = cargar_estado()
    if not forzar and estado.get(marca) == hoy:
        print("Pronostico: ya se envio hoy, no se repite.")
        ping_monitor(MONITOR_PRONOSTICO, True)
        return

    alertas = consultar_alertas()
    try:
        mensajes = calcular_pronostico(actualizacion, alertas)
    except Exception as e:
        print(f"Pronostico: {type(e).__name__}: {e}")
        ping_monitor(MONITOR_PRONOSTICO, False)
        sys.exit(1)

    for k, mensaje in enumerate(mensajes):
        if k:
            time.sleep(1)
        enviar_telegram(mensaje, html=True, silencioso=True)    # el pronostico de rutina llega sin sonido
    print(f"Pronostico enviado ({len(mensajes)} mensaje/s).")

    estado = cargar_estado()          # se vuelve a leer por si cambio mientras se armaba el mensaje
    estado[marca] = hoy
    guardar_estado(estado)
    ping_monitor(MONITOR_PRONOSTICO, True)


# ======================= Diagnostico =======================

def diagnostico():
    """Muestra en el registro que datos entrega el SMN. No publica nada en el canal."""
    print("\n===== DIAGNOSTICO DE DATOS DEL SMN =====")
    alertas = consultar_alertas()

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
            for m in calcular_pronostico(False, alertas):
                print(m)
                print("--- (fin del mensaje) ---")
    except (Exception, SystemExit) as e:
        print(f"FALLO: {type(e).__name__}: {e}")

    print("\n[2] Alertas oficiales (CAP)")
    try:
        for g in alertas["grupos"]:
            print("---")
            print(g["mensaje"])
        print(f"Listados del SMN leidos: {ESTADO_FEEDS['leidos']} (con error: {ESTADO_FEEDS['fallidos']})")
        print("Campos que el SMN incluye en sus alertas:", ", ".join(sorted(ETIQUETAS_CAP_VISTAS)) or "(ninguna alerta vigente para ver)")
        print("Campos de la cabecera de cada aviso:", ", ".join(sorted(ETIQUETAS_RAIZ_VISTAS)) or "(ninguno)")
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
        pronostico_diario("--actualizacion" in sys.argv, "--forzar" in sys.argv)
    else:
        try:
            ok = revisar_alertas()
        except Exception:
            ping_monitor(MONITOR_ALERTAS, False)
            raise
        ping_monitor(MONITOR_ALERTAS, ok)


if __name__ == "__main__":
    main()
