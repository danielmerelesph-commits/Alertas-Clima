"""
Bot de clima para guardavidas (Posadas, Misiones) con datos oficiales del
Servicio Meteorologico Nacional (SMN).

Fuentes (las dos son publicas y oficiales del SMN):
  1. Alertas meteorologicas en formato CAP (ssl.smn.gob.ar).
  2. Pronostico del modelo numerico WRF del SMN (datos abiertos en AWS, resolucion 4 km):
     temperatura, viento y lluvia hora por hora para el punto de Posadas.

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
from math import cos, radians, sqrt
from pathlib import Path

# ---------- Configuracion ----------
LAT, LON = -27.3671, -55.8961        # Posadas, Misiones
NOMBRE_LUGAR = "Posadas"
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


def enviar_telegram(texto):
    url = f"https://api.telegram.org/bot{TOKEN}/sendMessage"
    datos = urllib.parse.urlencode({"chat_id": CHAT_ID, "text": texto[:4000]}).encode()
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


def leer_cap(xml_texto):
    """Alertas vigentes de un archivo CAP que afectan a Posadas."""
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

        afecta = False
        for area in info.findall("cap:area", NS):
            nombre = _texto(area, "areaDesc").lower()
            if any(p in nombre for p in PALABRAS_ZONA):
                afecta = True
            for pol in area.findall("cap:polygon", NS):
                puntos = parsear_poligono(pol.text or "")
                if len(puntos) >= 3 and punto_en_poligono(LAT, LON, puntos):
                    afecta = True
        if not afecta:
            continue

        resultado.append({
            "id": ident,
            "evento": _texto(info, "event") or "Alerta",
            "severidad": SEVERIDAD.get(_texto(info, "severity"), _texto(info, "severity")),
            "titulo": _texto(info, "headline"),
            "descripcion": _texto(info, "description"),
            "desde": _fecha_corta(_texto(info, "onset")),
            "hasta": _fecha_corta(expira.isoformat()) if expira else "",
        })
    return resultado


def alertas_smn():
    """Devuelve {clave: mensaje} con las alertas oficiales vigentes para Posadas."""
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

    alertas = {}
    for a in cruda:
        partes = [f"🚨 ALERTA OFICIAL SMN: {a['evento']} (severidad {a['severidad']})"]
        if a["titulo"]:
            partes.append(a["titulo"])
        if a["desde"] or a["hasta"]:
            partes.append(f"Vigencia: {a['desde'] or '?'} a {a['hasta'] or '?'}")
        if a["descripcion"]:
            partes.append(a["descripcion"][:500])
        partes.append(f"Más info: {URL_ALERTAS_SMN}")
        alertas["smn:" + a["id"]] = "\n".join(partes)

    print(f"SMN alertas: {len(alertas)} alertas vigentes para Posadas.")
    return alertas


def revisar_alertas():
    try:
        alertas = alertas_smn()
    except Exception as e:
        print(f"SMN alertas: error inesperado ({e})")
        alertas = {}

    ahora = time.time()
    estado = cargar_estado()
    estado = {k: v for k, v in estado.items() if ahora - v < 7 * 86400}

    nuevas = []
    for clave, mensaje in alertas.items():
        if clave not in estado:          # cada alerta oficial se avisa una sola vez
            nuevas.append(mensaje)
            estado[clave] = ahora

    if nuevas:
        enviar_telegram("⚠️ ALERTA SMN - Posadas\n\n" + "\n\n".join(nuevas))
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


def punto_mas_cercano(ds):
    """(fila, columna, lat, lon, distancia_km) del punto de la grilla mas cercano a Posadas."""
    import numpy as np
    lat = np.ma.filled(ds.variables["lat"][:], np.nan).astype("float64")
    lon = np.ma.filled(ds.variables["lon"][:], np.nan).astype("float64")
    if lat.ndim == 3:
        lat, lon = lat[0], lon[0]
    if lat.ndim == 1:                      # grilla regular
        j = int(np.nanargmin(np.abs(lat - LAT)))
        i = int(np.nanargmin(np.abs(lon - LON)))
        d2 = (lat[j] - LAT) ** 2 + ((lon[i] - LON) * cos(radians(LAT))) ** 2
        return j, i, float(lat[j]), float(lon[i]), 111.19 * sqrt(d2)
    d = (lat - LAT) ** 2 + ((lon - LON) * cos(radians(LAT))) ** 2
    j, i = np.unravel_index(np.nanargmin(d), d.shape)
    return int(j), int(i), float(lat[j, i]), float(lon[j, i]), 111.19 * sqrt(float(d[j, i]))


def _valor(ds, nombre, j, i):
    import numpy as np
    v = ds.variables.get(nombre)
    if v is None:
        return None
    x = v[0, j, i] if v.ndim == 3 else v[j, i]
    f = float(np.ma.filled(x, np.nan))
    return None if f != f else f


def leer_instante(ruta, idx=None):
    ds = abrir_nc(ruta)
    try:
        if idx is None:
            idx = punto_mas_cercano(ds)
        return {v: _valor(ds, v, idx[0], idx[1]) for v in VARIABLES}, idx
    finally:
        ds.close()


def obtener_series(ciclo, leads):
    """Descarga los archivos horarios y devuelve {lead: valores en el punto de Posadas}.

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


def resumir_bloque(nombre, ini, fin, desde, por_hora):
    """Texto de un tramo del dia, o None si ya paso / no hay datos."""
    inst = [por_hora[h] for h in range(max(ini, desde), fin) if h in por_hora]
    if not inst:
        return None

    temps = [d["T2"] for d in inst if d["T2"] is not None]
    vientos = [(d["magViento10"] * 3.6, d["dirViento10"]) for d in inst if d["magViento10"] is not None]
    lluvias = [por_hora[h]["PP"] for h in range(max(ini + 1, desde + 1), fin + 1)
               if h in por_hora and por_hora[h]["PP"] is not None]

    partes = []
    if temps:
        partes.append(f"{_rango(min(temps), max(temps))} °C")
    if vientos:
        vmin = min(v for v, _ in vientos)
        vmax, dmax = max(vientos, key=lambda x: x[0])
        txt = f"viento {_rango(vmin, vmax)} km/h"
        if dmax is not None:
            txt += f" del {cardinal(dmax)}"
        partes.append(txt)
    total = sum(lluvias)
    if total < 0.2:
        partes.append("sin lluvia")
    else:
        fmt = f"{total:.1f}" if total < 10 else f"{total:.0f}"
        partes.append(f"lluvia {fmt} mm (máx. {max(lluvias):.1f} mm/h)")
    return f"• {nombre} ({ini}–{fin} h): " + " · ".join(partes)


def armar_texto(series, leads, horas, ciclo, desde, actualizacion):
    por_hora = {h: series[l] for h, l in zip(horas, leads)}
    hoy_txt = datetime.now(HUSO_ARG).strftime("%d/%m")
    if actualizacion:
        titulo = f"🔄 Actualización del pronóstico del SMN ({hoy_txt}, {desde} hs) - {NOMBRE_LUGAR}"
    else:
        titulo = f"📅 Pronóstico del SMN para hoy ({hoy_txt}) - {NOMBRE_LUGAR}"
    lineas = [titulo]

    temps = [por_hora[h]["T2"] for h in horas if h < 24 and por_hora[h]["T2"] is not None]
    if temps:
        lineas.append(f"🌡️ Temperatura: {_rango(min(temps), max(temps)).replace('–', ' a ')} °C")

    hay_bloques = False
    for nombre, ini, fin in BLOQUES:
        linea = resumir_bloque(nombre, ini, fin, desde, por_hora)
        if linea:
            lineas.append(linea)
            hay_bloques = True
    if not hay_bloques:
        return None

    lineas.append(
        f"Fuente: modelo numérico oficial del SMN (ciclo {ciclo:%H} UTC, 4 km). "
        "Es un pronóstico de modelo, no incluye ráfagas ni probabilidad de tormenta."
    )
    return "\n".join(lineas)


def calcular_pronostico(actualizacion=False):
    ahora_arg = datetime.now(HUSO_ARG)
    desde = max(ahora_arg.hour, 6) if actualizacion else 6
    instantes = instantes_locales(desde)
    horas = list(range(desde, 25))

    ciclo, leads = elegir_ciclo(instantes)
    if ciclo is None:
        raise RuntimeError("No encontre un ciclo del modelo del SMN con todas las horas necesarias.")
    print(f"Pronostico: usando el ciclo {ciclo:%Y-%m-%d %H} UTC, horas {min(leads)} a {max(leads)}.")

    series, idx = obtener_series(ciclo, leads)
    print(f"Pronostico: punto de grilla a {idx[4]:.1f} km de {NOMBRE_LUGAR} (lat {idx[2]:.3f}, lon {idx[3]:.3f}).")
    texto = armar_texto(series, leads, horas, ciclo, desde, actualizacion)
    if not texto:
        raise RuntimeError("El modelo no devolvio datos utilizables para armar el pronostico.")
    return texto


def pronostico_diario(actualizacion=False):
    try:
        texto = calcular_pronostico(actualizacion)
    except Exception as e:
        print(f"Pronostico: {type(e).__name__}: {e}")
        sys.exit(1)

    try:
        vigentes = alertas_smn()
    except Exception:
        vigentes = {}
    if vigentes:
        texto += (f"\n\n⚠️ Hay {len(vigentes)} alerta(s) oficial(es) vigente(s) para la zona. "
                  f"Más info: {URL_ALERTAS_SMN}")

    enviar_telegram(texto)
    print("Pronostico enviado.")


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
                    idx = punto_mas_cercano(ds)
                    print(f"Punto de la grilla mas cercano a {NOMBRE_LUGAR}: "
                          f"lat {idx[2]:.3f}, lon {idx[3]:.3f} ({idx[4]:.1f} km)")
                    print("Valores en ese punto:", {v: _valor(ds, v, idx[0], idx[1]) for v in VARIABLES})
                finally:
                    ds.close()
            print("\n--- Asi quedaria el mensaje de las 8 ---")
            print(calcular_pronostico(False))
    except (Exception, SystemExit) as e:
        print(f"FALLO: {type(e).__name__}: {e}")

    print("\n[2] Alertas oficiales (CAP)")
    try:
        for mensaje in alertas_smn().values():
            print("---")
            print(mensaje)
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
