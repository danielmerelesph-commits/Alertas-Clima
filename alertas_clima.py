"""
Bot de clima para guardavidas (Posadas, Misiones) con datos del
Servicio Meteorologico Nacional (SMN).

Dos funciones:
  1. Alertas oficiales del SMN (formato CAP): avisa si Posadas esta dentro de la zona.
  2. Pronostico diario (se publica a las 8 AM con --pronostico), tomado de la API
     que usa la propia pagina smn.gob.ar.

Uso:
    export TELEGRAM_TOKEN="123456:ABC..."
    export TELEGRAM_CHAT_ID="-1005841011134"
    python alertas_clima.py                # revisa alertas oficiales y avisa si hay nuevas
    python alertas_clima.py --pronostico   # publica el pronostico del dia (8 AM)
    python alertas_clima.py --pronostico --actualizacion   # actualizacion (13 hs)
    python alertas_clima.py --test         # mensaje de prueba
"""

import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from pathlib import Path

# ---------- Configuracion ----------
LAT, LON = -27.3671, -55.8961        # Posadas, Misiones
ARCHIVO_ESTADO = Path(__file__).with_name("ultimos_avisos.json")

# Alertas oficiales (CAP)
FEEDS_SMN = [
    "https://ssl.smn.gob.ar/CAP/AR.php",
    "https://ssl.smn.gob.ar/feeds/CAP/avisocortoplazo/rss_acpCAP.xml",
]
MAX_ALERTAS_SMN_A_LEER = 40
PALABRAS_ZONA = ("misiones", "posadas")
URL_ALERTAS_SMN = "https://www.smn.gob.ar/alertas"

# Pronostico (API que usa la web del SMN; no es una API oficial y puede cambiar)
PAGINA_SMN = "https://www.smn.gob.ar/"
API_SMN = "https://ws1.smn.gob.ar/v1"
LOCATION_ID_SMN = None   # si conoces el id de Posadas en el SMN, ponelo aca (ej. 1234)
NOMBRE_LUGAR = "Posadas"
# -----------------------------------

TOKEN = os.environ.get("TELEGRAM_TOKEN")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID")

NS = {"cap": "urn:oasis:names:tc:emergency:cap:1.2"}
CABECERAS = {"User-Agent": "Mozilla/5.0 (alertas-clima-guardavidas)"}
SEVERIDAD = {"Minor": "Leve", "Moderate": "Moderada", "Severe": "Severa", "Extreme": "Extrema"}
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


def _primero(d, *claves):
    """Primer valor no vacio de un dict entre varias claves posibles."""
    if isinstance(d, dict):
        for c in claves:
            if d.get(c) not in (None, ""):
                return d[c]
    return None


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
    ahora = datetime.now(timezone.utc)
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
        if "<alert" in texto[:2000] and "urn:oasis:names:tc:emergency:cap" in texto[:3000]:
            directos.append(texto)
        enlaces += re.findall(r"https?://[^\s\"'<>]+?\.xml", texto)

    enlaces = sorted(set(enlaces), key=lambda u: u.rsplit("/", 1)[-1], reverse=True)
    enlaces = [u for u in enlaces if "/CAP_" in u][:MAX_ALERTAS_SMN_A_LEER]
    print(f"SMN alertas: {len(enlaces)} archivos CAP encontrados en los feeds.")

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


# ======================= Pronostico diario =======================

def obtener_token():
    """La web del SMN guarda un token en su codigo; la API lo pide en cada consulta."""
    html = descargar(PAGINA_SMN)
    m = re.search(r"localStorage\.setItem\(\s*['\"]token['\"]\s*,\s*['\"]([^'\"]+)['\"]", html)
    if not m:
        raise RuntimeError(
            "No encontre el token en smn.gob.ar (la pagina cambio o bloqueo el acceso automatico)."
        )
    return m.group(1)


def api_smn(ruta, token):
    ultimo_error = None
    for esquema in ("JWT", "Bearer"):
        try:
            texto = descargar(API_SMN + ruta, {"Authorization": f"{esquema} {token}"})
            return json.loads(texto)
        except urllib.error.HTTPError as e:
            ultimo_error = f"HTTP {e.code} en {ruta}"
            if e.code not in (401, 403):
                break
        except Exception as e:
            ultimo_error = f"{type(e).__name__}: {e}"
            break
    raise RuntimeError(f"Fallo la API del SMN: {ultimo_error}")


def ubicar(token):
    if LOCATION_ID_SMN:
        return str(LOCATION_ID_SMN), NOMBRE_LUGAR
    data = api_smn(f"/georef/location/coord?lat={LAT}&lon={LON}", token)
    if isinstance(data, list) and data:
        data = data[0]
    loc_id = _primero(data, "id", "location_id")
    if loc_id is None:
        print("No pude sacar el id de la ubicacion. Respuesta del SMN:")
        print(json.dumps(data, ensure_ascii=False)[:1500])
        sys.exit(1)
    return str(loc_id), _primero(data, "name", "nombre") or NOMBRE_LUGAR


def _descripcion(periodo):
    if not isinstance(periodo, dict):
        return None
    w = periodo.get("weather")
    if isinstance(w, dict):
        return _primero(w, "description", "desc", "text")
    return _primero(periodo, "description", "desc", "text", "weather")


def resumir_pronostico(data, nombre, actualizacion=False):
    """Arma el texto del dia a partir de la respuesta del SMN. None si no entiende el formato."""
    dias = _primero(data, "forecast", "forecasts", "days") if isinstance(data, dict) else data
    if not isinstance(dias, list) or not dias:
        return None
    hoy = dias[0]

    hoy_txt = datetime.now(HUSO_ARG).strftime("%d/%m")
    if actualizacion:
        lineas = [f"🔄 Actualización del pronóstico del SMN ({hoy_txt}, 13 hs) - {nombre}"]
    else:
        lineas = [f"📅 Pronóstico del SMN para hoy ({hoy_txt}) - {nombre}"]

    tmin = _primero(hoy, "temp_min", "tmin", "min", "temperature_min")
    tmax = _primero(hoy, "temp_max", "tmax", "max", "temperature_max")
    if tmin is not None or tmax is not None:
        lineas.append(f"🌡️ Mínima {tmin if tmin is not None else '?'} °C / Máxima {tmax if tmax is not None else '?'} °C")

    for etiqueta, claves in (
        ("Mañana", ("morning", "manana", "mañana")),
        ("Tarde", ("afternoon", "tarde")),
        ("Noche", ("night", "noche")),
    ):
        if actualizacion and etiqueta == "Mañana":
            continue  # a las 13 la mañana ya pasó
        desc = _descripcion(_primero(hoy, *claves))
        if desc:
            lineas.append(f"• {etiqueta}: {desc}")

    if len(lineas) == 1:
        return None
    lineas.append("Fuente: Servicio Meteorológico Nacional (smn.gob.ar)")
    return "\n".join(lineas)


def pronostico_diario(actualizacion=False):
    try:
        token = obtener_token()
        loc_id, nombre = ubicar(token)
        data = api_smn(f"/forecast/location/{loc_id}", token)
    except Exception as e:
        print(f"Pronostico: {e}")
        sys.exit(1)

    texto = resumir_pronostico(data, nombre, actualizacion)
    if not texto:
        print("Pronostico: no pude interpretar la respuesta del SMN. Primeros datos:")
        print(json.dumps(data, ensure_ascii=False)[:2000])
        sys.exit(1)

    try:
        vigentes = alertas_smn()
    except Exception:
        vigentes = {}
    if vigentes:
        texto += f"\n\n⚠️ Hay {len(vigentes)} alerta(s) oficial(es) vigente(s) para la zona. Más info: {URL_ALERTAS_SMN}"

    enviar_telegram(texto)
    print("Pronostico enviado.")


# ======================= Principal =======================

def main():
    if not TOKEN or not CHAT_ID:
        sys.exit("Faltan las variables TELEGRAM_TOKEN y TELEGRAM_CHAT_ID.")

    if "--test" in sys.argv:
        enviar_telegram("✅ Prueba: el bot de alertas del clima funciona.")
        print("Mensaje de prueba enviado.")
    elif "--pronostico" in sys.argv:
        pronostico_diario("--actualizacion" in sys.argv)
    else:
        revisar_alertas()


if __name__ == "__main__":
    main()
