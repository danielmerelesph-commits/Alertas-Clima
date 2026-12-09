"""
Alertas de clima a corto plazo para guardavidas (Posadas, Misiones).

Consulta el pronóstico de Open-Meteo (gratis, sin clave) y, si se cumple
alguna regla, publica un aviso en un canal de Telegram.

Uso:
    export TELEGRAM_TOKEN="123456:ABC..."      # token que te da @BotFather
    export TELEGRAM_CHAT_ID="@micanal"         # o el id numérico (-100...) si es privado
    python alertas_clima.py            # revisa y avisa si hace falta
    python alertas_clima.py --test     # manda un mensaje de prueba
"""

import json
import os
import sys
import time
import urllib.parse
import urllib.request
from pathlib import Path

# ---------- Configuración (ajustá a gusto) ----------
LAT, LON = -27.3671, -55.8961        # Posadas, Misiones
HORAS_A_REVISAR = 3                  # ventana de pronóstico a mirar
UMBRAL_RAFAGAS_KMH = 50              # ráfagas de viento
UMBRAL_LLUVIA_MM = 10                # lluvia acumulada en la ventana
UMBRAL_SENSACION_C = 38              # sensación térmica alta
HORAS_ENTRE_AVISOS = 3               # no repetir el mismo aviso antes de esto
ARCHIVO_ESTADO = Path(__file__).with_name("ultimos_avisos.json")
CODIGOS_TORMENTA = {95, 96, 99}      # tormenta eléctrica según Open-Meteo
# -----------------------------------------------------

TOKEN = os.environ.get("TELEGRAM_TOKEN")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID")


def pedir_pronostico():
    params = {
        "latitude": LAT,
        "longitude": LON,
        "hourly": "weather_code,precipitation,wind_gusts_10m,apparent_temperature",
        "timezone": "America/Argentina/Buenos_Aires",
        "forecast_days": 2,
        "wind_speed_unit": "kmh",
    }
    url = "https://api.open-meteo.com/v1/forecast?" + urllib.parse.urlencode(params)
    with urllib.request.urlopen(url, timeout=20) as r:
        return json.load(r)["hourly"]


def proximas_horas(hourly):
    """Devuelve los índices de las próximas HORAS_A_REVISAR horas."""
    ahora = time.strftime("%Y-%m-%dT%H:00")
    horas = hourly["time"]
    inicio = next((i for i, h in enumerate(horas) if h >= ahora), 0)
    return range(inicio, inicio + HORAS_A_REVISAR)


def evaluar(hourly):
    """Devuelve un dict {clave_de_alerta: mensaje} con las alertas activas."""
    idx = list(proximas_horas(hourly))
    alertas = {}

    codigos = [hourly["weather_code"][i] for i in idx]
    if any(c in CODIGOS_TORMENTA for c in codigos):
        alertas["tormenta"] = (
            f"⛈️ Posible tormenta eléctrica en las próximas {HORAS_A_REVISAR} horas. "
            "Evaluar sacar a la gente del agua."
        )

    rafaga = max(hourly["wind_gusts_10m"][i] for i in idx)
    if rafaga >= UMBRAL_RAFAGAS_KMH:
        alertas["viento"] = f"💨 Ráfagas de hasta {rafaga:.0f} km/h previstas."

    lluvia = sum(hourly["precipitation"][i] for i in idx)
    if lluvia >= UMBRAL_LLUVIA_MM:
        alertas["lluvia"] = f"🌧️ Lluvia intensa prevista: unos {lluvia:.0f} mm en {HORAS_A_REVISAR} horas."

    sensacion = max(hourly["apparent_temperature"][i] for i in idx)
    if sensacion >= UMBRAL_SENSACION_C:
        alertas["calor"] = f"🥵 Sensación térmica de hasta {sensacion:.0f} °C. Hidratarse y buscar sombra."

    return alertas


def cargar_estado():
    try:
        return json.loads(ARCHIVO_ESTADO.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def guardar_estado(estado):
    ARCHIVO_ESTADO.write_text(json.dumps(estado))


def enviar_telegram(texto):
    url = f"https://api.telegram.org/bot{TOKEN}/sendMessage"
    datos = urllib.parse.urlencode({"chat_id": CHAT_ID, "text": texto}).encode()
    with urllib.request.urlopen(url, data=datos, timeout=20) as r:
        r.read()


def main():
    if not TOKEN or not CHAT_ID:
        sys.exit("Faltan las variables TELEGRAM_TOKEN y TELEGRAM_CHAT_ID.")

    if "--test" in sys.argv:
        enviar_telegram("✅ Prueba: el bot de alertas del clima funciona.")
        print("Mensaje de prueba enviado.")
        return

    alertas = evaluar(pedir_pronostico())
    estado = cargar_estado()
    ahora = time.time()

    nuevas = []
    for clave, mensaje in alertas.items():
        ultimo = estado.get(clave, 0)
        if ahora - ultimo >= HORAS_ENTRE_AVISOS * 3600:
            nuevas.append(mensaje)
            estado[clave] = ahora

    if nuevas:
        enviar_telegram("⚠️ ALERTA CLIMA - Posadas\n\n" + "\n".join(nuevas))
        guardar_estado(estado)
        print(f"Enviadas {len(nuevas)} alertas.")
    else:
        print("Sin alertas nuevas.")


if __name__ == "__main__":
    main()
