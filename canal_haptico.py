#!/usr/bin/env python3
"""
Canal háptico: manda letras como vibraciones a un teléfono Android, esté en la red que esté.

Cómo usarlo, en la Mac:

    python3 canal_haptico.py

  1. En la computadora se abre sola la página para ENVIAR.
  2. En esa página sale el enlace para el teléfono, con su código QR. Ábrelo en el
     Android con Chrome y toca "Activar". Sirve con cualquier WiFi y con datos móviles.

El enlace del teléfono es una dirección pública de internet que se abre sola al encender
el canal y cambia cada vez que lo enciendes. Si el teléfono no logra abrirlo (hay redes que
bloquean ciertas direcciones), en la página de enviar está el botón «Probar otra dirección».
Las direcciones que menos redes bloquean son las de Cloudflare: si en la Mac está instalado
cloudflared (brew install cloudflared), el canal lo usa primero, él solo.
Para que no salga a internet y funcione solo dentro de tu WiFi, como antes:

    python3 canal_haptico.py --solo-wifi

No hay que instalar nada más: solo usa lo que ya traen Python 3 y la Mac.
"""

import argparse
import hmac
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs

# ─────────────── El código de vibraciones (se cambia aquí) ───────────────

LETRAS = "abcdef"      # la primera letra vibra PRIMERA veces; cada letra siguiente, una vez más
PRIMERA = 2            # A = 2, porque una sola vibración ya significa "sí" o "no"

PULSO = 200            # ms que dura cada vibración de una letra
PAUSA = 300            # ms de silencio entre las vibraciones de una misma letra
ENTRE_LETRAS = 1500    # ms de silencio entre una letra y la siguiente
ENTRE_PALABRAS = 3000  # ms de silencio entre una palabra y la siguiente
SI = 150               # "sí": una vibración rápida
NO = 1500              # "no": una vibración larga
PRUEBA = [PULSO, PAUSA, PULSO, PAUSA, 1000]  # botón «Probar»: dos pulsos como los de una letra y uno largo

# Fuerza. Chrome no deja elegir la fuerza de la vibración; para que se sienta más suave,
# el teléfono parte cada vibración en pulsos muy cortos: (nombre, ms que vibra, ms que calla).
FUERZAS = [
    ("Muy suave", 8, 24),
    ("Suave", 10, 16),
    ("Media", 12, 12),
    ("Fuerte", 16, 8),
    ("Máxima", 0, 0),  # sin partir: la vibración de siempre
]
FUERZA = 3             # la que trae puesta la página de enviar: 1 = muy suave … 5 = máxima

MAX_LETRAS = 40       # tope por mensaje, para no dejar el teléfono vibrando minutos

SIN_ACENTOS = str.maketrans("áéíóúü", "aeiouu")


def veces(letra):
    return LETRAS.index(letra) + PRIMERA


def paso(etiqueta, patron, silencio=ENTRE_LETRAS):
    """Un paso es lo que el teléfono vibra de un tirón, más el silencio que deja después.

    `patron` va en el formato de navigator.vibrate: vibra, calla, vibra, calla… (en ms).
    """
    return {"etiqueta": etiqueta, "patron": patron, "silencio": silencio}


def pasos_de_texto(texto):
    limpio = " ".join(texto.lower().translate(SIN_ACENTOS).split())
    if not limpio:
        raise ValueError("Escribe al menos una letra.")
    if len(limpio) > MAX_LETRAS:
        raise ValueError("Máximo %d letras por mensaje." % MAX_LETRAS)
    sin_codigo = sorted(set(limpio) - set(LETRAS) - {" "})
    if sin_codigo:
        raise ValueError("Todavía no hay vibración para: %s. Por ahora solo de la %s a la %s."
                         % (" ".join(sin_codigo).upper(), LETRAS[0].upper(), LETRAS[-1].upper()))
    pasos = []
    for letra in limpio:
        if letra == " ":
            pasos[-1]["silencio"] = ENTRE_PALABRAS
        else:
            pasos.append(paso(letra.upper(), ([PULSO, PAUSA] * veces(letra))[:-1]))
    return limpio.upper(), pasos


def armar(pedido):
    """Convierte lo que pide la página de enviar en (texto para mostrar, pasos de vibración)."""
    if pedido.get("tipo") == "prueba":
        return "PRUEBA", [paso("", PRUEBA)]
    if pedido.get("tipo") == "si":
        return "SÍ", [paso("SÍ", [SI])]
    if pedido.get("tipo") == "no":
        return "NO", [paso("NO", [NO])]
    return pasos_de_texto(str(pedido.get("texto", "")))


def fuerza_de(pedido):
    """La fuerza que eligió la página de enviar: (su nombre, pulsos).

    `pulsos` es [ms que vibra, ms que calla] de cada pulso, o None para vibrar como siempre.
    """
    nivel = pedido.get("fuerza")
    if not (type(nivel) is int and 1 <= nivel <= len(FUERZAS)):
        nivel = FUERZA
    nombre, vibra, calla = FUERZAS[nivel - 1]
    return nombre, ([vibra, calla] if vibra else None)


# ─────────────── Reparto de mensajes a los teléfonos ───────────────

class Canal:
    """Entrega cada mensaje a los teléfonos conectados y recuerda si vibraron.

    El teléfono pregunta sin parar "¿hay algo para mí?". Si no hay nada, la respuesta se
    retiene unos segundos, y así el mensaje sale en el instante en que se manda. Son
    peticiones web cortas y normales: pasan por cualquier red y por la dirección pública.
    """

    ESPERA = 10  # segundos que se retiene la pregunta de un teléfono mientras no hay mensajes
    VIVO = 15    # segundos sin preguntar tras los que un teléfono se da por desconectado
    CADUCA = 6   # segundos que un mensaje espera al teléfono; si no lo recoge, se tira para que no vibre tarde

    def __init__(self):
        self.candado = threading.Condition()
        self.telefonos = {}   # id del teléfono → {"cola", "latido", "visible"}
        self.resultados = {}  # id del mensaje → True (vibró) / False (llegó, pero no vibró)
        self.ultimo = 0

    def _avisar(self):
        print("  Teléfonos conectados: %d" % len(self.telefonos), flush=True)

    def _contar(self):
        """Olvida los teléfonos que dejaron de preguntar y cuenta el resto: (listos, con la página oculta)."""
        ahora = time.monotonic()
        dormidos = [t for t, datos in self.telefonos.items() if ahora - datos["latido"] > self.VIVO]
        for telefono in dormidos:
            del self.telefonos[telefono]
        if dormidos:
            self._avisar()
        listos = sum(1 for datos in self.telefonos.values() if datos["visible"])
        return listos, len(self.telefonos) - listos

    def recoger(self, telefono, visible, visto):
        """Lo que el teléfono pregunta sin parar: "¿hay mensajes después del número `visto`?".

        Devuelve None la primera vez que pregunta un teléfono: se le contesta enseguida, para
        que sepa que ya está conectado. Después espera hasta ESPERA segundos a que haya algo.
        """
        with self.candado:
            self._contar()
            actual = self.telefonos.get(telefono)
            if actual is None:
                self.telefonos[telefono] = {"cola": [], "latido": time.monotonic(), "visible": visible}
                self._avisar()
                return None
            actual["latido"] = time.monotonic()
            actual["visible"] = visible
            limite = actual["latido"] + self.ESPERA
            while True:
                ahora = time.monotonic()
                # Un mensaje sale de la cola cuando el teléfono avisa que ya lo recibió, o cuando caduca.
                actual["cola"] = [(hora, mensaje) for hora, mensaje in actual["cola"]
                                  if mensaje["id"] > visto and ahora - hora < self.CADUCA]
                if actual["cola"] or ahora >= limite:
                    return [mensaje for _, mensaje in actual["cola"]]
                self.candado.wait(limite - ahora)

    def visible(self, telefono, visible):
        """El teléfono avisa, en el momento, si la página dejó de estar a la vista o volvió."""
        with self.candado:
            if telefono in self.telefonos:
                self.telefonos[telefono]["visible"] = visible

    def despedir(self, telefono):
        """El teléfono avisa que cerró la página."""
        with self.candado:
            if self.telefonos.pop(telefono, None):
                self._avisar()

    def enviar(self, pasos, pulsos=None):
        with self.candado:
            listos = self._contar()[0]
            self.ultimo += 1
            for datos in self.telefonos.values():
                datos["cola"].append((time.monotonic(), {"id": self.ultimo, "pasos": pasos, "pulsos": pulsos}))
            self.candado.notify_all()
            return self.ultimo, listos

    def confirmar(self, mensaje, vibro):
        with self.candado:
            self.resultados[mensaje] = vibro or self.resultados.get(mensaje, False)
            for viejo in sorted(self.resultados)[:-50]:
                del self.resultados[viejo]

    def estado(self):
        with self.candado:
            listos, ocultos = self._contar()
            return {"listos": listos, "ocultos": ocultos, "resultados": dict(self.resultados)}


CANAL = Canal()


# ─────────────── Código QR (para pasar el enlace al teléfono con su cámara) ───────────────

QR_BYTES = [(19, 7), (34, 10), (55, 15), (80, 20), (108, 26)]  # tamaños 1 a 5: (bytes de datos, bytes de corrección)
QR_MASCARAS = [
    lambda x, y: (x + y) % 2, lambda x, y: y % 2, lambda x, y: x % 3, lambda x, y: (x + y) % 3,
    lambda x, y: (x // 3 + y // 2) % 2, lambda x, y: x * y % 2 + x * y % 3,
    lambda x, y: (x * y % 2 + x * y % 3) % 2, lambda x, y: ((x + y) % 2 + x * y % 3) % 2,
]


def _por(x, y):
    """Multiplicación en el campo de 256 elementos que usa el QR."""
    z = 0
    for i in range(7, -1, -1):
        z = (z << 1) ^ ((z >> 7) * 0x11D)
        z ^= ((y >> i) & 1) * x
    return z


def _correccion(datos, cuantos):
    """Los bytes de corrección de errores (Reed-Solomon) que acompañan a `datos`."""
    divisor = [0] * (cuantos - 1) + [1]
    raiz = 1
    for _ in range(cuantos):
        for j in range(cuantos):
            divisor[j] = _por(divisor[j], raiz)
            if j + 1 < cuantos:
                divisor[j] ^= divisor[j + 1]
        raiz = _por(raiz, 2)
    resto = [0] * cuantos
    for byte in datos:
        factor = byte ^ resto.pop(0)
        resto.append(0)
        resto = [r ^ _por(d, factor) for r, d in zip(resto, divisor)]
    return resto


def _castigo(filas):
    """Qué tan difícil de leer queda un dibujo: la cuenta de puntos del estándar del QR."""
    lado = len(filas)
    lineas = ["".join("1" if negro else "0" for negro in fila) for fila in filas]
    lineas += ["".join(columna) for columna in zip(*lineas)]
    puntos = 0
    for linea in lineas:
        puntos += sum(len(tramo) - 2 for tramo in re.findall(r"0{5,}|1{5,}", linea))  # tramos largos de un color
        puntos += 40 * len(re.findall(r"(?=10111010000|00001011101)", "0000" + linea + "0000"))  # falsas esquinas
    puntos += 3 * sum(filas[y][x] == filas[y][x + 1] == filas[y + 1][x] == filas[y + 1][x + 1]
                      for y in range(lado - 1) for x in range(lado - 1))  # bloques de 2 × 2
    negros = sum(map(sum, filas))
    return puntos + 10 * int(abs(negros / lado ** 2 - 0.5) * 20)  # mucho más negro que blanco, o al revés


def qr(texto):
    """Los cuadritos de un código QR con `texto` dentro: una lista de filas, True = negro."""
    datos = texto.encode("utf-8")
    tamano = next((t for t, (cabe, _) in enumerate(QR_BYTES, 1) if len(datos) + 2 <= cabe), None)
    if not datos or tamano is None:
        raise ValueError("Ese texto no cabe en el código QR.")
    cabe, extra = QR_BYTES[tamano - 1]
    lado = 17 + 4 * tamano

    # 1. El texto en bytes: tipo de contenido, cuántos bytes son, los bytes y relleno hasta llenar.
    bits = "0100" + format(len(datos), "08b") + "".join(format(b, "08b") for b in datos) + "0000"
    palabras = [int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)]
    palabras = (palabras + [0xEC, 0x11] * cabe)[:cabe]
    bits = "".join(format(p, "08b") for p in palabras + _correccion(palabras, extra))

    # 2. Los dibujos fijos: las líneas de sincronía, las tres esquinas y el cuadrito de alineación.
    negro = [[False] * lado for _ in range(lado)]
    fijo = [[False] * lado for _ in range(lado)]

    def poner(x, y, valor):
        if 0 <= x < lado and 0 <= y < lado:
            negro[y][x], fijo[y][x] = valor, True

    def formato(mascara):
        """Los 15 bits que dicen el nivel de corrección y la máscara, en sus dos copias."""
        dato = 0b01000 | mascara
        resto = dato
        for _ in range(10):
            resto = (resto << 1) ^ ((resto >> 9) * 0x537)
        codigo = (dato << 10 | resto) ^ 0x5412
        for i in range(15):
            bit = codigo >> i & 1 == 1
            poner(*((8, i) if i < 6 else (8, i + 1) if i < 8 else (7, 8) if i == 8 else (14 - i, 8)), bit)
            poner(*((lado - 1 - i, 8) if i < 8 else (8, lado - 15 + i)), bit)
        poner(8, lado - 8, True)

    for i in range(lado):
        poner(6, i, i % 2 == 0)
        poner(i, 6, i % 2 == 0)
    for cx, cy in ((3, 3), (lado - 4, 3), (3, lado - 4)):
        for dx in range(-4, 5):
            for dy in range(-4, 5):
                poner(cx + dx, cy + dy, max(abs(dx), abs(dy)) not in (2, 4))
    if tamano > 1:
        for dx in range(-2, 3):
            for dy in range(-2, 3):
                poner(lado - 7 + dx, lado - 7 + dy, max(abs(dx), abs(dy)) != 1)
    formato(0)  # de momento solo aparta el sitio: la máscara se elige al final

    # 3. Los datos, en zigzag: columnas de dos en dos, de derecha a izquierda, subiendo y bajando.
    siguiente = iter(bits)
    derecha = lado - 1
    while derecha > 0:
        if derecha == 6:
            derecha = 5  # la columna 6 es de sincronía
        for paso in range(lado):
            y = lado - 1 - paso if (derecha + 1) & 2 == 0 else paso
            for x in (derecha, derecha - 1):
                if not fijo[y][x]:
                    negro[y][x] = next(siguiente, "0") == "1"
        derecha -= 2

    # 4. La máscara: se prueban las 8 y se queda la que deja el dibujo más fácil de leer.
    mejor = None
    for numero, mascara in enumerate(QR_MASCARAS):
        formato(numero)
        prueba = [[negro[y][x] != (not fijo[y][x] and mascara(x, y) == 0) for x in range(lado)]
                  for y in range(lado)]
        castigo = _castigo(prueba)
        if mejor is None or castigo < mejor[0]:
            mejor = (castigo, prueba)
    return mejor[1]


def qr_svg(texto):
    """El código QR de `texto` como imagen (SVG), con su margen blanco alrededor."""
    filas = qr(texto)
    lado = len(filas) + 8
    trazo = "".join("M%d %dh%dv1h-%dz" % (tramo.start() + 4, y + 4, len(tramo.group()), len(tramo.group()))
                    for y, fila in enumerate(filas)
                    for tramo in re.finditer("1+", "".join("1" if negro else "0" for negro in fila)))
    return ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" shape-rendering="crispEdges">'
            '<path fill="#fff" d="M0 0h%dv%dH0z"/><path d="%s"/></svg>' % (lado, lado, lado, lado, trazo))


# ─────────────── Dirección pública (para que el teléfono entre desde cualquier red) ───────────────

# Un "túnel" le presta a este servidor una dirección https de internet sin tocar el router:
# la Mac se conecta hacia afuera a un servicio gratuito, y ese servicio le pasa lo que llega
# a la dirección. Se prueban en este orden y se usa el primero que responde.
SSH = ["ssh", "-F", "/dev/null", "-T",
       "-o", "PubkeyAuthentication=no",  # entra como anónimo, sin enseñar tus llaves ssh
       "-o", "StrictHostKeyChecking=accept-new",
       "-o", "NumberOfPasswordPrompts=1",
       "-o", "ExitOnForwardFailure=yes",
       "-o", "ConnectTimeout=10",
       "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=2"]  # nota pronto si la conexión se cayó
TUNELES = [
    # (servicio, comando, cómo se ve la dirección entre lo que imprime, segundos que tarda en existir de verdad)
    ("Cloudflare",  # solo si está instalado (brew install cloudflared); es el más estable
     ["cloudflared", "tunnel", "--no-autoupdate", "--url", "http://127.0.0.1:PUERTO"],
     r"https://(?!api\.)[a-z0-9-]+\.trycloudflare\.com", 6),
    ("localhost.run",
     SSH + ["-R", "80:127.0.0.1:PUERTO", "nokey@localhost.run"],
     r"https://[a-z0-9-]+\.lhr\.life|(?<=tls termination, )https://[^\s,]+", 0),
    ("Pinggy",  # va por el puerto 443, que casi ninguna red bloquea; al abrir el enlace enseña primero una página de aviso
     SSH + ["-p", "443", "-R", "0:127.0.0.1:PUERTO", "http@free.pinggy.io"],
     r"https://[a-z0-9.-]*pinggy[a-z0-9.-]*\.(?!io\b)[a-z]+", 0),
]


class Tunel:
    """Abre la dirección pública y la cuida: si se cae, abre otra."""

    PLAZO = 25  # segundos que se espera a que un servicio dé la dirección antes de probar el siguiente
    RECUERDO = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".canal_haptico_servicio")

    def __init__(self, puerto):
        self.puerto = puerto
        self.url = None       # la dirección pública de ahora; None mientras no hay
        self.servicio = None  # qué servicio la está dando
        self.fallo = False    # True cuando ningún servicio respondió (se sigue intentando)
        self.avisos = {}      # servicio → qué dijo la última vez que no dio dirección (se enseña en la página)
        self.cambio = False   # True mientras se cambia de servicio porque lo pidieron en la página
        self.turno = 0        # por cuál servicio se empieza: el que se eligió la última vez, si lo hubo
        try:
            with open(self.RECUERDO, encoding="utf-8") as archivo:
                self.turno = [servicio[0] for servicio in TUNELES].index(archivo.read().strip())
        except (OSError, ValueError):
            pass
        self.proceso = None
        self.apagado = threading.Event()
        threading.Thread(target=self._cuidar, daemon=True).start()

    def cambiar(self):
        """Deja el servicio de ahora y abre la dirección con el siguiente (botón «Probar otra dirección»)."""
        if self.url:
            self.turno = (self.turno + 1) % len(TUNELES)
            self.cambio, self.url = True, None
            self.proceso.terminate()

    def _cuidar(self):
        while not self.apagado.is_set():
            inicio = time.monotonic()
            if any(self._abrir(*servicio) for servicio in TUNELES[self.turno:] + TUNELES[:self.turno]):
                if self.cambio:
                    continue  # lo cerraron a propósito, para probar con el siguiente servicio
                if self.apagado.wait(1):  # al apagar el canal el túnel también se cierra: eso no es una caída
                    return
                print("  La dirección pública se cerró. Abro otra: habrá que pasarle el enlace nuevo al teléfono.",
                      flush=True)
                self.apagado.wait(2 if time.monotonic() - inicio > 60 else 30)  # si duró poco, sin prisa
            else:
                if not self.fallo and not self.apagado.is_set():
                    print("  No pude abrir la dirección pública (¿hay internet?). Lo sigo intentando;\n"
                          "  mientras tanto, el teléfono solo puede entrar desde esta misma WiFi.", flush=True)
                self.fallo = True
                self.apagado.wait(30)

    def _abrir(self, servicio, comando, patron, reposo):
        """Abre un túnel y se queda con él hasta que se cierra. Devuelve si llegó a dar una dirección."""
        if self.apagado.is_set() or not shutil.which(comando[0]):
            return False
        try:
            # El SSH_ASKPASS es para que ssh nunca se quede preguntando algo en la Terminal:
            # si un servicio pidiera contraseña, se le contesta sola y en blanco.
            proceso = self.proceso = subprocess.Popen(
                [parte.replace("PUERTO", str(self.puerto)) for parte in comando],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace",
                env=dict(os.environ, SSH_ASKPASS="/usr/bin/true", SSH_ASKPASS_REQUIRE="force"))
        except OSError:
            return False
        vista, funciono, dicho = False, False, ""
        plazo = threading.Timer(self.PLAZO, lambda: vista or proceso.kill())
        plazo.start()
        for linea in proceso.stdout:
            dicho = linea.strip() or dicho
            direccion = re.search(patron, linea)
            if direccion and direccion.group() != self.url:
                vista = True
                if self.apagado.wait(reposo) or proceso.poll() is not None:
                    break  # se apagó el canal, o el túnel se cerró antes de estar listo
                funciono, self.url, self.servicio, self.fallo = True, direccion.group(), servicio, False
                self.avisos.pop(servicio, None)
                self.turno = [nombre for nombre, *_ in TUNELES].index(servicio)  # si se cae, se reabre con este mismo
                if self.cambio:  # lo eligieron con «Probar otra dirección»: la próxima vez se empieza por él
                    self.cambio = False
                    try:
                        with open(self.RECUERDO, "w", encoding="utf-8") as archivo:
                            archivo.write(servicio)
                    except OSError:
                        pass
                print("  Dirección para el teléfono, desde cualquier red:  %s   (vía %s)" % (self.url, servicio),
                      flush=True)
        plazo.cancel()
        proceso.wait()
        self.url = None
        if not funciono and not self.apagado.is_set():
            self.avisos[servicio] = "%s no dio dirección pública%s" % (servicio, ": " + dicho[:160] if dicho else ".")
            if not self.fallo:
                print("  " + self.avisos[servicio], flush=True)
        return funciono

    def cerrar(self):
        self.apagado.set()
        if self.proceso and self.proceso.poll() is None:
            self.proceso.terminate()


# ─────────────── Página del teléfono (la que vibra) ───────────────

PAGINA_TELEFONO = r"""<!doctype html>
<html lang="es">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#1c1220">
<title>Canal háptico</title>
<style>
  :root { --fondo: #1c1220; --texto: #f7eef3; --tenue: #a8939f; --apagado: #46304d; --acento: #ff6f91; }
  * { box-sizing: border-box; }
  body {
    margin: 0; min-height: 100vh; min-height: 100dvh; padding: 24px;
    display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 22px;
    background: var(--fondo); color: var(--texto); text-align: center;
    font: 17px/1.5 system-ui, -apple-system, Roboto, sans-serif;
    -webkit-tap-highlight-color: transparent;
  }
  #circulo {
    width: 190px; height: 190px; border-radius: 50%; border: 3px solid var(--apagado);
    display: grid; place-items: center; font-size: 76px; font-weight: 700;
    transition: transform .08s, background-color .08s, box-shadow .08s;
  }
  #circulo.vibra {
    background: var(--acento); border-color: var(--acento); color: var(--fondo);
    transform: scale(1.07); box-shadow: 0 0 70px rgba(255, 111, 145, .55);
  }
  #puntos { display: flex; gap: 10px; height: 14px; }
  #puntos i { width: 14px; height: 14px; border-radius: 7px; background: var(--apagado); }
  #puntos i.largo { width: 70px; }
  #puntos i.ya { background: var(--acento); }
  p { margin: 0; max-width: 30ch; color: var(--tenue); }
  #pista { font-size: 14px; }
  #activar {
    font: inherit; font-weight: 700; color: var(--fondo); background: var(--acento);
    border: 0; border-radius: 999px; padding: 18px 40px;
  }
  label, summary { color: var(--tenue); font-size: 15px; }
  input { accent-color: var(--acento); width: 18px; height: 18px; vertical-align: -3px; margin: 0 8px 0 0; }
  #tabla {
    margin-top: 10px; display: grid; grid-template-columns: auto auto; gap: 4px 18px;
    text-align: left; font-size: 15px; color: var(--tenue);
  }
  #tabla b { color: var(--texto); }
</style>
</head>
<body>
  <div id="circulo"></div>
  <div id="puntos"></div>
  <p id="estado">Toca el botón para que este teléfono pueda vibrar.</p>
  <button id="activar">Activar</button>
  <p id="pista" hidden>¿No sentiste nada al activar? Quita el modo silencio o «No molestar».</p>
  <label><input type="checkbox" id="verLetras" checked>Mostrar la letra mientras vibra</label>
  <details>
    <summary>Ver el código</summary>
    <div id="tabla"></div>
  </details>
<script>
const $ = id => document.getElementById(id);
const yo = Math.random().toString(36).slice(2, 10);   // identifica a este teléfono ante el servidor
const puedeVibrar = 'vibrate' in navigator;
const cola = [];
let ocupado = false;

const esperar = ms => new Promise(listo => setTimeout(listo, ms));
const decir = texto => { $('estado').textContent = texto; };

// Uno de los servicios que prestan la dirección pública (Pinggy) les pone una página de aviso
// a los navegadores; con esta cabecera no se la pone a las peticiones que hace esta página.
const pedir = (ruta, opciones) => fetch(ruta, { ...opciones, headers: { 'X-Pinggy-No-Screen': '1' } });

// Chrome no deja elegir la fuerza de la vibración. Para que se sienta más suave, cada vibración
// se parte en pulsos muy cortos (vibra unos ms, calla otros) que en total duran lo mismo.
function partir(patron, pulsos) {
  if (!pulsos || !(pulsos[0] > 0 && pulsos[1] > 0)) return patron;   // sin pulsos: la vibración de siempre
  const [vibra, calla] = pulsos;
  const salida = [];
  const poner = (ms, vibrando) => {   // en las posiciones pares va lo que vibra; en las impares, el silencio
    if ((salida.length % 2 === 0) === vibrando) salida.push(ms);
    else if (salida.length) salida[salida.length - 1] += ms;
    else salida.push(0, ms);
  };
  patron.forEach((ms, i) => {
    if (i % 2) return poner(ms, false);
    for (let resto = ms; resto > 0; resto -= vibra + calla) {
      poner(Math.min(vibra, resto), true);
      if (resto > vibra) poner(Math.min(calla, resto - vibra), false);
    }
  });
  return salida;
}

// Chrome acepta como mucho 99 tramos de una vez: un patrón más largo se le da por partes, a su hora.
function vibrar(patron) {
  if (!puedeVibrar || document.hidden || !navigator.vibrate(patron.slice(0, 98))) return false;
  let t = 0;
  for (let i = 98; i < patron.length; i += 98) {
    t += patron.slice(i - 98, i).reduce((a, b) => a + b, 0);
    const parte = patron.slice(i, i + 98);
    setTimeout(() => document.hidden || navigator.vibrate(parte), t);
  }
  return true;
}

// Vibra un paso (una letra, un "sí" o un "no") y lo dibuja al mismo ritmo.
// Devuelve si el teléfono aceptó vibrar: con la página oculta no lo hace.
function tocar(paso, pulsos) {
  $('circulo').textContent = $('verLetras').checked ? paso.etiqueta : '';
  $('puntos').replaceChildren();
  let t = 0;
  paso.patron.forEach((ms, i) => {
    if (i % 2 === 0) {                      // posiciones pares: vibración; impares: silencio
      const punto = document.createElement('i');
      if (ms > 600) punto.className = 'largo';
      $('puntos').append(punto);
      setTimeout(() => { punto.classList.add('ya'); $('circulo').classList.add('vibra'); }, t);
      setTimeout(() => $('circulo').classList.remove('vibra'), t + ms);
    }
    t += ms;
  });
  return vibrar(partir(paso.patron, pulsos));
}

function confirmar(id, vibro) {
  pedir('/api/ack', { method: 'POST', body: JSON.stringify({ id, ok: vibro }) }).catch(() => {});
}

async function reproducir() {
  if (ocupado) return;
  ocupado = true;
  while (cola.length) {
    const mensaje = cola.shift();
    let vibro = true;
    for (const [i, paso] of mensaje.pasos.entries()) {
      vibro = tocar(paso, mensaje.pulsos) && vibro;
      await esperar(paso.patron.reduce((a, b) => a + b));
      if (i === mensaje.pasos.length - 1) confirmar(mensaje.id, vibro);
      await esperar(paso.silencio);
    }
  }
  $('circulo').textContent = '';
  $('puntos').replaceChildren();
  ocupado = false;
}

const aLaVista = () => '&visible=' + (document.hidden ? 0 : 1);

// Le pregunta al servidor, sin parar, si hay mensajes nuevos. Cuando no hay, la respuesta
// tarda unos segundos en llegar: así cada mensaje sale en el instante en que lo mandan.
async function escuchar() {
  let visto = 0;      // número del último mensaje recibido, para no repetir ninguno
  let fallos = 0;
  for (;;) {
    const corte = new AbortController();
    const plazo = setTimeout(() => corte.abort(), 25000);   // 25 s sin respuesta: se cortó la red
    try {
      const r = await pedir('/api/esperar?t=' + yo + aLaVista() + '&visto=' + visto, { signal: corte.signal });
      if (!r.ok) throw new Error('respuesta ' + r.status);
      const { nuevo, mensajes } = await r.json();
      if (nuevo) visto = 0;   // el servidor no me conocía (o lo volvieron a encender): cuenta nueva
      fallos = 0;
      decir('Conectado. Deja esta página abierta y la pantalla encendida.');
      for (const mensaje of mensajes) {
        if (mensaje.id <= visto) continue;                   // ya lo tenía
        visto = mensaje.id;
        if (document.hidden) confirmar(mensaje.id, false);   // oculta no puede vibrar: se descarta
        else { cola.push(mensaje); reproducir(); }
      }
    } catch (error) {
      fallos++;
      decir(fallos < 5 ? 'Sin conexión con la computadora. Reintentando…'
        : 'Sin conexión con la computadora. Si volvieron a encender el canal, hace falta el enlace nuevo.');
      await esperar(Math.min(2000 * fallos, 15000));
    } finally {
      clearTimeout(plazo);
    }
  }
}

function conectar() {
  escuchar();
  // Avisa en el momento si la página deja de estar a la vista (o vuelve), y si se cierra.
  document.addEventListener('visibilitychange', () => pedir('/api/visible?t=' + yo + aLaVista()).catch(() => {}));
  addEventListener('pagehide', () => navigator.sendBeacon('/api/adios?t=' + yo));
}

// Evita que la pantalla se apague sola. El navegador solo lo permite en páginas https:
// con la dirección pública funciona; con la de la WiFi (http) no hace nada.
async function pantallaEncendida() {
  try {
    if (navigator.wakeLock && !document.hidden) await navigator.wakeLock.request('screen');
  } catch (error) {}
}

$('activar').onclick = () => {
  // Vibración de prueba: si se siente, las vibraciones funcionan.
  if (!puedeVibrar || !navigator.vibrate(120)) {
    decir('Este navegador no puede vibrar. Abre esta página con Chrome en un teléfono Android.');
    return;
  }
  $('activar').hidden = true;
  $('pista').hidden = false;
  decir('Conectando…');
  conectar();
  pantallaEncendida();
  document.addEventListener('visibilitychange', pantallaEncendida);
};

pedir('/api/codigo').then(r => r.json()).then(codigo => {
  const filas = [['Sí', '1 vibración rápida'], ['No', '1 vibración larga']]
    .concat(codigo.letras.map(l => [l.letra, l.veces + ' vibraciones']));
  for (const [nombre, valor] of filas) {
    const b = document.createElement('b');
    const s = document.createElement('span');
    b.textContent = nombre;
    s.textContent = valor;
    $('tabla').append(b, s);
  }
});
</script>
</body>
</html>
"""


# ─────────────── Página para enviar (la de la computadora) ───────────────

PAGINA_ENVIAR = r"""<!doctype html>
<html lang="es">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Canal háptico · enviar</title>
<style>
  :root {
    --fondo: #fbf4f2; --tarjeta: #ffffff; --texto: #2a1a2e; --tenue: #7b6875; --linea: #eaddda;
    --acento: #d93f69; --bien: #1f8a5b; --mal: #b3261e; --espera: #d9a441;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0; padding: 32px 16px 64px; background: var(--fondo); color: var(--texto);
    font: 16px/1.5 system-ui, -apple-system, "Segoe UI", Roboto, sans-serif;
  }
  main { max-width: 560px; margin: 0 auto; display: grid; gap: 18px; }
  h1 { margin: 0; font-size: 28px; letter-spacing: -.01em; }
  h2 {
    margin: 0 0 12px; font-size: 13px; font-weight: 600; letter-spacing: .08em;
    text-transform: uppercase; color: var(--tenue);
  }
  p { margin: 0; }
  section { background: var(--tarjeta); border: 1px solid var(--linea); border-radius: 16px; padding: 18px; }
  #estado { display: flex; align-items: center; gap: 10px; font-weight: 600; }
  #estado i { flex: none; width: 12px; height: 12px; border-radius: 50%; background: var(--espera); }
  #estado.listo i { background: var(--bien); }
  #estado.caido i { background: var(--mal); }
  .ayuda { margin-top: 6px; color: var(--tenue); font-size: 15px; }
  #entrada { display: flex; align-items: center; gap: 16px; margin-top: 12px; }
  #qr { flex: none; width: 128px; height: 128px; border: 1px solid var(--linea); border-radius: 10px; }
  #enlace { margin-top: 8px; overflow-wrap: anywhere; }
  #copiar, #cambiar { margin-left: 4px; padding: 1px 12px; border-radius: 999px; font-size: 14px; }
  #aviso { margin-top: 6px; font-size: 14px; color: var(--mal); overflow-wrap: anywhere; }
  button {
    font: inherit; cursor: pointer; color: var(--texto); background: var(--tarjeta);
    border: 1px solid var(--linea); border-radius: 12px;
  }
  button:hover { border-color: var(--acento); }
  button:active { transform: scale(.97); }
  small { display: block; font-size: 13px; font-weight: 400; color: var(--tenue); }
  .dos { display: grid; grid-template-columns: 1fr 1fr; gap: 12px; }
  .dos button { padding: 14px; font-size: 22px; font-weight: 700; }
  #si { background: var(--acento); border-color: var(--acento); color: #fff; }
  #si small { color: #ffe3ea; }
  #letras { display: grid; grid-template-columns: repeat(6, 1fr); gap: 10px; }
  #letras button { padding: 10px 0; font-size: 24px; font-weight: 700; }
  @media (max-width: 480px) {
    #letras { grid-template-columns: repeat(3, 1fr); }
    #entrada { flex-direction: column; align-items: flex-start; }
  }
  form { display: flex; gap: 10px; }
  input {
    flex: 1; min-width: 0; font: inherit; padding: 12px 14px; color: var(--texto);
    background: var(--fondo); border: 1px solid var(--linea); border-radius: 12px;
  }
  input:focus { outline: 2px solid var(--acento); outline-offset: 1px; }
  form button { padding: 0 20px; font-weight: 600; background: var(--texto); border-color: var(--texto); color: #fff; }
  .pista { margin-top: 10px; font-size: 14px; color: var(--tenue); }
  .pista button { padding: 1px 12px; border-radius: 999px; }
  #error { margin-top: 10px; font-size: 14px; color: var(--mal); }
  ol { list-style: none; margin: 0; padding: 0; display: grid; gap: 8px; }
  ol:empty::after { content: "Aquí aparece lo que vayas mandando."; font-size: 14px; color: var(--tenue); }
  li { display: flex; gap: 12px; align-items: baseline; }
  li b { flex: none; letter-spacing: .06em; }
  .nota { font-size: 14px; color: var(--tenue); }
  .nota.bien { color: var(--bien); }
  .nota.mal { color: var(--mal); }
  #fuerza { display: flex; align-items: center; gap: 14px; }
  #fuerza input { flex: 1; width: 0; padding: 0; border: 0; background: none; accent-color: var(--acento); }
  #fuerza input:focus { outline: none; }
  #fuerza input:focus-visible { outline: 2px solid var(--acento); outline-offset: 4px; }
  #nivelNombre { min-width: 6em; }
  #probar { padding: 6px 16px; border-radius: 999px; font-size: 14px; }
  li .etiqueta {
    flex: none; font-size: 13px; color: var(--tenue);
    border: 1px solid var(--linea); border-radius: 999px; padding: 0 8px;
  }
</style>
</head>
<body>
<main>
  <header>
    <h1>Canal háptico</h1>
  </header>

  <section>
    <p id="estado"><i></i><span>Buscando el teléfono…</span></p>
    <div id="entrada">
      <img id="qr" alt="Código QR con el enlace para el teléfono" hidden>
      <div>
        <p class="ayuda">En el Android, apunta la cámara al código o abre este enlace en Chrome, y toca «Activar».</p>
        <p id="enlace"><b id="url">…</b> <button type="button" id="copiar" hidden>Copiar</button></p>
        <p class="ayuda" id="alcance"></p>
        <p class="ayuda" id="otra" hidden>¿El teléfono dice que no puede acceder al sitio? Hay redes que bloquean
          algunas direcciones. <button type="button" id="cambiar">Probar otra dirección</button></p>
        <p id="aviso" hidden></p>
      </div>
    </div>
  </section>

  <section>
    <h2>Fuerza</h2>
    <div id="fuerza">
      <input type="range" id="nivel" min="1" max="5" value="3" aria-label="Fuerza de la vibración">
      <b id="nivelNombre"></b>
      <button type="button" id="probar">Probar</button>
    </div>
    <p class="ayuda">Todo lo que mandes vibra con esta fuerza. Como Chrome no deja cambiarla directamente,
      el teléfono la baja vibrando a pulsos muy rápidos, y cada teléfono lo siente distinto: con «Probar»
      ves cómo queda en el tuyo.</p>
  </section>

  <section>
    <h2>Responder</h2>
    <div class="dos">
      <button id="si" data-tipo="si">Sí<small>1 vibración rápida</small></button>
      <button data-tipo="no">No<small>1 vibración larga</small></button>
    </div>
  </section>

  <section>
    <h2>Letras</h2>
    <div id="letras"></div>
  </section>

  <section>
    <h2>Palabra</h2>
    <form id="formulario">
      <input id="texto" autocomplete="off" maxlength="60" placeholder="Escribe una palabra">
      <button>Enviar</button>
    </form>
    <p id="error" hidden></p>
    <p class="pista">Letras que ya tienen vibración: <span id="disponibles">…</span>.
      Prueba con <button type="button" id="ejemplo">bebé</button></p>
  </section>

  <section>
    <h2>Enviado</h2>
    <ol id="registro"></ol>
  </section>
</main>
<script>
const $ = id => document.getElementById(id);
const pendientes = new Map();     // id del mensaje → { nota, limite, esperado }

function estado(clase, texto) {
  $('estado').className = clase;
  $('estado').lastChild.textContent = texto;
}

function anotar(nota, texto, clase) {
  nota.textContent = texto;
  nota.className = 'nota ' + (clase || '');
}

async function enviar(pedido) {
  $('error').hidden = true;
  let r;
  try {
    const cuerpo = JSON.stringify({ ...pedido, fuerza: Number($('nivel').value) });
    r = await (await fetch('/api/enviar', { method: 'POST', body: cuerpo })).json();
  } catch (error) {
    r = { ok: false, error: 'El servidor no responde. ¿Sigue abierto en la Terminal?' };
  }
  if (!r.ok) {
    $('error').textContent = r.error;
    $('error').hidden = false;
    return false;
  }
  const fila = document.createElement('li');
  const texto = document.createElement('b');
  const fuerza = document.createElement('span');
  const nota = document.createElement('span');
  texto.textContent = r.texto;
  fuerza.className = 'etiqueta';
  fuerza.textContent = r.fuerza;
  fila.append(texto, fuerza, nota);
  $('registro').prepend(fila);
  while ($('registro').children.length > 30) $('registro').lastChild.remove();
  if (r.listos) anotar(nota, 'vibrando…');
  else anotar(nota, 'no había ningún teléfono listo', 'mal');
  pendientes.set(r.id, { nota, limite: Date.now() + r.duracion + 8000, esperado: r.listos > 0 });
  return true;
}

let enPantalla;                   // el enlace para el teléfono que se está mostrando

// Enseña por dónde entra el teléfono: la dirección pública si la hay; si no, la de la WiFi.
function direccion(e) {
  const abriendo = e.tunel === 'abriendo';
  const enlace = abriendo ? '' : e.publica || e.wifi || '';
  $('alcance').textContent =
    abriendo ? 'Abriendo la dirección pública: tarda unos segundos…'
    : e.fija && e.publica ? 'Dirección fija: sirve desde cualquier red (otra WiFi o datos móviles) y no cambia.'
    : e.fija ? 'Abre en el teléfono la misma dirección de esta página, pero sin /enviar.'
    : e.publica ? 'Sirve desde cualquier red: otra WiFi o datos móviles. Cambia cada vez que enciendes el canal. Ahora la da '
      + e.servicio + '.'
    : !e.wifi ? 'No encontré la dirección de esta computadora. ¿Está conectada a la WiFi?'
    : e.tunel === 'sin' ? 'No se pudo abrir la dirección pública (¿hay internet?). Por ahora el teléfono tiene que estar en esta misma WiFi.'
    : 'Solo para teléfonos que estén en esta misma WiFi.';
  $('otra').hidden = !e.publica || e.fija;
  $('aviso').textContent = e.aviso || '';   // lo que dijo un servicio que no pudo dar dirección
  $('aviso').hidden = !e.aviso;
  if (enlace === enPantalla) return;
  enPantalla = enlace;
  $('url').textContent = enlace || '…';
  $('copiar').hidden = $('qr').hidden = !enlace;
  if (enlace) $('qr').src = '/qr.svg?t=' + encodeURIComponent(enlace);
}

// Cada segundo: ¿hay teléfono listo? ¿ya vibró lo que mandé? ¿por dónde entra el teléfono?
async function revisar() {
  let e;
  try {
    e = await (await fetch('/api/estado')).json();
  } catch (error) {
    estado('caido', 'El servidor está apagado. Vuelve a abrirlo en la Terminal.');
    return;
  }
  if (e.listos) estado('listo', 'Teléfono listo');
  else if (e.ocultos) estado('', 'El teléfono está conectado, pero con la página oculta o la pantalla apagada');
  else estado('', 'Esperando al teléfono…');
  direccion(e);

  for (const [id, p] of pendientes) {
    const vibro = e.resultados[id];
    const vencido = Date.now() > p.limite;
    if (vibro) anotar(p.nota, '✓ vibró', 'bien');
    else if (vibro === false) anotar(p.nota, 'llegó, pero no vibró: la página estaba oculta o la pantalla apagada', 'mal');
    else if (vencido && p.esperado) anotar(p.nota, 'sin respuesta del teléfono', 'mal');
    if (vibro || vencido) pendientes.delete(id);
  }
}

document.querySelectorAll('[data-tipo]').forEach(boton => {
  boton.onclick = () => enviar({ tipo: boton.dataset.tipo });
});
$('ejemplo').onclick = () => enviar({ texto: 'bebé' });
$('cambiar').onclick = () => {
  fetch('/api/otra', { method: 'POST' }).catch(() => {});   // pide la dirección a otro servicio
  direccion({ tunel: 'abriendo' });                         // y se nota al momento que está cambiando
};
$('copiar').onclick = async () => {
  try {
    await navigator.clipboard.writeText(enPantalla);
    $('copiar').textContent = 'Copiado ✓';
    setTimeout(() => { $('copiar').textContent = 'Copiar'; }, 2000);
  } catch (error) {
    getSelection().selectAllChildren($('url'));   // sin permiso para copiar: queda seleccionado para Cmd + C
  }
};
$('formulario').onsubmit = async evento => {
  evento.preventDefault();
  if (await enviar({ texto: $('texto').value })) $('texto').value = '';
};

// La fuerza elegida se recuerda en esta computadora y va con todo lo que se manda.
let niveles = [];                 // sus nombres, de la más suave a la más fuerte
const recordado = (() => {
  try { return Number(localStorage.getItem('fuerza')) || 0; } catch (error) { return 0; }
})();
if (recordado) $('nivel').value = recordado;

function nombrarNivel() {
  const nombre = niveles[$('nivel').value - 1] || '';
  $('nivelNombre').textContent = nombre;
  $('nivel').setAttribute('aria-valuetext', nombre);
}
$('nivel').oninput = () => {
  nombrarNivel();
  try { localStorage.setItem('fuerza', $('nivel').value); } catch (error) {}
};
$('probar').onclick = () => enviar({ tipo: 'prueba' });

fetch('/api/codigo').then(r => r.json()).then(codigo => {
  niveles = codigo.fuerzas;
  $('nivel').max = niveles.length;
  if (!recordado) $('nivel').value = codigo.fuerza;
  nombrarNivel();
  $('disponibles').textContent = codigo.letras.map(l => l.letra).join(' ');
  for (const l of codigo.letras) {
    const tecla = document.createElement('button');
    const cuenta = document.createElement('small');
    cuenta.textContent = l.veces + ' veces';
    tecla.append(l.letra, cuenta);
    tecla.onclick = () => enviar({ texto: l.letra });
    $('letras').append(tecla);
  }
});

revisar();
setInterval(revisar, 1000);
</script>
</body>
</html>
"""


# ─────────────── Servidor ───────────────

SOLO_AQUI = "Solo se puede enviar desde la computadora que tiene encendido el canal."

# ─── Modo nube (Render u otro hosting): dirección fija y envío protegido con una clave ───
# Se activa solo cuando el hosting define la variable PORT. La clave se pone en la variable CLAVE
# y la página de enviar se abre una vez como  https://tu-direccion/enviar?clave=TU_CLAVE
NUBE = bool(os.environ.get("PORT"))
CLAVE = os.environ.get("CLAVE", "")
URL_NUBE = os.environ.get("RENDER_EXTERNAL_URL", "").rstrip("/")
SIN_CLAVE = ("Para enviar, abre esta página como /enviar?clave=TU_CLAVE (la que pusiste en la variable CLAVE)."
             if CLAVE else "Falta la variable CLAVE en el hosting: sin ella nadie puede enviar.")


class Manejador(BaseHTTPRequestHandler):
    timeout = 30  # una conexión que se queda muda se cierra sola

    def log_message(self, formato, *args):
        pass  # sin una línea en la Terminal por cada petición

    def _responder(self, cuerpo, tipo="application/json", codigo=200):
        if not isinstance(cuerpo, str):
            cuerpo = json.dumps(cuerpo)
        datos = cuerpo.encode("utf-8")
        self.send_response(codigo)
        self.send_header("Content-Type", tipo + "; charset=utf-8")
        self.send_header("Content-Length", str(len(datos)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(datos)

    def _pedido(self):
        largo = min(int(self.headers.get("Content-Length") or 0), 10000)
        try:
            pedido = json.loads(self.rfile.read(largo) or b"{}")
        except ValueError:
            pedido = None
        return pedido if isinstance(pedido, dict) else {}

    def _ruta(self):
        ruta, _, consulta = self.path.partition("?")
        return ruta, {clave: valores[0] for clave, valores in parse_qs(consulta).items()}

    def _de_fuera(self):
        """¿La petición entró por la dirección pública? Por ahí solo se llega a la página del teléfono:
        enviar se puede únicamente desde esta computadora (o desde su misma WiFi, como siempre)."""
        if self.client_address[0] != "127.0.0.1":
            return False  # llegó directo por la red local, sin pasar por el túnel
        anfitrion = (self.headers.get("Host") or "").lower().rsplit(":", 1)[0]
        return anfitrion not in ("localhost", "127.0.0.1") or any(
            cabecera.lower().startswith(("x-forwarded", "forwarded", "cf-")) for cabecera in self.headers)

    def _cookie_clave(self):
        for parte in (self.headers.get("Cookie") or "").split(";"):
            nombre, _, valor = parte.strip().partition("=")
            if nombre == "clave":
                return valor
        return ""

    def _puede_enviar(self):
        if NUBE:
            return bool(CLAVE) and hmac.compare_digest(self._cookie_clave().encode(), CLAVE.encode())
        return not self._de_fuera()

    def do_GET(self):
        ruta, q = self._ruta()
        if NUBE and ruta == "/enviar" and "clave" in q:
            # guarda la clave en una cookie y quita la clave de la barra de direcciones
            valor = q["clave"] if CLAVE and hmac.compare_digest(q["clave"].encode(), CLAVE.encode()) else ""
            self.send_response(303)
            self.send_header("Location", "/enviar")
            self.send_header("Set-Cookie", "clave=%s; Path=/; Max-Age=31536000; HttpOnly; Secure; SameSite=Strict"
                             % re.sub(r"[^A-Za-z0-9_.~-]", "", valor))
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if ruta == "/":
            self._responder(PAGINA_TELEFONO, "text/html")
        elif ruta == "/api/esperar":
            visto = q.get("visto", "")
            mensajes = CANAL.recoger(q.get("t", "?"), q.get("visible") == "1",
                                     int(visto) if visto.isdecimal() and len(visto) < 15 else 0)
            self._responder({"nuevo": mensajes is None, "mensajes": mensajes or []})
        elif ruta == "/api/visible":
            CANAL.visible(q.get("t", "?"), q.get("visible") == "1")
            self._responder({"ok": True})
        elif ruta == "/api/codigo":
            self._responder({"letras": [{"letra": letra.upper(), "veces": veces(letra)} for letra in LETRAS],
                             "fuerzas": [nombre for nombre, _, _ in FUERZAS], "fuerza": FUERZA})
        elif ruta in ("/enviar", "/api/estado", "/qr.svg") and not self._puede_enviar():
            self._responder(SIN_CLAVE if NUBE else SOLO_AQUI, "text/plain", 403)
        elif ruta == "/enviar":
            self._responder(PAGINA_ENVIAR, "text/html")
        elif ruta == "/api/estado":
            self._responder(dict(CANAL.estado(), **self.server.entradas()))
        elif ruta == "/qr.svg":
            try:
                self._responder(qr_svg(q.get("t", "")), "image/svg+xml")
            except ValueError as error:
                self._responder(str(error), "text/plain", 400)
        else:
            self._responder("No existe esa página.", "text/plain", 404)

    def do_POST(self):
        ruta, q = self._ruta()
        pedido = self._pedido()
        if ruta in ("/api/enviar", "/api/otra") and not self._puede_enviar():
            self._responder({"ok": False, "error": SIN_CLAVE if NUBE else SOLO_AQUI}, codigo=403)
        elif ruta == "/api/otra":  # botón «Probar otra dirección»
            if self.server.tunel:
                self.server.tunel.cambiar()
            self._responder({"ok": True})
        elif ruta == "/api/enviar":
            try:
                texto, pasos = armar(pedido)
            except ValueError as error:
                self._responder({"ok": False, "error": str(error)}, codigo=400)
                return
            fuerza, pulsos = fuerza_de(pedido)
            mensaje, listos = CANAL.enviar(pasos, pulsos)
            print("  Enviado: %s · fuerza %s%s" % (texto, fuerza.lower(), "" if listos else "   (no había teléfono listo)"),
                  flush=True)
            self._responder({
                "ok": True, "id": mensaje, "texto": texto, "fuerza": fuerza, "listos": listos,
                "duracion": sum(sum(p["patron"]) + p["silencio"] for p in pasos),
            })
        elif ruta == "/api/ack":
            if isinstance(pedido.get("id"), int):
                CANAL.confirmar(pedido["id"], bool(pedido.get("ok")))
            self._responder({"ok": True})
        elif ruta == "/api/adios":
            CANAL.despedir(q.get("t", "?"))
            self._responder({"ok": True})
        else:
            self._responder("No existe esa página.", "text/plain", 404)


class Servidor(ThreadingHTTPServer):
    url_wifi = None  # por dónde entra un teléfono que está en esta misma WiFi
    tunel = None     # el que abre la dirección pública (None con --solo-wifi)

    def entradas(self):
        """Por dónde puede entrar el teléfono: es lo que enseña la página de enviar."""
        if NUBE:
            return {"wifi": None, "publica": URL_NUBE or None, "servicio": "Render", "aviso": "",
                    "tunel": "listo", "fija": True}
        publica = self.tunel.url if self.tunel else None
        return {"wifi": self.url_wifi, "publica": publica, "servicio": self.tunel.servicio if publica else None,
                "aviso": " ".join(list(self.tunel.avisos.values())) if self.tunel else "",
                "tunel": "apagado" if not self.tunel else "listo" if publica
                         else "sin" if self.tunel.fallo else "abriendo"}

    def handle_error(self, request, client_address):
        # Un teléfono que corta la conexión a medias es normal; lo demás sí se muestra.
        if not isinstance(sys.exc_info()[1], OSError):
            super().handle_error(request, client_address)


def ip_wifi():
    """La dirección de esta computadora en la red local: la que se abre desde el teléfono."""
    if sys.platform == "darwin":  # en una Mac la WiFi suele ser en0 (o en1)
        for interfaz in ("en0", "en1"):
            try:
                salida = subprocess.run(["ipconfig", "getifaddr", interfaz],
                                        capture_output=True, text=True, timeout=3).stdout.strip()
            except (OSError, subprocess.SubprocessError):
                salida = ""
            if salida:
                return salida
    sonda = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sonda.connect(("192.0.2.1", 9))  # no manda nada: solo pregunta por dónde saldría
        return sonda.getsockname()[0]
    except OSError:
        return None
    finally:
        sonda.close()


def main():
    opciones = argparse.ArgumentParser(description="Canal háptico: vibraciones a un teléfono, esté en la red que esté.")
    opciones.add_argument("--puerto", type=int, default=8080, help="puerto del servidor (8080 si no se indica)")
    opciones.add_argument("--solo-wifi", action="store_true",
                          help="no abrir la dirección pública: el teléfono tendrá que estar en esta misma WiFi")
    opciones.add_argument("--no-abrir", action="store_true", help="no abrir la página de enviar al arrancar")
    args = opciones.parse_args()
    if NUBE:  # en el hosting: su puerto, sin túnel y sin abrir navegador
        args.puerto, args.solo_wifi, args.no_abrir = int(os.environ["PORT"]), True, True

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")  # que un acento nunca tumbe el servidor

    servidor = None
    for puerto in range(args.puerto, args.puerto + (1 if NUBE else 10)):  # si el puerto está ocupado, prueba los siguientes
        try:
            servidor = Servidor(("0.0.0.0", puerto), Manejador)
            break
        except OSError:
            pass
    if servidor is None:
        sys.exit("No encontré un puerto libre. Prueba con otro: python3 canal_haptico.py --puerto 9000")

    ip = None if NUBE else ip_wifi()
    servidor.url_wifi = "http://%s:%d" % (ip, puerto) if ip else None
    aqui = "http://localhost:%d/enviar" % puerto

    print()
    print("  Canal háptico encendido")
    print()
    print("  Para ENVIAR, en esta computadora:   " + aqui)
    print("  Teléfono en esta misma WiFi:        "
          + (servidor.url_wifi or "no encontré la dirección WiFi de esta computadora"))
    if not args.solo_wifi:
        print("  Teléfono en cualquier otra red:     su dirección sale aquí abajo en unos segundos")
    print()
    print("  El enlace y el código QR para el teléfono están en la página de enviar.  Para apagarlo: Ctrl + C")
    print(flush=True)

    if not args.solo_wifi:
        servidor.tunel = Tunel(puerto)
    if not args.no_abrir:
        threading.Timer(0.5, webbrowser.open, [aqui]).start()
    try:
        servidor.serve_forever()
    except KeyboardInterrupt:
        print("\n  Canal apagado.")
    finally:
        if servidor.tunel:
            servidor.tunel.cerrar()
        servidor.server_close()


if __name__ == "__main__":
    main()
