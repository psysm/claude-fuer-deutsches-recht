#!/usr/bin/env python3
"""Prüft, ob verlinkte Entscheidungen und Normen dort stehen, wo der Text sie verortet.

Für jeden Link in den Markdown-Dateien eines Ordners wird die Fundstelle bestimmt,
die der Text unmittelbar davor nennt:

- ein Aktenzeichen (zum Beispiel ``XII ZB 636/17``, ``1 BvR 2540/12``, ``B 8 SO 13/22 R``),
- bei gesetze-im-internet.de die Vorschrift aus der Adresse (``/zpo/__851c.html`` = § 851c).

Die verlinkte Seite oder PDF-Datei wird geladen und nach dieser Fundstelle durchsucht.

Ergebnis je Link:

- ``OK``            Fundstelle auf der Seite gefunden.
- ``FALSCH``        Seite geladen und lesbar, Fundstelle fehlt (der Link führt vermutlich woandershin).
- ``TOT``           Seite antwortet mit 404 oder 410.
- ``UNPRÜFBAR``     Seite nicht erreichbar, zu wenig Text (Skript-Seite, Captcha) oder bekannt nicht abrufbar.
- ``UMGELEITET``    Der Server leitet auf eine Such- oder Startseite um; die Entscheidung ist dort nicht mehr.
- ``UNSPEZIFISCH``  Der Link zeigt nur auf eine Start- oder Suchseite, nicht auf die Entscheidung.
- ``MEDIENDATEI``   Der Link führt auf eine Audio-, Video- oder Bilddatei statt auf den Entscheidungstext.

Für Aktenzeichen in den Gruppen außer OK sucht der Prüfer einen Ersatzlink (Spalte "Vorschlag"):
Bundesgerichte über rechtsprechung-im-internet.de, übrige Gerichte über Open Legal Data; das Datum
aus dem Zitat grenzt gleichlautende Aktenzeichen ab, und der Vorschlag erscheint nur, wenn das
Aktenzeichen auf der Zielseite steht. Alle Befunde stehen zusätzlich in linkpruefung-ergebnis.json.
- ``OHNE ANGABE``   Vor dem Link steht keine prüfbare Fundstelle; nur die Erreichbarkeit wird geprüft.
- ``ÜBERSPRUNGEN``  Seite ist ohne Browser grundsätzlich nicht lesbar (openJur, Download-Seiten); Sichtprüfung nötig.

Der Lauf schlägt bei ``FALSCH``, ``TOT`` und ``UMGELEITET`` fehl.

Aufruf: python3 linkpruefung.py [ORDNER ...]   (Standard: beratungshilfe-prozesskostenhilfe)
         python3 linkpruefung.py --nur-fundstellen .   (ganzes Repository, nur Links mit Fundstelle)
         python3 linkpruefung.py --selbsttest
"""

from __future__ import annotations

import concurrent.futures
import html
import io
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path

STANDARD = ["beratungshilfe-prozesskostenhilfe"]
AUSGENOMMEN_DATEIEN = re.compile(r"(-referenzen\.md$|/testakten/megaprompts/|/node_modules/|/CHANGELOG\.md$|^/linkpruefung/)")
# Seiten, die ohne Browser nicht lesbar sind oder nur auf andere Dateien verweisen.
NICHT_ABRUFBAR = ("openjur.de", "klotzkette.github.io", "github.com", "gesetze.berlin.de", "web.archive.org")

SPEICHERFORMAT = re.compile(r"\.(docx?|xlsx?|pptx?|zip|odt)$", re.IGNORECASE)
ALLGEMEINE_SEITE = re.compile(r"(/[a-z]+_node\.html$|SiteGlobals/Forms/Suche|/suche(?:\.html)?$|entscheidungen\.html$|"
                              r"entscheidungen-online/?$|/rechtsprechung/?$)", re.IGNORECASE)
MONATE = {m: i for i, m in enumerate(("januar", "februar", "märz", "april", "mai", "juni", "juli", "august",
                                      "september", "oktober", "november", "dezember"), 1)}
DATUM = re.compile(r"(?:vom|v\.)\s*(\d{1,2})\.\s?(\d{1,2}\.|" + "|".join(MONATE) + r")\s?(\d{4})", re.IGNORECASE)
EIGENE_DATEIEN = ("raw.githubusercontent.com", "github.com", "klotzkette.github.io")
BLOSSES_DATUM = re.compile(r"(?<![\d.])(\d{1,2})\.(\d{1,2}\.)(\d{4})(?!\d)")
GERICHTSARTEN = {  # Abkürzung oder Wort -> Gerichtsart; längere Wörter zuerst prüfen
    "bverfg": "bundesverfassungsgericht", "bgh": "bundesgerichtshof", "bag": "bundesarbeitsgericht",
    "bsg": "bundessozialgericht", "bfh": "bundesfinanzhof", "bverwg": "bundesverwaltungsgericht",
    "eugh": "gerichtshof der europäischen union", "olg": "oberlandesgericht", "lg": "landgericht",
    "ag": "amtsgericht", "lag": "landesarbeitsgericht", "lsg": "landessozialgericht",
    "ovg": "oberverwaltungsgericht", "vgh": "verwaltungsgerichtshof", "vg": "verwaltungsgericht",
    "kg": "kammergericht", "sg": "sozialgericht", "fg": "finanzgericht", "arbg": "arbeitsgericht",
    "verfgh": "verfassungsgerichtshof", "lfg": "landesfinanzgericht", "bpatg": "bundespatentgericht",
}
ARTWOERTER = sorted(set(GERICHTSARTEN.values()) | {"europäischer gerichtshof"}, key=len, reverse=True)
ABKUERZUNGEN = ("BVerfG", "BGH", "BAG", "BSG", "BFH", "BVerwG", "EuGH", "OLG", "LG", "AG", "LAG", "LSG", "OVG",
                "VGH", "VG", "KG", "SG", "FG", "ArbG", "VerfGH", "LFG", "BPatG")
GERICHT = re.compile(r"\b(" + "|".join(sorted(ABKUERZUNGEN, key=len, reverse=True)) + "|"
                     + "|".join(w.capitalize() for w in ARTWOERTER if " " not in w)
                     + r")\b(?:\s+([A-ZÄÖÜ][a-zäöüß]{2,}))?")
KEIN_ORT = {"urteil", "beschluss", "hinweisbeschluss", "vorlagebeschluss", "entscheidung", "teilurteil",
            "endurteil", "versäumnisurteil", "gerichtsbescheid", "zwischenurteil", "kammerbeschluss",
            "großer", "senat", "vom", "und", "oder", "zur", "zum", "mit", "nach"}
LINK = re.compile(r"\[[^\]]*\]\((https?://[^)\s]+)\)")
# Aktenzeichen: Spruchkörper, Registerzeichen, laufende Nummer/Jahr, ggf. Zusatz (R, B, B PKH).
AZ = re.compile(
    r"(?<![\w/])"
    r"(?:"
    r"(?:[IVX]{1,5}[a-z]?|\d{1,3}[a-z]?|[A-Z]\s\d{1,2}(?:/\d{1,2}[a-z]?)?)"   # Senat/Kammer, BSG/LSG: "B 8", "L 1"
    r"\s(?:[A-Z][A-Za-z]{0,5})(?:\s[A-Z][A-Za-z]{0,4})?"                     # Registerzeichen, z. B. ZB, BvR, SO, KR, AZB
    r"\s\d{1,5}/\d{2}"
    r"(?:\s(?:R|B(?:\sPKH)?|PKH))?"
    r"|VerfGH\s\d{1,4}/\d{2}|VGH\s[A-Z]\s\d{1,4}/\d{2}"
    r"|(?:LwZB|LwZR|RiZ\(R\)|AnwZ(?:\s?\(Brfg\))?|NotZ(?:\s?\(Brfg\))?|EnVR|KVR|KZR)\s\d{1,4}/\d{2}"
    r")(?![\w/])"
)
NORM_URL = re.compile(r"gesetze-im-internet\.de/([^/]+)/__([0-9]+[a-z]?)\.html")
ART_URL = re.compile(r"gesetze-im-internet\.de/([^/]+)/art_([0-9]+[a-z]?)\.html")
LEERZEICHEN = re.compile(r"[\s    ]+")
MINDESTTEXT = 400
KOPF = {"User-Agent": "Mozilla/5.0 (linkpruefung; GitHub Actions; psysm/claude-fuer-deutsches-recht)"}


@dataclass
class Fundstelle:
    url: str
    erwartet: str | None
    art: str  # "Aktenzeichen", "Vorschrift" oder "-"
    orte: list[str] = field(default_factory=list)
    datum: str | None = None  # Entscheidungsdatum aus dem Zitat, JJJJ-MM-TT
    gericht: tuple | None = None  # (Gerichtsart, Ortsanfang) aus dem Zitat
    vorschlag: str = ""
    quelle: str = ""  # Gericht und Datum des Treffers oder Grund, warum keiner übernommen wurde


def kompakt(text: str) -> str:
    return LEERZEICHEN.sub("", text).lower().replace("‑", "-").replace("–", "-")


def erwartung(segment: str, url: str, davor: str = "") -> tuple[str | None, str]:
    norm = NORM_URL.search(url)
    if norm:
        return f"§ {norm.group(2)}", "Vorschrift"
    artikel = ART_URL.search(url)
    if artikel:
        return f"Art {artikel.group(2)}", "Vorschrift"
    # Ein Aktenzeichen im Linktext selbst ("[BGH, XII ZB 338/24](…)") geht vor.
    im_link = AZ.findall(segment.rsplit("[", 1)[-1]) if "[" in segment else []
    if im_link:
        return LEERZEICHEN.sub(" ", im_link[-1]).strip(), "Aktenzeichen"
    # Sonst der Text zwischen vorigem Link und diesem, dann der Satzanfang davor.
    for bereich in (segment, davor):
        # Zitierform "Gericht, Beschluss vom … – Az." hat Vorrang vor später nur erwähnten Aktenzeichen.
        haupt = list(re.finditer(r"[–-]\s(" + AZ.pattern + r")", bereich))
        if haupt:
            return LEERZEICHEN.sub(" ", haupt[-1].group(1)).strip(), "Aktenzeichen"
        treffer = AZ.findall(bereich)
        if treffer:
            return LEERZEICHEN.sub(" ", treffer[-1]).strip(), "Aktenzeichen"
    return None, "-"


def zitatdatum(*bereiche: str) -> str | None:
    """Letztes Entscheidungsdatum ("vom 20.06.2018", "vom 20. Juni 2018") im Zitat; im eigenen
    Zitatabschnitt (erster Bereich) zählt auch ein bloßes Datum ("BGH, 11.11.2022, V ZR 213/21")."""
    for nummer, bereich in enumerate(bereiche):
        treffer = DATUM.findall(bereich) or (BLOSSES_DATUM.findall(bereich) if nummer == 0 else [])
        if treffer:
            tag, monat, jahr = treffer[-1]
            monat = monat.rstrip(".")
            monat = MONATE.get(monat.lower(), monat)
            try:
                return f"{int(jahr):04d}-{int(monat):02d}-{int(tag):02d}"
            except ValueError:
                return None
    return None


def gerichtsart(name: str) -> str | None:
    """Gerichtsart aus einer Gerichtsbezeichnung (Abkürzung oder ausgeschrieben)."""
    klein = name.lower()
    for wort in re.findall(r"[a-zäöüß]+", klein):
        if wort in GERICHTSARTEN and wort != "ag" or wort == "ag" and klein.strip() == "ag":
            return GERICHTSARTEN[wort]
    for art in ARTWOERTER:
        if art in klein:
            return "gerichtshof der europäischen union" if art == "europäischer gerichtshof" else art
    return None


def zitatgericht(*bereiche: str) -> tuple | None:
    """Letztes Gericht im Zitat als (Gerichtsart, Ortsanfang oder None)."""
    for bereich in bereiche:
        treffer = [t for t in GERICHT.finditer(bereich)
                   if not (t.group(1) == "AG" and not t.group(2))]  # "AG" ohne Ort ist meist eine Gesellschaft
        if treffer:
            t = treffer[-1]
            art = GERICHTSARTEN.get(t.group(1).lower()) or gerichtsart(t.group(1))
            ort = t.group(2)
            ort = ort.lower()[:4] if ort and ort.lower() not in KEIN_ORT else None
            if art:
                return art, ort
    return None


def gericht_passt(zitat: tuple | None, treffer: str) -> bool:
    if not zitat:
        return True
    art, ort = zitat
    if gerichtsart(treffer) != art:
        return False
    return not ort or ort in treffer.lower()


def sammeln(ordner: list[str]) -> dict[str, Fundstelle]:
    links: dict[tuple[str, str | None], Fundstelle] = {}
    for wurzel in ordner:
        for datei in sorted(Path(wurzel).rglob("*.md")):
            pfad = datei.as_posix()
            if AUSGENOMMEN_DATEIEN.search("/" + pfad):
                continue
            for nummer, zeile in enumerate(datei.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                anfang, vorige, zeilenkontext = 0, (None, "-"), {}
                for treffer in LINK.finditer(zeile):
                    url = html.unescape(treffer.group(1))
                    linktext = treffer.group(0)[: treffer.group(0).rfind("](")]
                    segment = zeile[anfang:treffer.start()] + " " + linktext
                    satz = re.split(r"(?<=[.;:])\s+(?=[A-ZÄÖÜ])", zeile[: treffer.start()])[-1]
                    zwischen = zeile[anfang:treffer.start()].strip(" ,·;")
                    anfang = treffer.end()
                    erwartet, art = erwartung(segment, url, satz)
                    if art == "-" and not zwischen and vorige[1] == "Aktenzeichen":
                        erwartet, art = vorige  # zweiter Link zur selben Entscheidung, etwa [Volltext]
                    vorige = (erwartet, art)
                    schluessel = (url, erwartet)
                    eintrag = links.setdefault(schluessel, Fundstelle(url, erwartet, art))
                    if art == "Aktenzeichen" and not eintrag.datum:
                        eintrag.datum = zitatdatum(segment, satz)
                    if art == "Aktenzeichen" and not eintrag.gericht:
                        vor_az = segment[: segment.rfind(erwartet)] if erwartet and erwartet in segment else segment
                        eintrag.gericht = zitatgericht(vor_az, satz)
                    if art == "Aktenzeichen":
                        # Weitere Links zur selben Entscheidung in derselben Zeile übernehmen Datum und Gericht.
                        frueher = zeilenkontext.setdefault(erwartet, (eintrag.datum, eintrag.gericht))
                        eintrag.datum = eintrag.datum or frueher[0]
                        eintrag.gericht = eintrag.gericht or frueher[1]
                    eintrag.orte.append(f"{pfad}:{nummer}")
    return {f"{k[0]}\x00{k[1]}": v for k, v in links.items()}


def pdf_text(daten: bytes) -> str:
    try:
        from pypdf import PdfReader
    except ImportError:
        return ""
    try:
        leser = PdfReader(io.BytesIO(daten))
        return "\n".join((seite.extract_text() or "") for seite in leser.pages[:40])
    except Exception:
        return ""


_CACHE: dict[str, tuple] = {}
_SPERREN: dict[str, threading.Lock] = {}
_SPERRE = threading.Lock()


def laden(url: str) -> tuple:
    """Lädt jede Adresse nur einmal, auch wenn mehrere Fundstellen auf sie zeigen."""
    with _SPERRE:
        sperre = _SPERREN.setdefault(url, threading.Lock())
    with sperre:
        if url not in _CACHE:
            _CACHE[url] = _laden(url)
        return _CACHE[url]


_HOST_SPERREN: dict[str, threading.Semaphore] = {}
FRIST = time.monotonic() + float(os.environ.get("LINKPRUEFUNG_MINUTEN", "40")) * 60


EINZELN = ("gesetze-im-internet.de", "bundesgerichtshof.de", "bverfg.de", "bundesverfassungsgericht.de")
_AUSFAELLE: dict[str, int] = {}


def _host(url: str) -> str:
    return urllib.parse.urlparse(url).netloc.lower()


def _host_sperre(url: str) -> threading.Semaphore:
    host = _host(url)
    with _SPERRE:
        return _HOST_SPERREN.setdefault(host, threading.Semaphore(1 if host.endswith(EINZELN) else 2))


def _lesen(antwort, ende: float) -> bytes:
    teile, groesse = [], 0
    while True:
        if time.monotonic() > ende:
            raise TimeoutError("Lesen dauerte länger als 60 Sekunden")
        stueck = antwort.read(65536)
        if not stueck:
            return b"".join(teile)
        teile.append(stueck)
        groesse += len(stueck)
        if groesse > 25_000_000:
            return b"".join(teile)


def _laden(url: str) -> tuple:
    """Gibt (HTTP-Status, Text, Fehlermeldung, Endadresse, Inhaltstyp) zurück."""
    fehler = ""
    host = _host(url)
    for versuch in range(3):
        if time.monotonic() > FRIST:
            return None, "", "Gesamtzeit abgelaufen, nicht mehr geladen", url, ""
        if _AUSFAELLE.get(host, 0) >= 4:
            return None, "", "Server antwortete wiederholt nicht, übrige Links übersprungen", url, ""
        try:
            with _host_sperre(url):
                anfrage = urllib.request.Request(url, headers=KOPF)
                with urllib.request.urlopen(anfrage, timeout=40) as antwort:
                    daten = _lesen(antwort, time.monotonic() + 60)
                    typ = antwort.headers.get("Content-Type", "")
                    status = antwort.status
                    endadresse = antwort.geturl()
                    zeichensatz = antwort.headers.get_content_charset() or "utf-8"
                time.sleep(1.0)
            _AUSFAELLE[host] = 0
            if daten[:5] == b"%PDF-" or "pdf" in typ:
                return status, pdf_text(daten), "", endadresse, typ
            if not re.match(r"text/|application/(xhtml|xml|json)", typ or "text/html"):
                return status, "", "", endadresse, typ
            roh = daten.decode(zeichensatz, errors="replace")
            roh = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", roh)
            return status, html.unescape(re.sub(r"<[^>]+>", " ", roh)), "", endadresse, typ
        except urllib.error.HTTPError as http:
            if http.code in (404, 410):
                return http.code, "", f"HTTP {http.code}", url, ""
            fehler = f"HTTP {http.code}"
        except Exception as anderer:  # Zeitüberschreitung, DNS, TLS
            fehler = type(anderer).__name__ + ": " + str(anderer)[:120]
            if "timed out" in fehler or "Timeout" in fehler:
                with _SPERRE:
                    _AUSFAELLE[host] = _AUSFAELLE.get(host, 0) + 1
        time.sleep(10 * (versuch + 1))
    return None, "", fehler, url, ""


def pruefen(eintrag: Fundstelle) -> tuple[str, str]:
    host = urllib.parse.urlparse(eintrag.url).netloc.lower()
    if any(host == d or host.endswith("." + d) for d in NICHT_ABRUFBAR):
        return "ÜBERSPRUNGEN", "Seite ist ohne Browser nicht lesbar"
    if eintrag.erwartet and SPEICHERFORMAT.search(urllib.parse.urlparse(eintrag.url).path):
        return "ÜBERSPRUNGEN", "Datei (docx, zip …), keine Entscheidung"
    status, text, fehler, endadresse, typ = laden(eintrag.url)
    if status in (404, 410):
        return "TOT", fehler
    if status is None:
        return "UNPRÜFBAR", fehler or "nicht erreichbar"
    if eintrag.erwartet is None:
        return "OHNE ANGABE", f"HTTP {status}"
    for adresse, art in ((eintrag.url, "UNSPEZIFISCH"), (endadresse, "UMGELEITET")):
        pfad = urllib.parse.urlparse(adresse).path
        if pfad in ("", "/") or ALLGEMEINE_SEITE.search(adresse):
            if art == "UMGELEITET" and adresse == eintrag.url:
                continue
            return art, ("führt auf " if art == "UMGELEITET" else "nur Start- oder Suchseite: ") + adresse
    if typ and re.match(r"(audio|video|image)/", typ):
        return "MEDIENDATEI", f"führt auf {typ} statt auf die Entscheidung: {endadresse}"
    if host.endswith("curia.europa.eu") and not re.match(r"[CT]-", eintrag.erwartet):
        return "UNPRÜFBAR", "EuGH-Seite nennt das nationale Aktenzeichen in der Regel nicht"
    if len(kompakt(text)) < MINDESTTEXT:
        return "UNPRÜFBAR", f"nur {len(kompakt(text))} Zeichen Text (Skript-Seite oder Captcha?)"
    if eintrag.art == "Vorschrift":
        zahl = eintrag.erwartet.split()[-1]
        muster = re.compile(r"(?:§|art\.?)\s*" + re.escape(zahl) + r"(?![0-9a-z])", re.IGNORECASE)
        return ("OK", "") if muster.search(LEERZEICHEN.sub(" ", text)) else ("FALSCH", f"{eintrag.erwartet} nicht gefunden")
    return ("OK", "") if kompakt(eintrag.erwartet) in kompakt(text) else ("FALSCH", f"{eintrag.erwartet} nicht gefunden")


def datenbanken(aktenzeichen: str) -> str:
    """Sucht das Aktenzeichen in Open Legal Data und NeuRIS (ohne Anmeldung)."""
    funde = []
    try:
        url = "https://de.openlegaldata.io/api/cases/?" + urllib.parse.urlencode(
            {"format": "json", "file_number": aktenzeichen})
        with urllib.request.urlopen(urllib.request.Request(url, headers=KOPF), timeout=30) as antwort:
            for fall in json.load(antwort).get("results", [])[:3]:
                funde.append(f"Open Legal Data: {fall['court']['name']}, {fall['date']}, "
                             f"https://de.openlegaldata.io/case/{fall['slug']}")
    except Exception as fehler:
        funde.append(f"Open Legal Data nicht erreichbar ({type(fehler).__name__})")
    try:
        url = "https://testphase.rechtsinformationen.bund.de/v1/rechtsprechung?" + urllib.parse.urlencode(
            {"searchTerm": aktenzeichen, "size": 20})
        with urllib.request.urlopen(urllib.request.Request(url, headers=KOPF), timeout=30) as antwort:
            for treffer in json.load(antwort).get("member", []):
                fall = treffer.get("item", {})
                if aktenzeichen in (fall.get("fileNumbers") or []):
                    # Adresse aus der API übernehmen; NeuRIS hat das Schema in der Testphase schon geändert.
                    html_url = next((e.get("contentUrl") for e in fall.get("encoding") or []
                                     if e.get("encodingFormat") == "text/html"), "")
                    funde.append(f"NeuRIS: {fall.get('courtName')}, {fall.get('decisionDate')}, "
                                 f"https://testphase.rechtsinformationen.bund.de{html_url}")
    except Exception as fehler:
        funde.append(f"NeuRIS nicht erreichbar ({type(fehler).__name__})")
    treffer = [f for f in funde if "nicht erreichbar" not in f]
    return "; ".join(funde) if treffer else "in keiner offenen Datenbank gefunden" + (
        "; " + "; ".join(funde) if funde else "")


_VORSCHLAEGE: dict[tuple, str] = {}


def _json(url: str):
    with urllib.request.urlopen(urllib.request.Request(url, headers=KOPF), timeout=30) as antwort:
        return json.load(antwort)


_OLD_SPERRE = threading.Semaphore(2)


def _old_json(url: str):
    """Open Legal Data schonend abfragen: höchstens zwei Anfragen gleichzeitig, bei 429 warten und
    bis zu dreimal neu versuchen. Ein Token aus OPENLEGALDATA_TOKEN (GitHub-Secret) hebt das Limit an."""
    kopf = dict(KOPF)
    if os.environ.get("OPENLEGALDATA_TOKEN"):
        kopf["Authorization"] = "Token " + os.environ["OPENLEGALDATA_TOKEN"]
    for versuch in range(4):
        with _OLD_SPERRE:
            try:
                with urllib.request.urlopen(urllib.request.Request(url, headers=kopf), timeout=30) as antwort:
                    return json.load(antwort)
            except urllib.error.HTTPError as fehler:
                if fehler.code != 429 or versuch == 3:
                    raise
                warten = min(int(fehler.headers.get("Retry-After") or 20), 90)
        time.sleep(warten)


def _enthaelt(url: str, aktenzeichen: str) -> bool | None:
    """True/False nach Abruf; None, wenn die Seite nicht abrufbar war."""
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=KOPF), timeout=20) as antwort:
            text = html.unescape(re.sub(r"<[^>]+>", " ", antwort.read(8_000_000).decode("utf-8", "replace")))
        return kompakt(aktenzeichen) in kompakt(text)
    except Exception:
        return None


def _fehlertext(fehler: Exception) -> str:
    return f"HTTP {fehler.code}" if isinstance(fehler, urllib.error.HTTPError) else type(fehler).__name__


def waehlen(treffer: list[tuple[str, str, str]], datum: str | None, gericht: tuple | None) -> tuple[str, str]:
    """Wählt aus (Gericht, Datum, Adresse) höchstens einen Treffer, der zu Gericht und Datum im Zitat passt.
    Rückgabe: (Adresse oder "", Gericht und Datum oder Grund)."""
    if not treffer:
        return "", "nicht gefunden"
    passend = [t for t in treffer if gericht_passt(gericht, t[0])]
    if not passend:
        return "", f"verworfen: Treffer bei {treffer[0][0]}, Zitat nennt anderes Gericht"
    if datum:
        gleich = [t for t in passend if t[1] == datum]
        if not gleich:
            return "", f"verworfen: Treffer {passend[0][0]} {passend[0][1]}, Zitat nennt {datum}"
        passend = gleich
    if len({(gerichtsart(t[0]), t[1]) for t in passend}) == 1:
        return passend[0][2], f"{passend[0][0]}, {passend[0][1]}"
    zusatz = "" if datum else ", Datum im Zitat fehlt"
    return "", f"mehrdeutig{zusatz}: " + "; ".join(f"{t[0]} {t[1]} {t[2]}" for t in passend[:3])


def vorschlag(aktenzeichen: str, datum: str | None, gericht: tuple | None = None) -> tuple[str, str]:
    """Sucht eine abrufbare Fundstelle: Bundesgerichte über rechtsprechung-im-internet.de
    (Dokumentnummer aus NeuRIS), übrige Gerichte über Open Legal Data. Gericht und Datum aus dem
    Zitat schließen gleichlautende Aktenzeichen anderer Gerichte aus; mehrere passende Treffer
    ohne Datum bleiben mehrdeutig. Rückgabe: (Adresse oder "", Gericht und Datum oder Grund)."""
    schluessel = (aktenzeichen, datum, gericht)
    if schluessel in _VORSCHLAEGE:
        return _VORSCHLAEGE[schluessel]
    ergebnis = ("", "nicht gefunden")
    neuris_fehlt = True
    try:
        daten = _json("https://testphase.rechtsinformationen.bund.de/v1/rechtsprechung?"
                      + urllib.parse.urlencode({"fileNumber": aktenzeichen, "size": 20}))
        faelle = [t.get("item", {}) for t in daten.get("member", [])]
        treffer = [(f.get("courtName") or "", f.get("decisionDate") or "",
                    "https://www.rechtsprechung-im-internet.de/jportal/?quelle=jlink&docid="
                    f"{f.get('documentNumber')}&psml=bsjrsprod.psml&max=true")
                   for f in faelle if aktenzeichen in (f.get("fileNumbers") or [])]
        if treffer:
            ergebnis = waehlen(treffer, datum, gericht)
            # Nur ein Treffer bei einem anderen Gericht gibt Open Legal Data noch eine Chance.
            neuris_fehlt = ergebnis[1].endswith("Zitat nennt anderes Gericht")
            # Dokumentnummer und Aktenzeichen stammen aus der amtlichen API; nur ein ausdrücklich
            # negativer Abruf verwirft den Vorschlag.
            if ergebnis[0] and _enthaelt(ergebnis[0], aktenzeichen) is False:
                ergebnis = ("", "rechtsprechung-im-internet.de: Seite ohne Aktenzeichen")
    except Exception as fehler:
        ergebnis = ("", f"NeuRIS nicht erreichbar ({_fehlertext(fehler)})")
    if neuris_fehlt:
        try:
            daten = _old_json("https://de.openlegaldata.io/api/cases/?"
                          + urllib.parse.urlencode({"format": "json", "file_number": aktenzeichen}))
            treffer = [(f["court"]["name"], f.get("date") or "", f"https://de.openlegaldata.io/case/{f['slug']}")
                       for f in daten.get("results", [])]
            if treffer:
                ergebnis = waehlen(treffer, datum, gericht)
                if ergebnis[0]:
                    with _OLD_SPERRE:
                        enthalten = _enthaelt(ergebnis[0], aktenzeichen)
                    if enthalten is None:  # Seite gerade nicht abrufbar: einmal später erneut
                        time.sleep(20)
                        with _OLD_SPERRE:
                            enthalten = _enthaelt(ergebnis[0], aktenzeichen)
                if ergebnis[0] and enthalten is not True:
                    ergebnis = ("", "Open Legal Data: Seite ohne Aktenzeichen oder nicht abrufbar")
        except Exception as fehler:
            if not ergebnis[0]:
                ergebnis = ("", f"Open Legal Data nicht erreichbar ({_fehlertext(fehler)})")
    _VORSCHLAEGE[schluessel] = ergebnis
    time.sleep(0.3)
    return ergebnis


VORSCHLAG_FUER = ("FALSCH", "TOT", "UMGELEITET", "UNSPEZIFISCH", "MEDIENDATEI", "ÜBERSPRUNGEN", "UNPRÜFBAR")
# Gesetzes- und Gesetzblattseiten: ein davor stehendes Aktenzeichen gehört nicht zu diesem Link.
GESETZESSEITEN = ("gesetze-im-internet.de", "recht.bund.de", "gesetze-bayern.de")


def eigene_datei(url: str) -> bool:
    return _host(url).endswith(EIGENE_DATEIEN) or "/docs/downloads/" in url


def braucht_vorschlag(status: str, e: Fundstelle) -> bool:
    return (status in VORSCHLAG_FUER and e.art == "Aktenzeichen" and not eigene_datei(e.url)
            and not _host(e.url).endswith(GESETZESSEITEN))


ERKLAERUNG = {
    "UMGELEITET": "Der Server leitet die alte Adresse auf eine Such- oder Übersichtsseite um.",
    "MEDIENDATEI": "Der Link führt auf eine Audio- oder Videodatei statt auf den Entscheidungstext.",
    "UNSPEZIFISCH": "Der Link zeigt nur auf eine Start- oder Suchseite des Gerichts.",
    "TOT": "Die Seite antwortet mit 404 oder 410.",
    "FALSCH": "Die Seite nennt das zitierte Aktenzeichen nicht. Teils ist der Link bewusst eine andere Quelle "
              "(Tabelle, Pressemitteilung, Gesetzblatt); bitte im Einzelfall prüfen.",
}


def bericht_md(ergebnisse: list, ordner: list[str], stand: str) -> str:
    """Bericht zum Weitergeben: Teil A reparaturbedürftige Links nach Befund und Plugin,
    Teil B nicht prüfbare Links mit einer zusätzlichen prüfbaren Quelle."""
    def zelle(e: Fundstelle) -> str:
        return f"{e.vorschlag}<br>({e.quelle})" if e.vorschlag else f"– ({e.quelle or 'nicht gesucht'})"
    teil_a = {st: [e for s, _, e in ergebnisse if s == st and braucht_vorschlag(s, e)] for st in ERKLAERUNG}
    teil_b = sorted((e for s, _, e in ergebnisse if s in ("UNPRÜFBAR", "ÜBERSPRUNGEN") and braucht_vorschlag(s, e)),
                    key=lambda e: e.orte[0])
    zeilen = [f"# Linkprüfung vom {stand}", "",
              f"Automatischer Abgleich aller Links in {', '.join(f'`{o}`' for o in ordner)}, vor denen ein "
              "Aktenzeichen steht: Die verlinkte Seite wird geladen und nach dem zitierten Aktenzeichen durchsucht.", "",
              "**Ersatzvorschläge:** Bundesgerichte über rechtsprechung-im-internet.de (Dokumentnummer aus der "
              "NeuRIS-API), andere Gerichte über Open Legal Data. Gericht und Datum des Treffers müssen zum Zitat "
              "passen; mehrere passende Treffer ohne Datum im Zitat bleiben mehrdeutig. Randnummern sind nicht geprüft.",
              "", "## Übersicht", "", "| Befund | Links | davon mit Ersatzvorschlag |", "| --- | ---: | ---: |"]
    for st, liste in teil_a.items():
        zeilen.append(f"| {st} | {len(liste)} | {sum(1 for e in liste if e.vorschlag)} |")
    zeilen += [f"| nur zusätzliche Quelle (Link nicht automatisch prüfbar) | {len(teil_b)} | "
               f"{sum(1 for e in teil_b if e.vorschlag)} |", "", "## Teil A: Links reparieren"]
    kopf = ["| Fundort | Aktenzeichen | bisheriger Link | Vorschlag |", "| --- | --- | --- | --- |"]
    for st, liste in teil_a.items():
        if not liste:
            continue
        zeilen += ["", f"### {st} ({len(liste)})", "", ERKLAERUNG[st]]
        plugins: dict[str, list] = {}
        for e in sorted(liste, key=lambda e: e.orte[0]):
            plugins.setdefault(e.orte[0].split("/", 1)[0], []).append(e)
        for plugin, eintraege in plugins.items():
            zeilen += ["", f"**{plugin}** ({len(eintraege)})", ""] + kopf
            zeilen += [f"| {'<br>'.join(e.orte)} | {e.erwartet} | {e.url} | {zelle(e)} |" for e in eintraege]
    if teil_b:
        zeilen += ["", "## Teil B: zusätzliche prüfbare Quelle", "",
                   "Diese Links sind nicht nachweislich falsch, aber maschinell nicht prüfbar (etwa openJur oder "
                   "Zeitüberschreitung). Ein zusätzlicher Link auf eine prüfbare Quelle macht sie kontrollierbar.", ""]
        zeilen += kopf + [f"| {'<br>'.join(e.orte)} | {e.erwartet} | {e.url} | {zelle(e)} |" for e in teil_b]
    return "\n".join(zeilen) + "\n"


def selbsttest() -> None:
    faelle = {
        "BGH, Beschluss vom 20.06.2018 – XII ZB 636/17, Rn. 8 ": "XII ZB 636/17",
        "BVerfG, 1 BvR 2540/12, Rn. 9 ": "1 BvR 2540/12",
        "BSG, Urteil vom 26.09.2024 – B 8 SO 13/22 R ": "B 8 SO 13/22 R",
        "BSG, Urteil vom 11.12.2007 – B 8/9b SO 20/06 R, Rn. 15. ": "B 8/9b SO 20/06 R",
        "LSG, Beschluss vom 23.04.2019 – L 1 KR 337/18 B PKH ": "L 1 KR 337/18 B PKH",
        "BAG, Beschluss vom 11.02.2025 – 4 AZB 26/24, Rn. 9 ": "4 AZB 26/24",
        "VerfGH Nordrhein-Westfalen, Beschluss vom 23.03.2021 – VerfGH 135/20 ": "VerfGH 135/20",
        "OLG Nürnberg, 10 UF 1456/15, openJur ": "10 UF 1456/15",
        "BFH, Urteil vom 14.02.2023 – IX R 3/22: ": "IX R 3/22",
        "LAG Bremen (Beschluss vom 23.03.2023 – 3 Ta 3/23) ": "3 Ta 3/23",
        "erst XII ZB 120/08, dann V ZA 3/25: ": "V ZA 3/25",
        "BGH, Beschluss vom 14.10.2021 – LwZB 2/20, Rn. 4 f. ": "LwZB 2/20",
        "Dienstgericht des Bundes, Beschluss vom 22.02.2006 – RiZ(R) 1/05, Rn. 5 ": "RiZ(R) 1/05",
        "[Gerichtstext 13 Wx 3/10": "13 Wx 3/10",
        "VerfGH Rheinland-Pfalz, Beschluss vom 17.02.2017 – VGH B 26/16 ": "VGH B 26/16",
        "BGH, Beschluss vom 17.06.2025 – VIII ZB 54/24, Rn. 24. [BGH, XII ZB 338/24": "XII ZB 338/24",
        "OLG Bamberg, Beschluss vom 30.11.2020 – 8 EK 76/20, Rn. 14: nennt OLG Nürnberg (4 EK 1305/15). ": "8 EK 76/20",
    }
    for text, soll in faelle.items():
        ist, art = erwartung(text, "https://example.org/x")
        assert ist == soll and art == "Aktenzeichen", (text, ist)
    assert erwartung("", "https://www.gesetze-im-internet.de/zpo/__851c.html") == ("§ 851c", "Vorschrift")
    assert erwartung("Art. 103 GG", "https://www.gesetze-im-internet.de/gg/art_103.html") == ("Art 103", "Vorschrift")
    assert erwartung("§ 115 Abs. 3 ZPO ", "https://example.org") == (None, "-")
    assert kompakt("XII ZB 636/17") == kompakt("XII ZB 636/17")
    # Gericht und Datum aus dem Zitat
    assert zitatdatum("BGH, 11.11.2022, V ZR 213/21") == "2022-11-11"
    assert zitatgericht("LG Freiburg, Urteil vom 21.09.2023 – ") == ("landgericht", "frei")
    assert zitatgericht("LAG Hessen, ") == ("landesarbeitsgericht", "hess")
    assert zitatgericht("Hanseatisches OLG, Urteil vom 12.10.2023 – ") == ("oberlandesgericht", None)
    assert zitatgericht("Die Interstate AG schuldet nach ") is None
    assert gericht_passt(("bundesgerichtshof", None), "Bundesgerichtshof")
    assert gericht_passt(("bundesgerichtshof", None), "BGH")
    assert not gericht_passt(("arbeitsgericht", "berl"), "Landesarbeitsgericht Berlin-Brandenburg")
    # Auswahl: anderes Gericht, anderes Datum, mehrdeutig ohne Datum, doppelter Treffer am selben Tag
    bochum = [("Landgericht Bochum", "2021-08-11", "https://x/bochum")]
    assert waehlen(bochum, "2023-09-21", ("landgericht", "frei"))[1].startswith("verworfen: Treffer bei Landgericht Bochum")
    assert waehlen(bochum, "2023-09-21", None)[1].startswith("verworfen: Treffer Landgericht Bochum 2021-08-11")
    bvl = [("BVerfG", "2012-06-13", "a"), ("BVerfG", "2012-10-01", "b"), ("BVerfG", "2012-07-18", "c")]
    assert waehlen(bvl, None, ("bundesverfassungsgericht", None))[1].startswith("mehrdeutig, Datum im Zitat fehlt")
    assert waehlen(bvl, "2012-07-18", None) == ("c", "BVerfG, 2012-07-18")
    vzr = [("BGH", "2022-11-11", "u1"), ("BGH", "2022-11-11", "u2")]
    assert waehlen(vzr, "2022-11-11", ("bundesgerichtshof", None)) == ("u1", "BGH, 2022-11-11")
    assert waehlen([], None, None) == ("", "nicht gefunden")
    print("Selbsttest bestanden.")


def main(argumente: list[str]) -> int:
    if argumente[:1] == ["--selbsttest"]:
        selbsttest()
        return 0
    nur_fundstellen = "--nur-fundstellen" in argumente
    ordner = [a for a in argumente if not a.startswith("--")] or STANDARD
    links = sammeln(ordner)
    if nur_fundstellen:
        links = {k: v for k, v in links.items() if v.erwartet is not None}
    print(f"{len(links)} Links in {', '.join(ordner)}", flush=True)
    ergebnisse: list[tuple[str, str, Fundstelle]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        auftraege = {pool.submit(pruefen, e): e for e in links.values()}
        for auftrag in concurrent.futures.as_completed(auftraege):
            eintrag = auftraege[auftrag]
            status, grund = auftrag.result()
            ergebnisse.append((status, grund, eintrag))
            print(f"{status:12} {eintrag.erwartet or '-':24} {eintrag.url}  {grund}", flush=True)

    offen = [e for st, _, e in ergebnisse if braucht_vorschlag(st, e)]
    ende = time.monotonic() + float(os.environ.get("LINKPRUEFUNG_VORSCHLAG_MINUTEN", "20")) * 60
    def _vorschlagen(e: Fundstelle) -> None:
        if time.monotonic() < ende:
            e.vorschlag, e.quelle = vorschlag(e.erwartet, e.datum, e.gericht)
        else:
            e.quelle = "nicht gesucht (Zeitgrenze)"
    print(f"Suche Ersatzlinks für {len(offen)} Links …", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(_vorschlagen, offen))

    reihenfolge = ["FALSCH", "TOT", "UMGELEITET", "UNSPEZIFISCH", "MEDIENDATEI", "UNPRÜFBAR", "ÜBERSPRUNGEN",
                   "OHNE ANGABE", "OK"]
    zaehlung = {s: sum(1 for e in ergebnisse if e[0] == s) for s in reihenfolge}
    bericht = ["## Linkprüfung", "", f"Geprüft: {', '.join(f'`{o}`' for o in ordner)}, {len(ergebnisse)} Links", ""]
    bericht += [f"- {s}: {zaehlung[s]}" for s in reihenfolge]
    for status in ("FALSCH", "TOT", "UMGELEITET", "UNSPEZIFISCH", "MEDIENDATEI", "UNPRÜFBAR", "ÜBERSPRUNGEN"):
        auswahl = sorted((e for e in ergebnisse if e[0] == status and (status != "ÜBERSPRUNGEN" or e[2].erwartet)),
                         key=lambda e: e[2].orte[0])
        if not auswahl:
            continue
        bericht += ["", f"### {status}", "", "| Erwartet | Link | Fundort | Befund | Vorschlag |",
                    "| --- | --- | --- | --- | --- |"]
        for _, grund, e in auswahl:
            orte = "<br>".join(e.orte[:3]) + (f"<br>(+{len(e.orte) - 3})" if len(e.orte) > 3 else "")
            bericht.append(f"| {e.erwartet or '-'} | {e.url} | {orte} | {grund} | {e.vorschlag or '–'} |")
    with open("linkpruefung-ergebnis.json", "w", encoding="utf-8") as datei:
        json.dump([{"status": st, "befund": gr, "erwartet": e.erwartet, "datum": e.datum,
                    "gericht": " ".join(x for x in e.gericht if x) if e.gericht else None, "link": e.url,
                    "fundorte": e.orte, "vorschlag": e.vorschlag, "quelle": e.quelle} for st, gr, e in ergebnisse
                   if st not in ("OK", "OHNE ANGABE")], datei, ensure_ascii=False, indent=1)
    with open("linkpruefung-bericht.md", "w", encoding="utf-8") as datei:
        datei.write(bericht_md(ergebnisse, ordner, time.strftime("%d.%m.%Y")))
    ausgabe = "\n".join(bericht)
    print("\n" + ausgabe)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as datei:
            datei.write(ausgabe + "\n")
    if zaehlung["FALSCH"] or zaehlung["TOT"] or zaehlung["UMGELEITET"]:
        print(f"::error::{zaehlung['FALSCH']} Link(s) führen nicht zur genannten Fundstelle, "
              f"{zaehlung['UMGELEITET']} werden auf eine Such- oder Startseite umgeleitet, {zaehlung['TOT']} sind tot.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
