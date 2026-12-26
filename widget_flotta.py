from __future__ import annotations

import argparse
import hashlib
import logging
import re
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup
from PIL import Image as PILImage, ImageDraw, ImageFont
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

REQUEST_TIMEOUT = 15
MAX_WORKERS = 4
ROME_TZ = ZoneInfo("Europe/Rome")
UTC_TZ = ZoneInfo("UTC")

FIELDS = [
    "Current Status", "Current Port", "Destination Port",
    "Departure time", "Arrival time", "Latitude", "Longitude",
    "Speed", "Compass", "Wind direction", "Temperature",
    "Humidity", "Pressure", "Wind speed", "Last Update",
]

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Accept-Language": "it-IT,it;q=0.9,en-US;q=0.8,en;q=0.7",
    "Cache-Control": "no-cache, no-store, must-revalidate",
    "Pragma": "no-cache",
}

RE_TIME_LT = re.compile(r"\s*\(LT\)\s*[A-Za-z]?$")
RE_TIME_L = re.compile(r"\s+[L]$")
RE_SPEED_NUM = re.compile(r"([0-9\.]+)")
RE_WIND_KMH = re.compile(r"Km/h", re.IGNORECASE)
RE_DATE_STR = re.compile(r"([0-9]{1,2}/[0-9]{1,2}/[0-9]{4}\s+[0-9]{1,2}:[0-9]{2}:[0-9]{2})")
RE_ALL_DATES = re.compile(r"[0-9]{1,2}/[0-9]{1,2}/[0-9]{4}\s+[0-9]{1,2}:[0-9]{2}:[0-9]{2}")
RE_IN_PORT = re.compile(r"\b(in\s+port|at\s+port|in\s+porto)\b", re.IGNORECASE)
RE_WIDGET_CLEAN = re.compile(r"[\x00-\x1f\x7f-\x9f■□\u25a0\u25a1]")

FIELD_PATTERNS: dict[str, re.Pattern[str]] = {
    "Current Status": re.compile(
        r"(?:Current Status|Status)[:\s]+([A-Za-z\s]+?)(?=\s*Current Port|\s*Destination Port|\s*Departure time|\s*Port|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Current Port": re.compile(
        r"(?:Current Port|Port of|Port)[:\s]+([A-Za-z\s\(\)\-\.]+?)(?=\s*Destination Port|\s*Departure time|\s*Arrival time|\s*Latitude|\s*Status|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Destination Port": re.compile(
        r"(?:Destination Port|Destination)[:\s]+([A-Za-z\s\(\)\-\.]+?)(?=\s*Arrival time|\s*Departure time|\s*Latitude|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Departure time": re.compile(
        r"Departure time[:\s]+([0-9/\-\.\:\s\(LT\)\w]+?)(?=\s*Latitude|\s*Destination Port|\s*Arrival time|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Arrival time": re.compile(
        r"Arrival time[:\s]+([0-9/\-\.\:\s\(LT\)\w]+?)(?=\s*Latitude|\s*Longitude|\s*Speed|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Latitude": re.compile(
        r"Latitude[:\s]+([0-9°\'\"\sNSEW\.\\\+\-\{\}\w\^\(\)]+?)(?=\s*Longitude|\s*Speed|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Longitude": re.compile(
        r"Longitude[:\s]+([0-9°\'\"\sEWD\.\\\+\-\{\}\w\^\(\)]+?)(?=\s*Speed|\s*Compass|$)",
        re.IGNORECASE | re.DOTALL,
    ),
    "Speed": re.compile(r"Speed[:\s]+([0-9\.]+\s*Knots)", re.IGNORECASE | re.DOTALL),
    "Compass": re.compile(r"Compass[:\s]+([0-9\.,]+(?:º|°|\s*N|\s*S|\s*E|\s*W)?)", re.IGNORECASE | re.DOTALL),
    "Wind direction": re.compile(r"Wind direction[:\s]+([0-9\.,]+(?:º|°|\s*N|\s*S|\s*E|\s*W)?)", re.IGNORECASE | re.DOTALL),
    "Temperature": re.compile(r"Temperature[:\s]+([0-9\.,\-]+(?:ºC|°C|°|C)?)", re.IGNORECASE | re.DOTALL),
    "Humidity": re.compile(r"Humidity[:\s]+([0-9\.]+\%)", re.IGNORECASE | re.DOTALL),
    "Pressure": re.compile(r"Pressure[:\s]+([0-9\.]+\s*hPa)", re.IGNORECASE | re.DOTALL),
    "Wind speed": re.compile(r"Wind speed[:\s]+([0-9\.]+\s*Km/h)", re.IGNORECASE | re.DOTALL),
}


@dataclass(frozen=True)
class ShipConfig:
    key: str
    name: str
    code: str
    archive_dir: str

    @property
    def code_slug(self) -> str:
        return self.code.strip().lower()

    @property
    def file_tag(self) -> str:
        return self.name.replace(" ", "_")

    @property
    def ship_info_url(self) -> str:
        return f"https://webcams.costa.it/Infocruise/Ship.aspx?ship={self.code}"

    @property
    def webcams(self) -> dict[str, str]:
        return {
            "Webcam_1": f"https://webcams.costa.it/Infocruise/GetImage.aspx?imgType=webcam&imgName=WebCam_{self.code}_1.jpg",
            "Webcam_2": f"https://webcams.costa.it/Infocruise/GetImage.aspx?imgType=webcam&imgName=WebCam_{self.code}_2.jpg",
        }


SHIPS: dict[str, ShipConfig] = {
    "deliziosa": ShipConfig("deliziosa", "Costa Deliziosa", "DE", "archivio_costa_deliziosa"),
    "pacifica": ShipConfig("pacifica", "Costa Pacifica", "PA", "archivio_costa_pacifica"),
    "smeralda": ShipConfig("smeralda", "Costa Smeralda", "ME", "archivio_costa_smeralda"),
    "diadema": ShipConfig("diadema", "Costa Diadema", "DI", "archivio_costa_diadema"),
    "toscana": ShipConfig("toscana", "Costa Toscana", "TO", "archivio_costa_toscana"),
    "serena": ShipConfig("serena", "Costa Serena", "SE", "archivio_costa_serena"),
    "favolosa": ShipConfig("favolosa", "Costa Favolosa", "FA", "archivio_costa_favolosa"),
    "fascinosa": ShipConfig("fascinosa", "Costa Fascinosa", "FS", "archivio_costa_fascinosa"),
}


@dataclass
class FetchResult:
    text: str = ""
    content: bytes = b""
    content_type: str = ""
    status_code: int | None = None
    error: str = ""


def resolve_ship(ship_arg: str) -> ShipConfig:
    normalized = ship_arg.strip().lower()
    if normalized in SHIPS:
        return SHIPS[normalized]
    for cfg in SHIPS.values():
        if normalized == cfg.code.lower() or normalized == cfg.name.lower():
            return cfg
    valid = ", ".join(f"{k} ({v.code})" for k, v in SHIPS.items())
    raise ValueError(f"Nave '{ship_arg}' non riconosciuta. Valori disponibili: {valid}")


def is_in_port_status(status_str: str) -> bool:
    low = (status_str or "").strip().lower()
    return low == "port" or bool(RE_IN_PORT.search(low))


def normalize_ship_fields(values: dict[str, str]) -> dict[str, str]:
    status_str = (values.get("Current Status") or "").strip()
    if status_str and status_str != "N/D" and not is_in_port_status(status_str):
        values["Current Port"] = "N/D"
    return values


def clean_time_field(val: str) -> str:
    if not val or val == "N/D":
        return "N/D"
    val = RE_TIME_LT.sub(" (LT)", val)
    val = RE_TIME_L.sub("", val)
    return val.strip()


def clean_speed_field(val: str) -> str:
    if not val or val == "N/D":
        return "N/D"
    match = RE_SPEED_NUM.search(val)
    if match:
        try:
            knots = float(match.group(1))
            kmh = knots * 1.852
            return f"{knots} knots ({kmh:.1f} km/h)"
        except ValueError:
            pass
    return val.replace("Knots", "knots")


def clean_wind_speed_field(val: str) -> str:
    if not val or val == "N/D":
        return "N/D"
    return RE_WIND_KMH.sub("km/h", val)


def convert_gmt_to_rome(date_str: str) -> str:
    match = RE_DATE_STR.search(date_str)
    if not match:
        return date_str
    dt_utc = datetime.strptime(match.group(1), "%d/%m/%Y %H:%M:%S").replace(tzinfo=UTC_TZ)
    return dt_utc.astimezone(ROME_TZ).strftime("%d/%m/%Y %H:%M:%S")


def extract_field_robust(text: str, field_name: str) -> str:
    if not text:
        return "N/D"

    if field_name == "Last Update":
        matches = RE_ALL_DATES.findall(text)
        if matches:
            valid_dates: list[tuple[datetime, str]] = []
            for m in matches:
                try:
                    dt = datetime.strptime(m, "%d/%m/%Y %H:%M:%S")
                    valid_dates.append((dt, m))
                except ValueError:
                    continue
            if valid_dates:
                valid_dates.sort(key=lambda x: x[0], reverse=True)
                return convert_gmt_to_rome(valid_dates[0][1])
        return "N/D"

    pattern = FIELD_PATTERNS.get(field_name)
    if pattern:
        m = pattern.search(text)
        if m:
            val = " ".join(m.group(1).split())
            if field_name == "Current Status" and val.lower() == "in":
                return "In port"
            if field_name in ("Departure time", "Arrival time"):
                return clean_time_field(val)
            if field_name == "Speed":
                return clean_speed_field(val)
            if field_name == "Wind speed":
                return clean_wind_speed_field(val)
            return val

    return "N/D"


def now_local() -> datetime:
    return datetime.now().astimezone()


def make_session() -> requests.Session:
    session = requests.Session()
    session.headers.update(HEADERS)
    retry = Retry(
        total=2,
        backoff_factor=0.4,
        status_forcelist=(429, 500, 502, 503, 504),
        allowed_methods=("GET",),
    )
    adapter = HTTPAdapter(pool_connections=16, pool_maxsize=16, max_retries=retry)
    session.mount("https://", adapter)
    session.mount("http://", adapter)
    return session


def fetch(session: requests.Session, url: str) -> FetchResult:
    try:
        separator = "&" if "?" in url else "?"
        bust_url = f"{url}{separator}_ts={int(time.time())}"
        response = session.get(bust_url, timeout=REQUEST_TIMEOUT)
        response.raise_for_status()
        return FetchResult(
            text=response.text,
            content=response.content,
            content_type=response.headers.get("Content-Type", ""),
            status_code=response.status_code,
        )
    except requests.RequestException as exc:
        return FetchResult(error=f"{type(exc).__name__}: {exc}")


def extract_ship_info(session: requests.Session, ship_cfg: ShipConfig, ts: datetime) -> dict[str, str]:
    values = {field: "N/D" for field in FIELDS}
    resp = fetch(session, ship_cfg.ship_info_url)
    if resp.error or not resp.text.strip():
        values["Last Update"] = ts.astimezone(ROME_TZ).strftime("%d/%m/%Y %H:%M:%S")
        return values

    soup = BeautifulSoup(resp.text, "html.parser")
    testo = soup.get_text()

    for field in FIELDS:
        val = extract_field_robust(testo, field)
        if val != "N/D":
            values[field] = val

    values = normalize_ship_fields(values)

    if values["Last Update"] == "N/D":
        values["Last Update"] = ts.astimezone(ROME_TZ).strftime("%d/%m/%Y %H:%M:%S")

    return values


def is_jpeg(data: bytes, content_type: str) -> bool:
    return data.startswith(b"\xff\xd8\xff") or "image/jpeg" in content_type.lower()


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def widget_webcam_filename(ship_cfg: ShipConfig, label: str) -> str:
    idx = "1" if label.endswith("1") else "2"
    return f"latest_webcam_{ship_cfg.code_slug}_{idx}.jpg"


def widget_table_filename(ship_cfg: ShipConfig) -> str:
    return f"latest_table_{ship_cfg.code_slug}.png"


def update_widget_latest(base_dir: Path, ship_cfg: ShipConfig, label: str, image_bytes: bytes) -> Path:
    widget_dir = base_dir / "widget"
    widget_dir.mkdir(parents=True, exist_ok=True)
    target = widget_dir / widget_webcam_filename(ship_cfg, label)
    target.write_bytes(image_bytes)
    return target


def download_widget_webcams(session: requests.Session, base_dir: Path, ship_cfg: ShipConfig) -> None:
    for label, url in ship_cfg.webcams.items():
        response = fetch(session, url)
        if response.error:
            logging.warning("[%s] %s: %s", ship_cfg.key, label, response.error)
            continue
        if not is_jpeg(response.content, response.content_type):
            logging.warning("[%s] %s non ha restituito JPEG", ship_cfg.key, label)
            continue
        saved = update_widget_latest(base_dir, ship_cfg, label, response.content)
        logging.info("[%s] Widget webcam aggiornata: %s (%s)", ship_cfg.key, saved, sha256(response.content)[:12])


def _clean_widget_text(val: str) -> str:
    if not val:
        return ""
    cleaned = RE_WIDGET_CLEAN.sub("", val)
    return cleaned.replace("$", "").replace("\\", "").strip()


def _load_widget_font(size: int, bold: bool = False):
    candidates = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "arialbd.ttf" if bold else "arial.ttf",
    ]
    for font_path in candidates:
        try:
            if Path(font_path).exists():
                return ImageFont.truetype(font_path, size=size)
        except OSError:
            continue
    return ImageFont.load_default()


def update_widget_table(base_dir: Path, ship_cfg: ShipConfig, ship: dict[str, str]) -> Path:
    widget_dir = base_dir / "widget"
    widget_dir.mkdir(parents=True, exist_ok=True)
    target = widget_dir / widget_table_filename(ship_cfg)

    normalized_ship = normalize_ship_fields(dict(ship))
    rows = [
        (_clean_widget_text(field), _clean_widget_text(normalized_ship.get(field, "N/D")))
        for field in FIELDS
        if normalized_ship.get(field, "N/D") != "N/D"
    ]
    if not rows:
        rows = [("Stato", "Nessun dato disponibile")]

    scale = 2
    pad_x = 12 * scale
    pad_y = 6 * scale
    header_pad_y = 8 * scale
    min_col1_w = 155 * scale
    min_col2_w = 240 * scale

    title_color = (50, 112, 160, 255)
    row_even_bg = (255, 255, 255, 255)
    row_odd_bg = (238, 242, 245, 255)
    grid_color = (128, 128, 128, 255)
    text_color = (30, 35, 40, 255)

    font_title = _load_widget_font(17 * scale, bold=True)
    font_key = _load_widget_font(11 * scale, bold=True)
    font_val = _load_widget_font(11 * scale, bold=False)

    dummy = PILImage.new("RGBA", (10, 10))
    draw_tmp = ImageDraw.Draw(dummy)

    max_key_w = 0
    max_val_w = 0
    measured_rows: list[tuple[str, str, int, int, int]] = []

    for key, val in rows:
        bbox_k = draw_tmp.multiline_textbbox((0, 0), key, font=font_key)
        bbox_v = draw_tmp.multiline_textbbox((0, 0), val, font=font_val)
        kw = bbox_k[2] - bbox_k[0]
        kh = bbox_k[3] - bbox_k[1]
        vw = bbox_v[2] - bbox_v[0]
        vh = bbox_v[3] - bbox_v[1]
        max_key_w = max(max_key_w, kw)
        max_val_w = max(max_val_w, vw)
        row_h = max(kh, vh, 14 * scale) + pad_y * 2
        measured_rows.append((key, val, bbox_k[1], bbox_v[1], row_h))

    col1_w = max(min_col1_w, max_key_w + pad_x * 2)
    col2_w = max(min_col2_w, max_val_w + pad_x * 2)

    bbox_t = draw_tmp.textbbox((0, 0), ship_cfg.name, font=font_title)
    title_w = bbox_t[2] - bbox_t[0]
    title_h = bbox_t[3] - bbox_t[1]
    header_h = max(36 * scale, title_h + header_pad_y * 2)

    total_w = max(col1_w + col2_w, title_w + pad_x * 2)
    if total_w > col1_w + col2_w:
        col2_w = total_w - col1_w

    total_h = header_h + sum(item[4] for item in measured_rows)

    img = PILImage.new("RGBA", (total_w, total_h), row_even_bg)
    draw = ImageDraw.Draw(img)

    draw.rectangle([0, 0, total_w, header_h], fill=row_even_bg)
    title_y = (header_h - title_h) // 2 - bbox_t[1]
    draw.text((pad_x, title_y), ship_cfg.name, fill=title_color, font=font_title)
    draw.line([(0, header_h), (total_w, header_h)], fill=grid_color, width=1)

    y = header_h
    for idx, (key, val, k_top, v_top, row_h) in enumerate(measured_rows):
        row_bg = row_even_bg if idx % 2 == 0 else row_odd_bg
        draw.rectangle([0, y, total_w, y + row_h], fill=row_bg)
        draw.line([(0, y + row_h), (total_w, y + row_h)], fill=grid_color, width=1)
        draw.line([(col1_w, y), (col1_w, y + row_h)], fill=grid_color, width=1)

        draw.text((pad_x, y + pad_y - k_top), key, fill=text_color, font=font_key)
        draw.text((col1_w + pad_x, y + pad_y - v_top), val, fill=text_color, font=font_val)
        y += row_h

    draw.rectangle([0, 0, total_w - 1, total_h - 1], outline=grid_color, width=1)
    img.save(target, "PNG", optimize=True)
    return target


def run_widget_for_ship(ship_cfg: ShipConfig, output_root: Path, session: requests.Session) -> None:
    ts = now_local()
    base_dir = output_root / ship_cfg.archive_dir
    logging.info("Aggiornamento widget %s (%s)", ship_cfg.name, ship_cfg.code)

    ship_info = extract_ship_info(session, ship_cfg, ts)
    table_path = update_widget_table(base_dir, ship_cfg, ship_info)
    logging.info("[%s] Tabella widget aggiornata: %s", ship_cfg.key, table_path)

    download_widget_webcams(session, base_dir, ship_cfg)


def main() -> None:
    parser = argparse.ArgumentParser(description="Aggiorna solo i file widget per le navi Costa Crociere")
    parser.add_argument(
        "--ship",
        default="all",
        help="chiave o codice nave (deliziosa, pacifica, smeralda, diadema, toscana, serena, favolosa, fascinosa, oppure 'all')",
    )
    parser.add_argument("--output", type=Path, default=None, help="cartella radice alternativa")
    args = parser.parse_args()

    logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")
    output_root = args.output.expanduser().resolve() if args.output else Path(__file__).resolve().parent

    if args.ship.strip().lower() == "all":
        targets = list(SHIPS.values())
    else:
        targets = [resolve_ship(args.ship)]

    session = make_session()
    try:
        if len(targets) > 1:
            with ThreadPoolExecutor(max_workers=MAX_WORKERS) as executor:
                futures = {executor.submit(run_widget_for_ship, cfg, output_root, session): cfg for cfg in targets}
                for future in as_completed(futures):
                    cfg = futures[future]
                    try:
                        future.result()
                    except Exception:
                        logging.exception("[%s] Errore durante l'aggiornamento widget", cfg.key)
        else:
            for ship_cfg in targets:
                try:
                    run_widget_for_ship(ship_cfg, output_root, session)
                except Exception:
                    logging.exception("[%s] Errore durante l'aggiornamento widget", ship_cfg.key)
    finally:
        session.close()


if __name__ == "__main__":
    main()
