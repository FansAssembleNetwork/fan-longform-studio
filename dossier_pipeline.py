#!/usr/bin/env python3
"""
THE TVA FILES (Fans Assemble Network) — Automated Zero-Cost Long-Form YouTube Pipeline (v3.0)
  1. Marvel-famous branding (SERIES_NAME, default: "THE TVA FILES") + TTS pronunciation fixes
  2. Universe-matched BGM routing (assets/bgm/marvel/, dc/, starwars/, scifi/, default/)
  3. Zero-jitter sub-pixel 24 FPS cinema motion (OpenCV warpAffine with cosine ease-in-out)
  4. Movie-like clean bottom cinema subtitles (ASS burn-in + SRT export)
  5. High-CTR cinema thumbnails (Anton display font + color pop + TVA amber stamp)
  6. Beat-by-beat visual/audio sync (fast 3.5-5.5s hook cuts, 6-9s body cuts)
  7. Animated Like / Subscribe / Bell & Comment pop-up overlays
"""
import argparse
import base64
import datetime
import io
import json
import math
import os
import re
import subprocess
import time
from pathlib import Path

import cv2
import numpy as np
import requests
from PIL import Image, ImageDraw, ImageEnhance, ImageFilter, ImageFont
from universes import resolve_universe_profile

FPS = 24
WIDTH, HEIGHT = 1920, 1080

SERIES_NAME = os.getenv("SERIES_NAME", "F.A.N. Vault").strip() or "F.A.N. Vault"
CHANNEL_NAME = os.getenv("CHANNEL_NAME", "FANS ASSEMBLE NETWORK").strip() or "FANS ASSEMBLE NETWORK"

CF_ACCOUNT_ID = os.getenv("CF_LONGFORM_ACCOUNT_ID", "").strip()
CF_API_TOKEN = os.getenv("CF_LONGFORM_API_TOKEN", "").strip()
CF_FLUX2_MODEL = os.getenv("CF_FLUX2_MODEL", "@cf/black-forest-labs/flux-2-klein-4b").strip()
CF_FLUX1_MODEL = os.getenv("CF_FLUX1_MODEL", "@cf/black-forest-labs/flux-1-schnell").strip()

COMICVINE_API_KEY = os.getenv("COMICVINE_API_KEY", "").strip()
TMDB_API_KEY = os.getenv("TMDB_API_KEY", "").strip()
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "").strip()
GEMINI_MODELS = [
    m.strip()
    for m in os.getenv(
        "GEMINI_MODELS",
        "gemini-3.5-flash-lite,gemini-3.8-flash,gemini-flash-lite-latest,gemini-flash-latest",
    ).split(",")
    if m.strip()
]

GOOGLE_SHEET_ID = os.getenv("GOOGLE_SHEET_ID", "").strip()
GOOGLE_SHEET_TAB = os.getenv("GOOGLE_SHEET_TAB", "Longform_Queue").strip() or "Longform_Queue"

TTS_VOICE_NAME = os.getenv("TTS_VOICE_NAME", "en-US-Chirp3-HD-Charon").strip()
TTS_LANGUAGE = "-".join(TTS_VOICE_NAME.split("-")[:2]) or "en-US"
TTS_SPEAKING_RATE = float(os.getenv("TTS_SPEAKING_RATE", "0.97"))

HTTP_HEADERS = {
    "User-Agent": "FansAssembleNetworkTVAFiles/3.0 (Automated Lore Documentary)"
}

STYLE_SUFFIX = (
    ", IMAX 16:9 theatrical live-action cinema still, 35mm film grain, "
    "dramatic volumetric lighting, ultra-detailed textures, photorealistic, "
    "pure wordless photography, blank unlabelled surfaces, zero typography"
)

SHEET_COLUMNS = [
    "id",
    "title",
    "franchise",
    "thumbnail_text",
    "use_comics",
    "angle",
    "status",
    "privacy",
    "youtube_url",
    "published_utc",
]


def run_cmd(cmd, label="cmd"):
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"{label} failed:\n{res.stderr[-1200:]}")
    return res.stdout


def probe_duration(media_path):
    out = run_cmd([
        "ffprobe", "-v", "error", "-show_entries", "format=duration",
        "-of", "default=noprint_wrappers=1:nokey=1", str(media_path),
    ], label=f"ffprobe {Path(media_path).name}")
    return float(out.strip())


def fmt_timestamp(sec):
    s = int(round(sec))
    m, s = divmod(s, 60)
    h, m = divmod(m, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"


# === FAN_VAULT_BRAND_GUARD ===
def enforce_fan_vault_branding(text: str) -> str:
    if not text:
        return text
    out = re.sub(r"\b(?:the\s+)?tva\s+files?\b", "F.A.N. Vault", text, flags=re.IGNORECASE)
    out = re.sub(r"\bf\.?a\.?v\.?\s+vault\b", "F.A.N. Vault", out, flags=re.IGNORECASE)
    out = out.replace("F.A.N. Dossier", "F.A.N. Vault").replace("#TheTVAFiles", "#FANVault")
    return out



_ACTIVE_BGM_NAME = ""

def _active_music_credit_line():
    if "clash_defiant" in str(_ACTIVE_BGM_NAME or "").lower():
        return "\nMusic: Clash Defiant by Kevin MacLeod (incompetech.com) \u2014 Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)."
    return ""

def sanitize_tts_text(text):
    """Fix acronyms & Marvel comic proper nouns so Chirp 3: HD pronounces them cleanly."""
    t = re.sub(r"\b(Earth|Universe|Dimension)-(\d+)\b", r"\1 \2", text)
    pronunciations = [
        (r"\bF\.A\.N\.\s*VAULT\b", "F A N Vault"),
        (r"\bTHE TVA FILES\b", "F A N Vault"),
        (r"\bFANS ASSEMBLE NETWORK\b", "Fans Assemble Network"),
        (r"\bF\.A\.N\.", "F A N"),
        (r"\bTVA\b", "T V A"),
        (r"\bMCU\b", "M C U"),
        (r"\bS\.H\.I\.E\.L\.D\.", "SHIELD"),
        (r"\bDoomstadt\b", "Doom-stat"),
        (r"\bThor Corps\b", "Thor Core"),
        (r"\bTechnopolis\b", "Tek-nop-oh-lis"),
        (r"\bDossier\b", "File"),
    ]
    pronunciations.extend([
        (r"\bFAN\s+Vault\b", "F A N Vault"),
        (r"\bDestin\s+Daniel\s+Cretton\b", "Destin Daniel Cretten"),
        (r"\bOscorp\b", "Oz-corp"),
    ])
    pronunciations.extend([
        # Dune
        (r"\bArrakis\b", "Ah-rack-iss"),
        (r"\bScytale\b", "Sky-tale"),
        (r"\bTleilaxu\b", "Tlay-lack-soo"),
        (r"\bBene\s+Tleilax\b", "Ben-ay Tlay-lacks"),
        (r"\bBene\s+Gesserit\b", "Ben-ay Jess-er-it"),
        (r"\bKwisatz\s+Haderach\b", "Kwee-sats Had-er-ack"),
        (r"\bChani\b", "Chah-nee"),
        (r"\bGhanima\b", "Gah-nee-mah"),
        (r"\bAlia\b", "Ah-lee-ah"),
        (r"\bAtreides\b", "Ah-tray-deez"),
        (r"\bHarkonnen\b", "Har-koh-nen"),
        (r"\bCorrino\b", "Coh-ree-no"),
        (r"\bMuad['\u2019]Dib\b", "Mwah-deeb"),
        (r"\bShai-Hulud\b", "Shy Hoo-lood"),
        (r"\bSietch\b", "Seetch"),
        (r"\bGhola\b", "Go-lah"),
        # Marvel / Star Wars / Fantasy / Sci-Fi
        (r"\bLatveria\b", "Lat-veer-ee-ah"),
        (r"\bSokovia\b", "So-ko-vee-ah"),
        (r"\bKamar-Taj\b", "Kah-mar Tahj"),
        (r"\bChthon\b", "Kuh-thon"),
        (r"\bCoruscant\b", "Kor-uh-sahnt"),
        (r"\bAhsoka\b", "Ah-so-kah"),
        (r"\bTargaryen\b", "Tar-gair-ee-en"),
        (r"\bValyria\b", "Vah-leer-ee-ah"),
        (r"\bNa['\u2019]vi\b", "Nah-vee"),
        (r"\bEywa\b", "Ay-wah"),
    ])
    for pat, rep in pronunciations:
        t = re.sub(pat, rep, t, flags=re.IGNORECASE)
    t = re.sub(r"\[PAUSE\]", " ", t, flags=re.IGNORECASE)
    return re.sub(r"\s+", " ", t).strip()


def clean_subtitle_display_text(text):
    t = re.sub(r"\[PAUSE\]", " ", text, flags=re.IGNORECASE)
    return re.sub(r"\s+", " ", t).strip()


def slugify_episode_id(title, row_num=0):
    slug = re.sub(r"[^a-z0-9]+", "_", (title or "episode").lower()).strip("_")
    slug = "_".join(slug.split("_")[:4])[:36]
    prefix = f"ep{row_num:02d}" if row_num > 0 else datetime.datetime.now(datetime.timezone.utc).strftime("ep_%Y%m%d")
    return f"{prefix}_{slug}"


def _parse_bool(val, default=True):
    s = str(val or "").strip().lower()
    if s in ("true", "yes", "1", "y"):
        return True
    if s in ("false", "no", "0", "n"):
        return False
    return default


def _find_font(size, style="bold"):
    fonts_dir = Path("assets/fonts")
    if style == "cinzel":
        candidates = [str(fonts_dir / "Cinzel-Bold.ttf"), str(fonts_dir / "Anton-Regular.ttf"), "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf"]
    elif style == "bangers":
        candidates = [str(fonts_dir / "Bangers-Regular.ttf"), str(fonts_dir / "Anton-Regular.ttf"), "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]
    elif style in ("display", "anton"):
        candidates = [str(fonts_dir / "Anton-Regular.ttf"), "/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Black.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]
    elif style == "bold":
        candidates = ["/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Bold.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]
    else:
        candidates = ["/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Medium.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"]
    for p_f in candidates:
        if os.path.exists(p_f):
            try:
                return ImageFont.truetype(p_f, size)
            except Exception:
                pass
    return ImageFont.load_default()


# =====================================================================
# STAGE 0: PRE-FLIGHT AUTH & DEPENDENCY VERIFICATION
# =====================================================================
def _build_youtube_credentials():
    from google.oauth2.credentials import Credentials
    from google.auth.transport.requests import Request as GoogleAuthRequest

    client_id = os.getenv("YT_CLIENT_ID", "").strip()
    client_secret = os.getenv("YT_CLIENT_SECRET", "").strip()
    refresh_token = os.getenv("YT_REFRESH_TOKEN", "").strip()
    if not (client_id and client_secret and refresh_token):
        raise RuntimeError("Missing YT_CLIENT_ID, YT_CLIENT_SECRET, or YT_REFRESH_TOKEN secrets.")

    yt_scope = "https" + "://www.googleapis.com/auth/youtube.upload"
    token_uri = "https" + "://oauth2.googleapis.com/token"
    creds = Credentials(
        token=None,
        refresh_token=refresh_token,
        token_uri=token_uri,
        client_id=client_id,
        client_secret=client_secret,
        scopes=[yt_scope],
    )
    creds.refresh(GoogleAuthRequest())
    return creds


def run_preflight_checks(dry_run=False):
    print("[PREFLIGHT] Verifying FFmpeg, OpenCV, Cloudflare, TTS, and YouTube auth...", flush=True)
    run_cmd(["ffmpeg", "-version"], label="preflight ffmpeg")
    run_cmd(["ffprobe", "-version"], label="preflight ffprobe")
    if not CF_ACCOUNT_ID or not CF_API_TOKEN:
        raise RuntimeError("PREFLIGHT FAILED: Missing CF_LONGFORM_ACCOUNT_ID or CF_LONGFORM_API_TOKEN.")
    _get_tts_auth_headers()
    print("[PREFLIGHT] Google Cloud TTS auth OK", flush=True)
    if not dry_run:
        _build_youtube_credentials()
        print("[PREFLIGHT] YouTube OAuth token refresh OK", flush=True)


# =====================================================================
# GOOGLE SHEETS QUEUE MANAGER
# =====================================================================
def _get_sheets_service():
    sa_raw = os.getenv("GCP_SA_JSON", "").strip()
    if not sa_raw:
        raise RuntimeError("GCP_SA_JSON secret is required to access Google Sheets.")
    from google.oauth2 import service_account
    from googleapiclient.discovery import build

    sheets_scope = "https" + "://www.googleapis.com/auth/spreadsheets"
    creds = service_account.Credentials.from_service_account_info(
        json.loads(sa_raw),
        scopes=[sheets_scope],
    )
    return build("sheets", "v4", credentials=creds)


def _ensure_sheet_tab_and_seed(sheets_svc, sheet_id, tab_name, seed_queue_path):
    meta = sheets_svc.spreadsheets().get(spreadsheetId=sheet_id).execute()
    existing_tabs = [s["properties"]["title"] for s in meta.get("sheets", [])]

    if tab_name not in existing_tabs:
        print(f"[SHEETS] Creating missing tab '{tab_name}'...", flush=True)
        sheets_svc.spreadsheets().batchUpdate(
            spreadsheetId=sheet_id,
            body={"requests": [{"addSheet": {"properties": {"title": tab_name}}}]},
        ).execute()

    resp = sheets_svc.spreadsheets().values().get(
        spreadsheetId=sheet_id, range=f"'{tab_name}'!A1:J500"
    ).execute()
    rows = resp.get("values", [])

    if not rows:
        print(f"[SHEETS] Initializing headers & starter topics in '{tab_name}'...", flush=True)
        seed_rows = [SHEET_COLUMNS]
        if seed_queue_path.exists():
            for item in json.loads(seed_queue_path.read_text(encoding="utf-8")):
                seed_rows.append([
                    item.get("id", ""),
                    item.get("title", ""),
                    item.get("franchise", ""),
                    item.get("thumbnail_text", ""),
                    "TRUE" if item.get("use_comics", True) else "FALSE",
                    item.get("angle", ""),
                    item.get("status", "pending"),
                    item.get("privacy", ""),
                    item.get("youtube_url", ""),
                    item.get("published_utc", ""),
                ])
        sheets_svc.spreadsheets().values().update(
            spreadsheetId=sheet_id,
            range=f"'{tab_name}'!A1",
            valueInputOption="USER_ENTERED",
            body={"values": seed_rows},
        ).execute()
        rows = seed_rows

    return rows


def load_next_from_sheet(sheet_id, tab_name, episode_id_filter, seed_queue_path):
    sheets_svc = _get_sheets_service()
    rows = _ensure_sheet_tab_and_seed(sheets_svc, sheet_id, tab_name, seed_queue_path)
    if len(rows) < 2:
        return sheets_svc, None, None

    headers = [h.strip().lower() for h in rows[0]]
    col_idx = {name: i for i, name in enumerate(headers)}

    def _cell(row, key, default=""):
        i = col_idx.get(key)
        if i is None or i >= len(row):
            return default
        return str(row[i]).strip()

    for row_num, row in enumerate(rows[1:], start=2):
        title = _cell(row, "title")
        if not title:
            continue
        status = _cell(row, "status").lower()
        ep_id = _cell(row, "id") or slugify_episode_id(title, row_num - 1)
        franchise = _cell(row, "franchise", "Cinema & Sci-Fi")
        default_comics = any(
            k in franchise.lower()
            for k in ("marvel", "mcu", "dc", "batman", "superman", "star wars", "monsterverse", "godzilla")
        )
        item = {
            "id": ep_id,
            "title": title,
            "franchise": franchise,
            "thumbnail_text": _cell(row, "thumbnail_text"),
            "use_comics": _parse_bool(_cell(row, "use_comics"), default=default_comics),
            "angle": _cell(row, "angle"),
            "status": status or "draft",
            "privacy": _cell(row, "privacy").lower(),
        }
        if episode_id_filter:
            if item["id"] == episode_id_filter:
                return sheets_svc, item, row_num
        elif status == "pending":
            return sheets_svc, item, row_num

    return sheets_svc, None, None


def mark_sheet_row_published(sheets_svc, sheet_id, tab_name, row_num, ep_id, privacy, yt_url, pub_utc):
    resp = sheets_svc.spreadsheets().values().get(
        spreadsheetId=sheet_id, range=f"'{tab_name}'!A1:J1"
    ).execute()
    headers = [h.strip().lower() for h in (resp.get("values") or [SHEET_COLUMNS])[0]]
    col_map = {h: chr(ord("A") + i) for i, h in enumerate(headers) if i < 26}

    updates = []
    for key, val in (
        ("id", ep_id),
        ("status", "published"),
        ("privacy", privacy),
        ("youtube_url", yt_url),
        ("published_utc", pub_utc),
    ):
        if key in col_map:
            updates.append({
                "range": f"'{tab_name}'!{col_map[key]}{row_num}",
                "values": [[val]],
            })

    if updates:
        sheets_svc.spreadsheets().values().batchUpdate(
            spreadsheetId=sheet_id,
            body={"valueInputOption": "USER_ENTERED", "data": updates},
        ).execute()
        print(f"[SHEETS] Updated row {row_num} in '{tab_name}' -> published ({yt_url})", flush=True)


# =====================================================================
# STAGE 1: BEAT-BY-BEAT SYNCED SCRIPT GENERATOR (v3.0)
# =====================================================================
def _discover_gemini_models():
    try:
        base = "https" + "://generativelanguage.googleapis.com/v1beta/models"
        r = requests.get(f"{base}?key={GEMINI_API_KEY}", timeout=20)
        if r.status_code != 200:
            return []
        found = []
        for m in r.json().get("models", []):
            name = (m.get("name") or "").replace("models/", "")
            methods = m.get("supportedGenerationMethods") or []
            if "generateContent" in methods and "gemini" in name and "flash" in name:
                if "embedding" not in name and "vision" not in name and "tts" not in name:
                    found.append(name)
        return sorted(found, reverse=True)[:4]
    except Exception:
        return []


def _parse_json_response(raw_text):
    cleaned = raw_text.strip()
    if cleaned.startswith("```"):
        cleaned = re.sub(r"^```(?:json)?\s*", "", cleaned)
        cleaned = re.sub(r"\s*```$", "", cleaned)
    return json.loads(cleaned)


def normalize_chapter_beats(chapter):
    """Support BOTH v3.0 beat-synced scripts and legacy v2.0 chapter scripts."""
    if chapter.get("beats"):
        return [
            {
                "narration": str(b.get("narration", "")).strip(),
                "visual": b.get("visual") or {"mode": "ai", "prompt": chapter.get("title", "")},
            }
            for b in chapter["beats"]
            if str(b.get("narration", "")).strip()
        ]

    narration = clean_subtitle_display_text(chapter.get("narration", ""))
    visuals = chapter.get("visual_prompts") or []
    sentences = [s.strip() for s in re.split(r"(?<=[.!?])\s+", narration) if s.strip()]
    if not visuals:
        return [{"narration": narration, "visual": {"mode": "ai", "prompt": chapter.get("title", "")}}]

    n_vis = len(visuals)
    if len(sentences) < n_vis:
        expanded = []
        for idx, s in enumerate(sentences):
            if len(expanded) + (len(sentences) - idx) < n_vis and len(s) > 95 and "," in s:
                parts = [p.strip() for p in re.split(r"(?<=,|;|—)\s+", s) if p.strip()]
                mid = max(1, len(parts) // 2)
                expanded.append(" ".join(parts[:mid]))
                expanded.append(" ".join(parts[mid:]))
            else:
                expanded.append(s)
        sentences = expanded

    beats = []
    total_s = len(sentences)
    for i in range(n_vis):
        start = int(round(i * total_s / n_vis))
        end = int(round((i + 1) * total_s / n_vis))
        if end <= start and start < total_s:
            end = start + 1
        chunk = " ".join(sentences[start:end]).strip()
        if chunk:
            beats.append({"narration": chunk, "visual": visuals[i]})
    return beats


def _fetch_live_grounding_notes(title: str, franchise: str) -> str:
    """Zero-cost Wikipedia full Plot + Google News RSS grounding so Gemini writes real canon breakdowns, not box-office fluff."""
    import urllib.parse
    import xml.etree.ElementTree as ET
    from datetime import datetime as _dt, timezone as _tz

    today_str = _dt.now(_tz.utc).strftime("%B %d, %Y")
    notes = [f"TODAY'S DATE (UTC): {today_str}."]

    core_subject = re.split(
        r"\b(?:Ending|Explained|Hidden|Book Lore|Complete Lore|Lore|Canon|Breakdown|Deep Dive|vs\.?|&)\b",
        title,
        maxsplit=1,
        flags=re.IGNORECASE,
    )[0].strip(" :-|—–")

    # 1. Fetch FULL Wikipedia plain-text extract (Intro + Plot + Release/Extended) via MediaWiki Action API
    try:
        if core_subject:
            ws = requests.get(
                "https://en.wikipedia.org/w/api.php",
                headers=HTTP_HEADERS,
                params={"action": "opensearch", "search": core_subject, "limit": 3, "format": "json"},
                timeout=10,
            )
            hits = ws.json()[1] if (ws.status_code == 200 and len(ws.json()) > 1) else []
            for h_title in hits[:1]:
                ex_r = requests.get(
                    "https://en.wikipedia.org/w/api.php",
                    headers=HTTP_HEADERS,
                    params={
                        "action": "query",
                        "prop": "extracts",
                        "explaintext": 1,
                        "redirects": 1,
                        "titles": h_title,
                        "format": "json",
                    },
                    timeout=12,
                )
                if ex_r.status_code == 200:
                    pages = (ex_r.json().get("query") or {}).get("pages") or {}
                    full_txt = next((p.get("extract", "") for p in pages.values() if p.get("extract")), "")
                    if full_txt:
                        intro = full_txt.split("== ", 1)[0].strip()[:800]
                        plot_m = re.search(
                            r"==\s*(?:Plot|Premise|Synopsis|Story|Summary)\s*==\s*(.*?)(?:\n==\s*[^=]|\Z)",
                            full_txt,
                            flags=re.IGNORECASE | re.DOTALL,
                        )
                        if intro:
                            notes.append(f"VERIFIED WIKIPEDIA INTRO ({h_title}): {intro}")
                        if plot_m and plot_m.group(1).strip():
                            notes.append(f"VERIFIED WIKIPEDIA PLOT ({h_title}): {plot_m.group(1).strip()[:3200]}")
                        rel_m = re.search(
                            r"==\s*(?:Release|Home media|Extended|Post-credits|Future)\s*==\s*(.*?)(?:\n==\s*[^=]|\Z)",
                            full_txt,
                            flags=re.IGNORECASE | re.DOTALL,
                        )
                        if rel_m and rel_m.group(1).strip():
                            notes.append(f"VERIFIED RELEASE / EXTENDED CONTEXT: {rel_m.group(1).strip()[:900]}")
    except Exception as e:
        print(f"  [GROUNDING WARN] Wiki full-plot lookup skipped: {e}", flush=True)

    # 2. Fetch live Google News RSS targeting plot/ending/post-credits/lore (excluding box office & reviews)
    queries = [
        f'{core_subject or title} ending OR "post credits" OR "extended" -box-office -review',
        f'{core_subject or title} {franchise} canon OR lore OR cameo -box-office -review',
    ]
    seen_h, headlines = set(), []
    for q_raw in queries:
        try:
            q_clean = re.sub(r"[:|&—–]+", " ", q_raw).strip()
            rss_url = f"https://news.google.com/rss/search?q={urllib.parse.quote(q_clean)}&hl=en-US&gl=US&ceid=US:en"
            r = requests.get(rss_url, headers=HTTP_HEADERS, timeout=10)
            if r.status_code == 200 and r.text:
                root = ET.fromstring(r.text)
                for item in root.findall(".//item")[:5]:
                    ht = (item.findtext("title") or "").strip()
                    hp = (item.findtext("pubDate") or "").strip()[:16]
                    if ht and ht not in seen_h and not re.search(r"\b(box office|million|billion|rotten tomatoes|ranked|ranking|review)\b", ht, flags=re.IGNORECASE):
                        seen_h.add(ht)
                        headlines.append(f"- [{hp}] {ht}")
        except Exception as e:
            print(f"  [GROUNDING WARN] Live RSS skipped: {e}", flush=True)
    if headlines:
        notes.append("RECENT LORE & ENDING HEADLINES (use only for real scene/date verification; NEVER quote outlet names or box office):")
        notes.extend(headlines[:8])
    return "\n".join(notes)


def _sanitize_chapter_title(raw_title: str, ch_idx: int) -> str:
    """Strip leaked prompt template words (Call to Action, CTA, Cold Hook, Outro) from chapter cards & YT chapters."""
    t = str(raw_title or "").strip()
    t = re.sub(
        r"\s*(?:and|&|\+|\||:|-)\s*(?:channel\s+)?(?:call\s+to\s+action|cta|outro|subscribe(?:\s+cta)?)\b.*",
        "",
        t,
        flags=re.IGNORECASE,
    )
    t = re.sub(r"\b(?:channel\s+)?(?:call\s+to\s+action|cta)\b", "", t, flags=re.IGNORECASE)
    t = re.sub(r"\s{2,}", " ", t).strip(" -|:,&+")
    if not t or t.lower() in ("cold hook", "hook", "intro", "outro", "ending", "call to action"):
        defaults = {0: "The Opening Mystery", 4: "The Final Theory Payoff"}
        return defaults.get(ch_idx, f"Archive File 0{ch_idx + 1}")
    return t


def generate_episode_script(queue_item):
    if not GEMINI_API_KEY:
        raise RuntimeError("GEMINI_API_KEY is required to auto-script pending queue items.")

    use_comics = bool(queue_item.get("use_comics", True))
    visual_rule = (
        """4. BEAT-BY-BEAT HYBRID VISUAL SYNC (~45% REAL COMIC ART / ~55% 16:9 FLUX.2 AI):
   - EVERY beat pairs ONE spoken line (`narration`) with the EXACT `visual` depicting THAT specific line.
   - Example: when a beat mentions an escape pod crash-landing, THAT beat's visual MUST depict the smoking escape pod crash-landing.
   - Comic visual format: `{"mode": "comic", "comic_query": "Secret Wars 2015 Doctor Doom", "wiki_page": "Secret Wars (2015)", "label": "MARVEL COMICS • SECRET WARS (2015)", "fallback_prompt": "Detailed positive-only live-action FLUX prompt"}`.
   - Cinema AI visual format: `{"mode": "ai", "prompt": "Detailed positive-only IMAX live-action scene description (avoid violent verbs)"}`."""
        if use_comics
        else """4. BEAT-BY-BEAT HYBRID FILM-STILL & FLUX.2 VISUAL SYNC (~35% REAL FILM/SERIES STILLS / ~65% 16:9 FLUX.2 AI):
   - EVERY beat pairs ONE spoken line (`narration`) with the EXACT `visual` depicting THAT specific line.
   - Use real film/series stills (fetched from the franchise's Fandom Wiki) for key named characters, iconic locations, or artifacts:
     `{"mode": "comic", "comic_query": "Paul Atreides Dune", "wiki_page": "Paul Atreides", "label": "FRANCHISE ARCHIVE • PAUL ATREIDES", "fallback_prompt": "Detailed positive-only IMAX live-action FLUX prompt"}`.
   - Use Cinema AI for dramatic wide vistas, lore flashbacks, and theory payoffs:
     `{"mode": "ai", "prompt": "Detailed positive-only IMAX live-action scene description (avoid violent verbs)"}`."""
    )

    prompt = f"""You are the head documentary writer for '{CHANNEL_NAME}' creating an 8.5-to-9.5 minute episode of '{SERIES_NAME}' titled:
"{queue_item['title']}"
Franchise / Universe: {queue_item.get('franchise', 'Cinema & Sci-Fi')}
Core Angle & Canon Notes: {queue_item.get('angle', 'Explore the deepest canon lore and build a sharp theory payoff.')}
{_fetch_live_grounding_notes(queue_item.get('title', ''), queue_item.get('franchise', ''))}

RULES (STRICT):
1. 70/30 LORE-TO-THEORY FORMULA:
   - Chapters 0-3 (70%): Deep, searchable comic/book/film canon lore answering what fans are actively searching for.
   - Chapter 4 (30%): A sharp theory payoff + topic-specific comment-bait question + tight subscribe CTA to '{SERIES_NAME}' on {CHANNEL_NAME} (say 'daily deep dives', NEVER 'every single week').
   - STRICT FACTUAL ACCURACY & REAL-DATE TENSE: Check TODAY'S DATE above! Refer to upcoming dates in future tense and past releases in present/past tense. NEVER fabricate fake dollar amounts, fake extra runtimes (e.g. '72 minutes of post-credits'), fake interactive features, fake post-credits scenes, or fake comic issue plots. Cite ONLY real verified movie/comic facts and explicitly frame unconfirmed ideas as theories.
   - ZERO TRADE-NEWS OR BOX-OFFICE FILLER (CRITICAL): NEVER mention box office totals ($500M, records, tickets), Rotten Tomatoes, Screen Rant, Comic Book Resources, IGN, Variety, director/screenwriter praise, or celebrity interviews/reviews. Stay 100% inside the story, actual on-screen scenes, verified post-credits details, and deep comic/book canon.
   - MANDATORY 40%+ REAL VISUAL MIX & ZERO AI CELEBRITIES: Tag AT LEAST 16-20 beats (roughly 40%-45% of all beats, including Beat 2 and every beat referencing real unmasked actors or famous comic issues) with `"mode": "comic"` using clean searchable `comic_query` strings (exact film title or exact comic title + `#issue`). NEVER write AI prompts depicting real unmasked actors (e.g., Zendaya, Andrew Garfield, Mark Ruffalo, Florence Pugh) or movie/TV screens—use real stills for actors and pure masked/environmental cinema frames for AI beats.
   - CLEAN DOCUMENTARY CHAPTER TITLES: Every chapter `title` MUST be an atmospheric in-universe heading (3-6 words, e.g. 'The Sanctum Warning'). NEVER put 'Cold Hook', 'Call to Action', 'CTA', 'Outro', or 'Subscribe' in any chapter title.
2. HIGH-RETENTION OPENING HOOK + FAST VISUAL PACING (42-48 TOTAL BEATS):
   - Chapter 0 (Cold Hook, 8-9 SHORT punchy beats, 14-20 words per beat so visuals cut every 4-5 seconds!):
     * Beat 1 MUST deliver an unforgettable visual + jaw-dropping claim in the very first 3 seconds.
     * ZERO CHANNEL INTRO IN CHAPTER 0: NEVER say 'Welcome back to F.A.N. Vault', 'Welcome to Fans Assemble Network', or any greeting anywhere in the first 45 seconds (all of Chapter 0). Stay 100% inside the story hook and save channel branding for Chapter 4.
     * Stack 4 hook layers: Bold Claim + Specific Number + Verifiable Canon Proof + Clear Mystery Payoff promise.
   - Chapters 1-4 (10-12 beats per chapter, 26-36 words per beat so visuals cut every 6-9 seconds, total ~1,350-1,500 words so video exceeds 8:30):
     * Every chapter closes the previous chapter's question while immediately opening a deeper mystery.
3. NATURAL SPOKEN ENGLISH:
   - Write fluid, natural spoken documentary English suited for voiceover narration. NEVER invent clumsy compound or made-up words (e.g. never "out-psychological-ing"); use crisp, real English verbs and phrasing.
   - STRICT FRANCHISE PURITY: Stay 100% inside the episode's franchise canon—never leak terminology from other universes (e.g. never mention "Earth 616" in a non-Marvel episode). When Marvel universes are mentioned, write them with a SPACE ("Earth 616", never "Earth-616").
   - MATCH NATIVE VISUAL MEDIUM: Write AI prompts in each franchise's native look (never write "live-action" for animated worlds like Spider-Verse, One Piece, Demon Slayer, Avatar: The Last Airbender, Minecraft, or Nintendo).
   - Refer to the series as "F.A.N. Vault" (never say "TVA Files" or "Dossier").
   - STRICT ZERO-TEXT VISUAL RULE: NEVER put signs, movie posters, title cards, screens, subscribe buttons, newspapers, books, runes, or readable words inside any AI `prompt`—especially in Chapter 4 closing beats! Describe pure characters, silhouettes, and landscapes only.
   - STRICT CHARACTER & SINGLE-FRAME VISUAL RULE: On every AI beat featuring a hero/villain, ALWAYS name the exact canonical character and signature costume (e.g. 'Spider-Man in his crimson-and-blue webbed suit', 'Doctor Doom in his silver mask and emerald cloak')—NEVER write vague terms like 'armored figure', 'masked vigilante', 'video editing room', or 'split-screen'. Every prompt MUST describe ONE single unified full-bleed 16:9 shot.
{visual_rule}
5. Output a punchy 2-to-4 word ALL-CAPS `thumbnail_text` and one ultra-dramatic `thumbnail_prompt` (main subject on the right, moody negative space on the left for bold display typography).

Return STRICT JSON:
{{
  "id": "{queue_item['id']}",
  "title": "{queue_item['title']}",
  "thumbnail_text": "{queue_item.get('thumbnail_text') or '2-4 ALL-CAPS WORDS'}",
  "thumbnail_prompt": "Ultra-dramatic wide hero shot with subject on right and dark moody space on left",
  "description": "3-sentence SEO curiosity summary",
    "pinned_comment": "1-sentence A-vs-B debate question to spark early comments",
  "tags": ["tag1", "tag2", "tag3", "tag4", "tag5", "tag6", "tag7", "tag8"],
  "hashtags": ["#Tag1", "#Tag2", "#Tag3", "#Tag4"],
  "chapters": [
    {{
      "id": "ch00_hook",
      "title": "Short Chapter Title",
      "beats": [
        {{
          "narration": "One punchy hook sentence matching the exact image.",
          "visual": {{"mode": "ai", "prompt": "Detailed visual scene matching this exact sentence and franchise native style"}}
        }}
      ]
    }}
  ]
}}"""

    candidates = list(GEMINI_MODELS)
    tried = set()
    last_err = None
    api_base = "https" + "://generativelanguage.googleapis.com/v1beta/models"

    for pass_num in range(2):
        for model in candidates:
            if model in tried or model.startswith("gemini-omni-"):
                continue
            tried.add(model)
            url = f"{api_base}/{model}:generateContent?key={GEMINI_API_KEY}"
            payload = {
                "contents": [{"parts": [{"text": prompt}]}],
                "generationConfig": {"temperature": 0.7, "responseMimeType": "application/json"},
            }
            for _gen_try in range(2):
                raw_text = ""
                try:
                    for _try in range(3):
                        r = requests.post(url, json=payload, timeout=120)
                        if r.status_code != 503:
                            break
                        if _try < 2:
                            time.sleep(5 * (_try + 1))
                    if r.status_code != 200:
                        last_err = f"{model} HTTP {r.status_code}: {r.text[:250]}"
                        print(f"[SCRIPT WARN] {last_err}", flush=True)
                        break
                    raw_text = r.json()["candidates"][0]["content"]["parts"][0]["text"]
                    try:
                        ep_data = _parse_json_response(raw_text)
                    except Exception:
                        import re as _re
                        repaired = _re.sub(r",(\s*[}\]])", r"\1", raw_text)
                        ep_data = _parse_json_response(repaired)
                    if len(ep_data.get("chapters", [])) >= 4:
                        global _ACTIVE_PINNED_COMMENT
                        _ACTIVE_PINNED_COMMENT = str(ep_data.get("pinned_comment", "")).strip()
                        for _ci, _ch in enumerate(ep_data.get("chapters") or []):
                            _ch["title"] = _sanitize_chapter_title(_ch.get("title", ""), _ci)
                        print(f"[SCRIPT OK] Generated beat-synced script via {model}", flush=True)
                        return ep_data
                    last_err = f"{model}: fewer than 4 chapters returned"
                    print(f"[SCRIPT WARN] {last_err}", flush=True)
                except Exception as e:
                    snippet = ""
                    if hasattr(e, "pos") and raw_text:
                        snippet = f" | near: {raw_text[max(0, e.pos-40):e.pos+40]!r}"
                    last_err = f"{model}: {e}{snippet}"
                    print(f"[SCRIPT WARN] {last_err}", flush=True)
                    if _gen_try == 0:
                        print(f"[SCRIPT] Retrying {model} once after parse/runtime error...", flush=True)
                        time.sleep(2)

        if pass_num == 0:
            discovered = _discover_gemini_models()
            if discovered:
                print(f"[SCRIPT] Auto-discovered Gemini models: {discovered}", flush=True)
                candidates.extend(discovered)

    raise RuntimeError(f"All Gemini models failed: {last_err}")


# =====================================================================
# STAGE 2: BEAT-BY-BEAT GOOGLE CLOUD TTS (CHIRP 3: HD)
# =====================================================================
_TTS_TOKEN_CACHE = {"headers": None, "params": None, "ts": 0.0}


def _get_tts_auth_headers():
    now = time.time()
    if _TTS_TOKEN_CACHE["headers"] is not None and (now - _TTS_TOKEN_CACHE["ts"]) < 2400:
        return _TTS_TOKEN_CACHE["headers"], _TTS_TOKEN_CACHE["params"]

    sa_raw = os.getenv("GCP_SA_JSON", "").strip()
    if sa_raw:
        from google.oauth2 import service_account
        from google.auth.transport.requests import Request as GoogleAuthRequest

        cloud_scope = "https" + "://www.googleapis.com/auth/cloud-platform"
        creds = service_account.Credentials.from_service_account_info(
            json.loads(sa_raw), scopes=[cloud_scope]
        )
        creds.refresh(GoogleAuthRequest())
        hdrs = {"Authorization": f"Bearer {creds.token}"}
        _TTS_TOKEN_CACHE.update({"headers": hdrs, "params": {}, "ts": now})
        return hdrs, {}

    api_key = os.getenv("GCP_TTS_API_KEY", "").strip()
    if api_key:
        _TTS_TOKEN_CACHE.update({"headers": {}, "params": {"key": api_key}, "ts": now})
        return {}, {"key": api_key}

    raise RuntimeError("Set GCP_SA_JSON or GCP_TTS_API_KEY secret for Google Cloud TTS.")


def synthesize_beat_audio(beat_tag, narration_text, work_dir, out_wav, pad_sec=0.18):
    headers, params = _get_tts_auth_headers()
    url = "https" + "://texttospeech.googleapis.com/v1/text:synthesize"
    spoken = sanitize_tts_text(narration_text)
    if not spoken:
        raise RuntimeError(f"Empty beat narration for {beat_tag}")

    payload = {
        "input": {"text": spoken},
        "voice": {"languageCode": TTS_LANGUAGE, "name": TTS_VOICE_NAME},
        "audioConfig": {
            "audioEncoding": "LINEAR16",
            "sampleRateHertz": 24000,
            "speakingRate": TTS_SPEAKING_RATE,
        },
    }
    r = requests.post(url, headers=headers, params=params, json=payload, timeout=60)
    if r.status_code != 200:
        raise RuntimeError(f"TTS failed ({r.status_code}) on {beat_tag}: {r.text[:300]}")
    audio_b64 = r.json().get("audioContent")
    if not audio_b64:
        raise RuntimeError(f"TTS returned empty audioContent for {beat_tag}")

    raw_p = work_dir / f"{beat_tag}_raw.wav"
    raw_p.write_bytes(base64.b64decode(audio_b64))

    run_cmd([
        "ffmpeg", "-y", "-i", str(raw_p),
        "-af", f"silenceremove=start_periods=1:start_silence=0.05:start_threshold=-45dB,apad=pad_dur={pad_sec:.2f}",
        "-ar", "48000", "-ac", "2", "-c:a", "pcm_s16le", str(out_wav),
    ], label=f"norm beat {beat_tag}")
    return probe_duration(out_wav)


# =====================================================================
# STAGE 2B: MOVIE-LIKE SUBTITLE BUILDER (CLEAN CINEMA .ASS + .SRT)
# =====================================================================
def _fmt_ass_time(sec):
    sec = max(0.0, float(sec))
    h = int(sec // 3600)
    m = int((sec % 3600) // 60)
    s = int(sec % 60)
    cs = int(round((sec - math.floor(sec)) * 100))
    if cs >= 100:
        cs = 0
        s += 1
    return f"{h}:{m:02d}:{s:02d}.{cs:02d}"


def _fmt_srt_time(sec):
    sec = max(0.0, float(sec))
    h = int(sec // 3600)
    m = int((sec % 3600) // 60)
    s = int(sec % 60)
    ms = int(round((sec - math.floor(sec)) * 1000))
    if ms >= 1000:
        ms = 0
        s += 1
    return f"{h:02d}:{m:02d}:{s:02d},{ms:03d}"


def _wrap_cinema_lines(text, max_chars=46):
    words = text.split()
    if len(text) <= max_chars:
        return [text]
    if len(text) <= max_chars * 2 + 4:
        best_idx, best_diff = 1, 999
        for i in range(1, len(words)):
            l1 = " ".join(words[:i])
            l2 = " ".join(words[i:])
            if len(l1) <= max_chars + 4 and len(l2) <= max_chars + 4:
                diff = abs(len(l1) - len(l2))
                if diff < best_diff:
                    best_diff, best_idx = diff, i
        return [" ".join(words[:best_idx]), " ".join(words[best_idx:])]
    lines, cur = [], ""
    for w in words:
        if len(f"{cur} {w}".strip()) > max_chars and cur:
            lines.append(cur)
            cur = w
        else:
            cur = f"{cur} {w}".strip()
    if cur:
        lines.append(cur)
    return lines


def build_movie_subtitle_cues(beat_records):
    cues = []
    for start_s, end_s, raw_text in beat_records:
        text = clean_subtitle_display_text(raw_text)
        if not text:
            continue
        dur = max(0.4, end_s - start_s)

        sentences = [s.strip() for s in re.split(r"(?<=[.!?])\s+", text) if s.strip()]
        chunks = []
        for sent in sentences:
            if len(sent) <= 86:
                chunks.append(sent)
            else:
                sub = [p.strip() for p in re.split(r"(?<=,|;|—)\s+", sent) if p.strip()]
                buf = ""
                for p in sub:
                    if len(f"{buf} {p}".strip()) <= 86:
                        buf = f"{buf} {p}".strip()
                    else:
                        if buf:
                            chunks.append(buf)
                        buf = p
                if buf:
                    chunks.append(buf)

        final_chunks = []
        for c in chunks:
            if len(c) <= 90:
                final_chunks.append(c)
            else:
                words = c.split()
                mid = len(words) // 2
                final_chunks.append(" ".join(words[:mid]))
                final_chunks.append(" ".join(words[mid:]))

        total_weight = sum(max(8, len(c)) for c in final_chunks)
        cur_t = start_s
        for idx, c in enumerate(final_chunks):
            w_ratio = max(8, len(c)) / max(1, total_weight)
            c_dur = dur * w_ratio
            c_end = end_s if idx == len(final_chunks) - 1 else min(end_s, cur_t + c_dur)
            lines = _wrap_cinema_lines(c, max_chars=46)[:2]
            cues.append((cur_t, max(cur_t + 0.35, c_end - 0.04), lines))
            cur_t = c_end
    return cues


def write_movie_subtitles(beat_records, ass_path, srt_path):
    cues = build_movie_subtitle_cues(beat_records)
    sub_font = "Roboto" if os.path.exists("/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Medium.ttf") else "DejaVu Sans"
    ass_header = f"""[Script Info]
Title: {SERIES_NAME} Subtitles
ScriptType: v4.00+
PlayResX: {WIDTH}
PlayResY: {HEIGHT}
WrapStyle: 2
ScaledBorderAndShadow: yes

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: Cinema,{sub_font},44,&H00FFFFFF,&H00FFFFFF,&H00080A10,&H88000000,0,0,0,0,100,100,0.4,0,1,2.4,2.2,2,110,110,48,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    ass_lines = [ass_header]
    srt_lines = []
    for idx, (st, en, lines) in enumerate(cues, 1):
        ass_txt = r"\N".join(ln.replace("{", "").replace("}", "") for ln in lines)
        ass_lines.append(f"Dialogue: 0,{_fmt_ass_time(st)},{_fmt_ass_time(en)},Cinema,,0,0,0,,{ass_txt}\n")
        srt_lines.append(f"{idx}\n{_fmt_srt_time(st)} --> {_fmt_srt_time(en)}\n" + "\n".join(lines) + "\n\n")

    ass_path.write_text("".join(ass_lines), encoding="utf-8")
    srt_path.write_text("".join(srt_lines), encoding="utf-8")
    print(f"[SUBTITLES] Wrote {len(cues)} movie-style cues ({sub_font}) -> {ass_path.name}", flush=True)


# =====================================================================
# STAGE 3A: REAL COMIC ART FETCHER + 16:9 COMPOSITOR
# =====================================================================
def _download_valid_image(url, min_dim=380):
    try:
        r = requests.get(url, headers=HTTP_HEADERS, timeout=20)
        if r.status_code != 200 or len(r.content) < 12000:
            return None
        img = Image.open(io.BytesIO(r.content)).convert("RGB")
        if min(img.width, img.height) < min_dim:
            return None
        return img
    except Exception:
        return None


def _fetch_from_comicvine(query, used_urls):
    if not COMICVINE_API_KEY or not query:
        return None, ""
    try:
        url = "https" + "://comicvine.gamespot.com/api/search/"
        r = requests.get(
            url,
            headers=HTTP_HEADERS,
            params={
                "api_key": COMICVINE_API_KEY,
                "format": "json",
                "query": query,
                "resources": "character,issue,story_arc,volume",
                "limit": 12,
            },
            timeout=20,
        )
        if r.status_code != 200:
            return None, ""

        q_low = query.strip().lower()
        noise = {
            "comic", "comics", "panel", "art", "artwork", "cover", "image",
            "marvel", "dc", "issue", "the", "of", "and", "in", "a", "an",
            "reboot", "origin", "origins", "explained", "mcu", "dcu",
        }
        raw_tokens = re.findall(r"[a-z0-9'-]+", q_low)
        core_tokens = [t.strip("-'") for t in raw_tokens if len(t.strip("-'")) >= 2 and t.strip("-'") not in noise]
        if not core_tokens:
            core_tokens = [t.strip("-'") for t in raw_tokens if t.strip("-'")]
        clean_q = " ".join(core_tokens)
        wants_issue = bool(
            re.search(
                r"#\d+|\b(?:issue|vol|volume|event|saga|wars|crisis|house of|age of|days of|secret|incursion|battleworld|genesis|protocol)\b",
                q_low,
            )
        )

        scored = []
        for idx, item in enumerate(r.json().get("results") or []):
            res_type = (item.get("resource_type") or "").strip().lower()
            name = (item.get("name") or "").strip().lower()
            vol_name = ((item.get("volume") or {}).get("name") or "").strip().lower()
            aliases_raw = item.get("aliases") or ""
            alias_lines = [a.strip().lower() for a in str(aliases_raw).splitlines() if a.strip()]
            title_blob = f"{name} {vol_name}".strip()
            title_tokens = set(re.findall(r"[a-z0-9'-]+", title_blob))

            score = 0
            if clean_q and (name == clean_q or vol_name == clean_q):
                score += 110
            elif clean_q and clean_q in alias_lines:
                score += 95
            elif name and len(name) >= 4 and re.search(r"\b" + re.escape(name) + r"\b", q_low):
                score += 90 if res_type == "character" else 60
            elif any(len(a) >= 4 and re.search(r"\b" + re.escape(a) + r"\b", q_low) for a in alias_lines):
                score += 80
            elif clean_q and (clean_q in name or clean_q in vol_name):
                score += 65

            matched = sum(1 for t in core_tokens if t in title_tokens)
            if core_tokens and matched == len(core_tokens):
                score += 45
            elif matched > 0:
                score += 18 * matched

            if matched > 0 or score >= 60:
                if not wants_issue and res_type == "character":
                    score += 25
                elif wants_issue and res_type in ("story_arc", "issue", "volume"):
                    score += 20

            req_iss_m = re.search(r"(?:#|issue\s+)(\d{1,4})\b", q_low)
            item_iss = str(item.get("issue_number") or "").strip()
            if req_iss_m and res_type == "issue":
                if item_iss == req_iss_m.group(1):
                    score += 85
                elif item_iss:
                    score -= 45
            if any(k in title_blob for k in ("action figure", "toy", "funko", "lego", "mattel", "statue", "merchandise")):
                score -= 200
            if score >= 36:
                scored.append((score, 1 if res_type == "character" else 0, -idx, item))

        scored.sort(key=lambda x: (x[0], x[1], x[2]), reverse=True)
        bad_img_tokens = ("question_mark", "blank", "default", "no_image", "action_figure", "action-figure", "toy", "mattel", "hasbro", "funko", "lego", "statue", "bust", "blister", "figurine", "merch", "cosplay", "replica")
        for _, _, _, item in scored:
            img_obj = item.get("image") or {}
            img_url = img_obj.get("super_url") or img_obj.get("original_url") or img_obj.get("medium_url") or ""
            if not img_url or any(b in img_url.lower() for b in bad_img_tokens) or img_url in used_urls:
                continue
            img = _download_valid_image(img_url)
            if img is not None:
                used_urls.add(img_url)
                vol_name = (item.get("volume") or {}).get("name") or item.get("name") or ""
                iss_num = item.get("issue_number")
                credit = f"{vol_name} #{iss_num}" if (vol_name and iss_num) else vol_name
                return img, credit
    except Exception as e:
        print(f"  [COMICVINE WARN] {query}: {e}", flush=True)
    return None, ""


def _fetch_from_fandom_wiki(wiki_base, query, wiki_page, used_urls):
    api_url = "https" + f"://{wiki_base}/api.php"
    try:
        titles = []
        if wiki_page:
            titles.append(wiki_page)
        if query:
            r_s = requests.get(
                api_url,
                headers=HTTP_HEADERS,
                params={"action": "query", "list": "search", "srsearch": query, "srlimit": 4, "format": "json"},
                timeout=15,
            )
            if r_s.status_code == 200:
                for hit in (r_s.json().get("query", {}).get("search") or []):
                    t = hit.get("title")
                    if t and t not in titles:
                        titles.append(t)

        for title in titles[:4]:
            r_p = requests.get(
                api_url,
                headers=HTTP_HEADERS,
                params={
                    "action": "query",
                    "titles": title,
                    "prop": "pageimages",
                    "piprop": "original|thumbnail",
                    "pithumbsize": 1200,
                    "redirects": 1,
                    "format": "json",
                },
                timeout=15,
            )
            if r_p.status_code != 200:
                continue
            for pg in (r_p.json().get("query", {}).get("pages") or {}).values():
                img_url = (pg.get("original") or {}).get("source") or (pg.get("thumbnail") or {}).get("source") or ""
                _wiki_bad = ("toy", "figure", "mattel", "hasbro", "funko", "lego", "statue", "merch", "blister", "packaging", "cosplay", "logo", "wordmark", "sketch", "drawing", "book_cover", "encyclopedia", "miniseries", "1984", "lynch", "map", "diagram", "crest", "sigil", "emblem", "flag")
                if not img_url or img_url.lower().endswith((".svg", ".gif")) or img_url in used_urls or any(b in f"{title} {img_url}".lower() for b in _wiki_bad):
                    continue
                img = _download_valid_image(img_url)
                if img is not None:
                    used_urls.add(img_url)
                    return img, title
    except Exception as e:
        print(f"  [WIKI WARN] {wiki_base} ({query}): {e}", flush=True)
    return None, ""


def compose_comic_showcase_frame(comic_img, label_text, out_jpg):
    ratio = comic_img.width / max(1, comic_img.height)
    if ratio >= 1.55:
        bg = comic_img.copy()
        new_h = int(bg.width / (WIDTH / HEIGHT))
        if new_h <= bg.height:
            top = (bg.height - new_h) // 2
            bg = bg.crop((0, top, bg.width, top + new_h))
        else:
            new_w = int(bg.height * (WIDTH / HEIGHT))
            left = (bg.width - new_w) // 2
            bg = bg.crop((left, 0, left + new_w, bg.height))
        canvas = bg.resize((WIDTH, HEIGHT), Image.Resampling.LANCZOS).convert("RGBA")
    else:
        bg_w = max(WIDTH, int(HEIGHT * ratio))
        bg_h = max(HEIGHT, int(WIDTH / max(0.1, ratio)))
        bg = comic_img.resize((bg_w, bg_h), Image.Resampling.LANCZOS)
        left, top = (bg.width - WIDTH) // 2, (bg.height - HEIGHT) // 2
        bg = bg.crop((left, top, left + WIDTH, top + HEIGHT)).filter(ImageFilter.GaussianBlur(radius=28))
        canvas = Image.alpha_composite(bg.convert("RGBA"), Image.new("RGBA", (WIDTH, HEIGHT), (8, 10, 16, 160)))

        scale = min((WIDTH * 0.80) / comic_img.width, (HEIGHT * 0.78) / comic_img.height)
        fg_w, fg_h = int(comic_img.width * scale), int(comic_img.height * scale)
        fg = comic_img.resize((fg_w, fg_h), Image.Resampling.LANCZOS).convert("RGBA")
        px, py = (WIDTH - fg_w) // 2, (HEIGHT - fg_h) // 2 - 42

        shadow = Image.new("RGBA", (WIDTH, HEIGHT), (0, 0, 0, 0))
        ImageDraw.Draw(shadow).rectangle([(px - 10, py + 12), (px + fg_w + 18, py + fg_h + 26)], fill=(0, 0, 0, 180))
        canvas = Image.alpha_composite(canvas, shadow.filter(ImageFilter.GaussianBlur(radius=22)))

        border = Image.new("RGBA", (fg_w + 10, fg_h + 10), (242, 236, 220, 255))
        canvas.paste(border, (px - 5, py - 5), border)
        canvas.paste(fg, (px, py), fg)

    if label_text:
        badge_layer = Image.new("RGBA", (WIDTH, HEIGHT), (0, 0, 0, 0))
        bdraw = ImageDraw.Draw(badge_layer)
        f_badge = _find_font(24, style="bold")
        clean_lbl = str(label_text).strip().upper()[:56]
        bbox = bdraw.textbbox((0, 0), clean_lbl, font=f_badge)
        tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
        bx, by = 52, 44
        bdraw.rounded_rectangle(
            [(bx, by), (bx + tw + 40, by + th + 24)],
            radius=6, fill=(14, 16, 24, 215), outline=(255, 168, 38, 230), width=2,
        )
        bdraw.rectangle([(bx, by + 5), (bx + 7, by + th + 19)], fill=(255, 140, 26, 255))
        bdraw.text((bx + 22, by + 10), clean_lbl, font=f_badge, fill=(248, 246, 240, 255))
        canvas = Image.alpha_composite(canvas, badge_layer)

    out_jpg.parent.mkdir(parents=True, exist_ok=True)
    canvas.convert("RGB").save(out_jpg, "JPEG", quality=93, optimize=True)


def resolve_wiki_base(franchise_str):
    low = (franchise_str or "").lower()
    if any(k in low for k in ("dc", "batman", "superman", "gotham")):
        return "dc.fandom.com"
    if "star wars" in low:
        return "starwars.fandom.com"
    if "dune" in low:
        return "dune.fandom.com"
    return "marvel.fandom.com"


# =====================================================================
# STAGE 3B: 2ND CLOUDFLARE FLUX.2 VISUALS (HARDENED SAFETY SANITIZER)
# =====================================================================
def _sanitize_flagged_prompt(prompt):
    replacements = [
        (r"\bTony Stark\b", "sci-fi engineer in crimson-and-gold futuristic suit"),
        (r"\bIron Man\b", "crimson-and-gold mechanical exo-suit"),
        (r"\bReed Richards\b", "brilliant scientist in a sky-blue futuristic suit"),
        (r"\bSpider-Man\b", "agile masked crimson-and-blue acrobat"),
        (r"\bWolverine\b", "rugged warrior in yellow-and-black tactical suit"),
        (r"\bGod Emperor Doom\b", "silver-masked monarch in white and emerald royal cloak"),
        (r"\bDoctor Doom\b", "silver-masked figure in dark-emerald hooded cloak"),
        (r"\bLoki\b", "horned emerald-cloaked cosmic guardian"),
        (r"\bThor\b", "armored Norse storm guardian holding a glowing hammer"),
        (r"\bRed Hulks?\b", "colossal crimson-skinned titan"),
        (r"\bface-off\b", "dramatic meeting"),
        (r"\bbattle-worn\b", "dusty"),
        (r"\bexposed\b", "glowing"),
        (r"\bviolently\b", "dramatically"),
        (r"\bexplosions?\b", "golden energy waves"),
        (r"\bwarlord\b", "chieftain"),
        (r"\bbarbarian\b", "ancient tribal"),
        (r"\bblood\w*\b", "crimson dust"),
        (r"\bkill\w*\b", "defeat"),
        (r"\bdead\b", "ancient"),
        (r"\bPeter Parker\b", "lean young man in casual jacket"),
        (r"\bPunisher\b|\bFrank Castle\b", "grim vigilante in dark trench coat and armored vest"),
        (r"\bHulk\b|\bBruce Banner\b", "colossal green-skinned giant"),
        (r"\bDoctor Strange\b", "mystic sorcerer in crimson cloak and navy tunic"),
        (r"\bWong\b", "sorcerer in burgundy-and-navy temple robes"),
        (r"\bCaptain Marvel\b|\bCarol Danvers\b", "luminous cosmic warrior in red-blue-and-gold flight suit"),
        (r"\bJean Grey\b", "red-haired telepath surrounded by fiery golden aura"),
        (r"\bScorpion\b|\bMac Gargan\b", "emerald-armored mercenary with mechanical tail"),
        (r"\bBatman\b|\bBruce Wayne\b", "caped dark-armored detective in shadowed alley"),
        (r"\bSuperman\b|\bClark Kent\b", "heroic figure in bright royal-blue suit and crimson cape"),
        (r"\bGodzilla\b", "colossal prehistoric reptilian titan with glowing dorsal spines"),
        (r"\bSpaceGodzilla\b", "colossal cosmic crystalline reptilian titan with jagged purple shoulder crystals"),
        (r"\bKing Kong\b|\bKong\b", "colossal scarred giant ape titan"),
        (r"\bHarry Potter\b", "young wizard with round glasses and dark cloak holding glowing wand"),
        (r"\bVoldemort\b", "pale dark-robed sorcerer gripping an ivory wand"),
        (r"\bDarth Vader\b", "tall black-armored sci-fi commander in flowing obsidian cape"),
        (r"\bMarvel\b|\bMCU\b|\bAvengers\b|\bOscorp\b|\bStark\b", "cinematic"),
        (r"\bshot\b|\bshooting\b|\bshoot\b|\bgun\w*\b|\brifle\w*\b|\bweapon\w*\b", "dramatic action"),
    ]
    cleaned = prompt
    for pat, rep in replacements:
        cleaned = re.sub(pat, rep, cleaned, flags=re.IGNORECASE)
    return cleaned


# === FLUX_NO_TEXT_SANITIZER & CHARACTER_BIBLE_V1 ===
_CHAR_BIBLE_CACHE = None
_ACTIVE_EPISODE_CONTEXT = ""
_ACTIVE_PINNED_COMMENT = ""
_PUBLISH_AT_ET = os.getenv("PUBLISH_AT_ET", "").strip()

_UNIVERSE_SCAN_ORDER = [
    "spider_verse", "atla", "avatar_pandora", "harry_potter", "monsterverse",
    "dune", "dcu", "star_wars", "lotr", "minecraft", "nintendo",
    "one_piece", "demon_slayer", "sonic", "stranger_things", "westeros",
    "wednesday", "mcu",
]


def _load_character_bible():
    global _CHAR_BIBLE_CACHE
    if _CHAR_BIBLE_CACHE is None:
        bible_path = Path(__file__).resolve().parent / "character_bible.json"
        if bible_path.exists():
            try:
                _CHAR_BIBLE_CACHE = json.loads(bible_path.read_text(encoding="utf-8"))
            except Exception as e:
                print(f"[BIBLE WARN] Failed to load character_bible.json: {e}", flush=True)
                _CHAR_BIBLE_CACHE = {}
        else:
            _CHAR_BIBLE_CACHE = {}
    return _CHAR_BIBLE_CACHE


def _detect_bible_universe(context_text: str):
    bible = _load_character_bible()
    low = (context_text or "").lower().replace("_", " ").replace("-", " ")
    for key in _UNIVERSE_SCAN_ORDER:
        udata = bible.get(key)
        if not udata:
            continue
        for alias in udata.get("aliases", []):
            norm_alias = alias.lower().replace("_", " ").replace("-", " ")
            if re.search(r"\b" + re.escape(norm_alias) + r"\b", low):
                return key
    return None


def _compute_next_publish_at_utc(hhmm_et: str, min_lead_minutes: int = 3, late_grace_minutes: int = 90) -> str:
    from datetime import datetime, timedelta, timezone
    from zoneinfo import ZoneInfo

    hh, mm = [int(x) for x in hhmm_et.strip().split(":")[:2]]
    ny = ZoneInfo("America/New_York")
    now_et = datetime.now(timezone.utc).astimezone(ny)
    cand = now_et.replace(hour=hh, minute=mm, second=0, microsecond=0)
    if cand >= now_et + timedelta(minutes=min_lead_minutes):
        return cand.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    # If finishing right at or up to 90 min past today's slot, publish immediately instead of skipping to tomorrow
    if now_et <= cand + timedelta(minutes=late_grace_minutes):
        return ""
    cand += timedelta(days=1)
    return cand.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def enrich_flux_prompt_with_bible(raw_prompt: str, out_jpg="") -> tuple:
    bible = _load_character_bible()
    ctx = f"{_ACTIVE_EPISODE_CONTEXT} {out_jpg} {raw_prompt}"
    ukey = _detect_bible_universe(ctx)
    udata = bible.get(ukey, {}) if ukey else {}

    matched_visuals = []
    used_chars = set()
    used_groups = set()
    used_spans = []
    low_p = (raw_prompt or "").lower()

    def _scan_pool(pool):
        items = []
        for ck, cdata in pool.items():
            grp = cdata.get("group") or ck
            for trig in cdata.get("triggers", []):
                items.append((trig, ck, grp, cdata["visual"]))
        items.sort(key=lambda x: (1 if x[1] != "peter parker" else 0, len(x[0])), reverse=True)
        for trig, ck, grp, vis in items:
            if ck in used_chars or grp in used_groups or len(matched_visuals) >= 2:
                continue
            m = re.search(r"\b" + re.escape(trig.lower()) + r"\b", low_p)
            if m:
                span = m.span()
                if any(not (span[1] <= s[0] or span[0] >= s[1]) for s in used_spans):
                    continue
                used_chars.add(ck)
                used_groups.add(grp)
                used_spans.append(span)
                matched_visuals.append(f"{ck.title()} ({vis})")

    if udata:
        _scan_pool(udata.get("characters", {}))
    elif not matched_visuals:
        # Only scan fallback universes when the episode universe itself is unmapped
        for k in _UNIVERSE_SCAN_ORDER:
            if k != ukey and k in bible:
                _scan_pool(bible[k].get("characters", {}))

    style_lock = udata.get("style_lock") or (
        "IMAX 16:9 theatrical live-action cinema still, 35mm film grain, dramatic volumetric lighting, ultra-detailed textures"
    )
    guardrails = udata.get("guardrails") or ""
    return ukey, style_lock, guardrails, matched_visuals


def sanitize_flux_visual_prompt(prompt: str) -> str:
    if not prompt:
        return "Dramatic widescreen cinematic scene, atmospheric volumetric lighting"
    p = enforce_fan_vault_branding(prompt)
    p = re.sub(
        r"\b(?:f\.?a\.?n\.?\s*vault|fans\s+assemble\s+network|the\s+tva\s+files?|tva\s+files?|title\s+card|text\s+overlay|golden\s+emblem|metallic\s+plaque|glowing\s+letters?|logo|wordmark|typography|watermark|signage|banner\s+text|inscription|credits)\b",
        "",
        p,
        flags=re.IGNORECASE,
    )
    p = re.sub(r"['\"][^'\"]{1,40}['\"]", "", p)
    p = re.sub(r"\s{2,}", " ", p).strip(" ,.-;:")
    if len(p) < 20:
        p = "Dramatic widescreen cinematic vista matching the story mood, atmospheric volumetric lighting"
    return p


def generate_flux_frame(prompt, out_jpg, width=1024, height=576, steps=4):
    if not CF_ACCOUNT_ID or not CF_API_TOKEN:
        raise RuntimeError("Missing CF_LONGFORM_ACCOUNT_ID or CF_LONGFORM_API_TOKEN secrets.")

    steps = max(4, min(int(steps), 8))
    headers = {"Authorization": f"Bearer {CF_API_TOKEN}"}
    clean_scene = sanitize_flux_visual_prompt(prompt)
    clean_scene = re.sub(
        r"\b(title\s*card|end\s*card|movie\s*poster|comic\s*cover|youtube\s*screen|subscribe\s*button|comment\s*section|newspaper|headline|billboard|neon\s*sign|street\s*sign|banner|lettering|typography|watermark|credits|logo|text|words|letters|writing|tablet|monitor|screen|display|terminal|laptop|computer|smartphone|phone|hud|interface|dossier|clipboard|document|blueprint|readout|console|dashboard|radar|chart|hologram\w*|holographic|projection|projector|cinema\s*screen|movie\s*screen|tv\s*screen|poster\w*|magazine\w*|tabloid\w*|placard\w*|marquee|numbers?|digits?|infographic|timeline\s*graphic)\b",
        "dramatic atmospheric energy glow",
        clean_scene,
        flags=re.IGNORECASE,
    )
    ukey, style_lock, guardrails, char_locks = enrich_flux_prompt_with_bible(clean_scene, str(out_jpg))
    no_text_tail = "single unified full-bleed 16:9 widescreen cinema frame, one continuous camera perspective, pure wordless visual frame, blank unlabelled surfaces"

    _pure_vis = [re.sub(r"^[^(]+\((.*)\)$", r"\1", c).strip() for c in char_locks] if char_locks else []
    orig_parts = [style_lock, clean_scene.strip().rstrip(".")]
    if _pure_vis:
        orig_parts.append("Subject visual design: " + "; ".join(_pure_vis))
        if guardrails:
            orig_parts.append(guardrails)
    orig_parts.append(no_text_tail)
    clean_orig = ". ".join(orig_parts)

    safe_scene = _sanitize_flagged_prompt(clean_scene).strip().rstrip(".")
    safe_parts = [style_lock, safe_scene]
    if _pure_vis:
        safe_parts.append("Subject visual design: " + "; ".join(_pure_vis))
        if guardrails:
            safe_parts.append(guardrails)
    safe_parts.append(no_text_tail)
    clean_safe = ". ".join(safe_parts)

    _scene_mood = re.sub(r"[^a-zA-Z0-9,\s-]", "", safe_scene)[:180].strip()
    emergency_prompt = f"{style_lock}. Atmospheric environmental establishing shot evoking {_scene_mood or 'dramatic twilight skyline'}, dramatic volumetric lighting. {no_text_tail}"

    def _save_response(r):
        ctype = (r.headers.get("content-type") or "").lower()
        if "image/" in ctype:
            img_bytes = r.content
        else:
            data = r.json()
            b64 = (data.get("result") or {}).get("image") or data.get("image")
            if not b64:
                return False
            img_bytes = base64.b64decode(b64)
        try:
            from io import BytesIO
            _im = Image.open(BytesIO(img_bytes)).convert("L").resize((128, 72))
            _px = _im.load()
            _seam_diff = sum(abs(_px[63, y] - _px[64, y]) for y in range(72)) / 72.0
            _ctrl_diff = sum(abs(_px[48, y] - _px[49, y]) + abs(_px[78, y] - _px[79, y]) for y in range(72)) / 144.0
            if _seam_diff > max(42.0, _ctrl_diff * 3.8):
                print(f"  [FLUX SPLIT REJECT] 2-panel seam detected (seam={_seam_diff:.1f}, ctrl={_ctrl_diff:.1f}); retrying...", flush=True)
                return False
        except Exception:
            pass
        out_jpg.parent.mkdir(parents=True, exist_ok=True)
        out_jpg.write_bytes(img_bytes)
        return True

    cf_base = "https" + f"://api.cloudflare.com/client/v4/accounts/{CF_ACCOUNT_ID}/ai/run"
    flux2_url = f"{cf_base}/{CF_FLUX2_MODEL}"
    flux1_url = f"{cf_base}/{CF_FLUX1_MODEL}"

    # Pass 1-2: FLUX.2 with real scene (NO emergency_prompt here so FLUX.1 runs BEFORE any fallback!)
    flux2_prompts = [clean_orig]
    if clean_safe != clean_orig:
        flux2_prompts.append(clean_safe)

    for p_idx, p_text in enumerate(flux2_prompts):
        try:
            files = {
                "prompt": (None, p_text),
                "width": (None, str(width)),
                "height": (None, str(height)),
                "steps": (None, str(steps)),
            }
            r = requests.post(flux2_url, headers=headers, files=files, timeout=90)
            if r.status_code == 200 and _save_response(r):
                return CF_FLUX2_MODEL if p_idx == 0 else f"{CF_FLUX2_MODEL}-safe"
            print(f"  [FLUX WARN] {CF_FLUX2_MODEL} pass {p_idx+1} HTTP {r.status_code}: {r.text[:160]}", flush=True)
            if r.status_code == 429:
                time.sleep(5)
        except Exception as e:
            print(f"  [FLUX WARN] {CF_FLUX2_MODEL} pass {p_idx+1} error: {e}", flush=True)
            time.sleep(2)

    # Pass 3-5: FLUX.1 Schnell renders real scene when FLUX.2 flags IP; scene-anchored fallback is last resort
    for f1_idx, payload in enumerate((
        {"prompt": clean_orig, "steps": min(steps, 8)},
        {"prompt": clean_safe, "steps": min(steps, 8)},
        {"prompt": emergency_prompt, "steps": min(steps, 8)},
    )):
        try:
            r = requests.post(flux1_url, headers=headers, json=payload, timeout=90)
            if r.status_code == 200 and _save_response(r):
                return CF_FLUX1_MODEL if f1_idx < 2 else f"{CF_FLUX1_MODEL}-fallback"
            print(f"  [FLUX WARN] {CF_FLUX1_MODEL} pass {f1_idx+1} HTTP {r.status_code}: {r.text[:160]}", flush=True)
            if r.status_code == 429:
                time.sleep(5)
        except Exception as e:
            print(f"  [FLUX WARN] {CF_FLUX1_MODEL} pass {f1_idx+1} error: {e}", flush=True)
            time.sleep(2)

    raise RuntimeError(f"All Cloudflare FLUX models failed for prompt: {prompt[:60]}")




def _fetch_from_tmdb_still(query, used_urls, fallback_title=""):
    # Fetch clean high-res 16:9 movie/TV backdrop from TMDB across any franchise (with episode-title fallback)
    tmdb_key = (globals().get("TMDB_API_KEY") or os.getenv("TMDB_API_KEY", "")).strip()
    if not tmdb_key or (not query and not fallback_title):
        return None, ""
    try:
        candidates = []
        for raw_q in (query, fallback_title):
            if not raw_q:
                continue
            q_clean = re.sub(
                r"\b(movie still|film still|comic|comics|panel|cover|marvel|dc|mcu|dcu|universe|explained|ending|hidden|details|lore|canon|breakdown|complete)\b",
                "",
                str(raw_q),
                flags=re.IGNORECASE,
            )
            q_clean = re.sub(r"\s{2,}", " ", q_clean).strip(" :-|\u2014\u2013")
            if len(q_clean) >= 3 and q_clean not in candidates:
                candidates.append(q_clean)
            base_q = re.split(
                r"[:|\u2014\u2013]|\bPart\s+(?:One|Two|Three|Four|\d+)\b",
                q_clean,
                maxsplit=1,
                flags=re.IGNORECASE,
            )[0].strip()
            if len(base_q) >= 3 and base_q not in candidates:
                candidates.append(base_q)

        for cand_q in candidates[:4]:
            r = requests.get(
                "https://api.themoviedb.org/3/search/multi",
                headers=HTTP_HEADERS,
                params={"api_key": tmdb_key, "query": cand_q, "include_adult": "false", "language": "en-US"},
                timeout=12,
            )
            if r.status_code != 200:
                continue
            results = sorted(
                [x for x in (r.json().get("results") or []) if x.get("media_type") in ("movie", "tv") and x.get("id")],
                key=lambda x: float(x.get("popularity") or 0),
                reverse=True,
            )
            for item in results[:3]:
                mtype = item.get("media_type")
                mid = item.get("id")
                mname = item.get("title") or item.get("name") or cand_q
                ri = requests.get(
                    f"https://api.themoviedb.org/3/{mtype}/{mid}/images",
                    headers=HTTP_HEADERS,
                    params={"api_key": tmdb_key},
                    timeout=12,
                )
                if ri.status_code != 200:
                    continue
                bds = [
                    b for b in (ri.json().get("backdrops") or [])
                    if not b.get("iso_639_1") and int(b.get("width") or 0) >= 1200
                ]
                for bd in bds[:12]:
                    fp = bd.get("file_path")
                    if not fp:
                        continue
                    img_url = f"https://image.tmdb.org/t/p/w1280{fp}"
                    if img_url in used_urls:
                        continue
                    img = _download_valid_image(img_url)
                    if img is not None:
                        used_urls.add(img_url)
                        return img, f"TMDB \u2022 {mname}"
    except Exception as e:
        print(f"  [TMDB WARN] {query or fallback_title}: {e}", flush=True)
    return None, ""

def build_scene_visual(scene_spec, out_jpg, wiki_base, used_comic_urls, local_comics_dir, width=1024, height=576, steps=4, prefer_tmdb=False, fallback_media_title=""):
    if isinstance(scene_spec, str):
        used = generate_flux_frame(scene_spec, out_jpg, width=width, height=height, steps=steps)
        return f"ai:{used.split('/')[-1]}"

    mode = str(scene_spec.get("mode", "ai")).lower()
    if mode == "comic":
        label = scene_spec.get("label") or "COMIC ARCHIVE"
        local_name = scene_spec.get("local_file")
        if local_name and (local_comics_dir / local_name).exists():
            img = Image.open(local_comics_dir / local_name).convert("RGB")
            compose_comic_showcase_frame(img, label, out_jpg)
            return f"comic_local:{local_name}"

        q, wp = scene_spec.get("comic_query", ""), scene_spec.get("wiki_page", "")
        img, credit, source_tag = None, "", ""
        if prefer_tmdb:
            img, credit = _fetch_from_tmdb_still(q or wp, used_comic_urls, fallback_title=fallback_media_title)
            source_tag = "tmdb"
            if img is None:
                img, credit = _fetch_from_fandom_wiki(wiki_base, q, wp, used_comic_urls)
                source_tag = "fandom_wiki"
        else:
            img, credit = _fetch_from_comicvine(q, used_comic_urls)
            source_tag = "comicvine"
            if img is None:
                img, credit = _fetch_from_fandom_wiki(wiki_base, q, wp, used_comic_urls)
                source_tag = "fandom_wiki"
            if img is None:
                img, credit = _fetch_from_tmdb_still(q or wp, used_comic_urls, fallback_title=fallback_media_title)
                source_tag = "tmdb"

        if img is not None:
            compose_comic_showcase_frame(img, label or credit, out_jpg)
            return f"comic:{source_tag}"

        print(f"  [COMIC FALLBACK->FLUX] No hit for '{q}', using AI fallback...", flush=True)
        fb = scene_spec.get("fallback_prompt") or scene_spec.get("prompt") or q
        used = generate_flux_frame(fb, out_jpg, width=width, height=height, steps=steps)
        return f"ai_fallback:{used.split('/')[-1]}"

    prompt = scene_spec.get("prompt") or scene_spec.get("fallback_prompt") or ""
    used = generate_flux_frame(prompt, out_jpg, width=width, height=height, steps=steps)
    return f"ai:{used.split('/')[-1]}"


# =====================================================================
# STAGE 3C: TVA CHAPTER CARDS, HIGH-CTR THUMBNAIL & ANIMATED CTA CARDS
# =====================================================================
WIKI_LOGO_HEADERS = {
    "User-Agent": "FANVaultStudio/4.1 (https://github.com/FansAssembleNetwork/fan-longform-studio; contact@fansassemble.net)"
}

UNIVERSE_LOGO_QUERIES = {
    "mcu": ["Marvel Logo.svg", "Marvel Studios 2016 logo.svg", "Marvel Cinematic Universe logo"],
    "marvel": ["Marvel Logo.svg", "Marvel Studios 2016 logo.svg"],
    "dc": ["DC Comics 2024.svg", "DC Comics logo.svg", "DC Studios logo"],
    "star_wars": ["Star Wars Logo.svg", "Star Wars yellow logo"],
    "starwars": ["Star Wars Logo.svg"],
    "dune": ["Dune 2021 logo.svg", "Dune logo"],
    "harry_potter": ["Harry Potter wordmark.svg", "Wizarding World logo"],
    "spider_verse": ["Spider-Man Across the Spider-Verse logo", "Spider-Man logo.svg"],
    "monsterverse": ["MonsterVerse logo", "Godzilla logo.svg"],
    "lotr": ["The Lord of the Rings logo.svg", "Lord of the Rings logo"],
    "got": ["Game of Thrones title card", "Game of Thrones logo.svg"],
    "stranger_things": ["Stranger Things logo.png", "Stranger Things wordmark"],
    "one_piece": ["One Piece Logo.svg", "One Piece anime logo"],
    "demon_slayer": ["Kimetsu no Yaiba logo", "Demon Slayer logo"],
    "avatar_pandora": ["Avatar 2009 logo", "Avatar The Way of Water logo"],
    "atla": ["Avatar The Last Airbender logo.svg", "Avatar The Last Airbender logo"],
    "wednesday": ["Wednesday Netflix logo", "Wednesday series logo"],
    "sonic": ["Sonic the Hedgehog logo.svg", "Sonic the Hedgehog movie logo"],
    "minecraft": ["Minecraft logo.svg", "Minecraft 2024 logo"],
    "nintendo": ["Nintendo.svg", "Super Mario Bros logo"],
}

def _polish_logo_rgba(im):
    im = im.convert("RGBA")
    bbox = im.getbbox()
    if bbox:
        im = im.crop(bbox)
    if im.width < 60 or im.height < 18:
        return None
    arr = np.array(im, dtype=np.uint8)
    alpha = arr[:, :, 3]
    vis = alpha > 80
    if not np.any(vis):
        return None
    # Reject square/portrait non-transparent posters
    has_trans = float(np.mean(alpha < 40)) > 0.08
    if not has_trans and (im.width / max(1, im.height)) < 1.25:
        return None
    # If logo is pure dark/black monochrome on transparent bg, brighten to crisp off-white so it pops on dark thumbnails
    if has_trans:
        rgb_vis = arr[:, :, :3][vis].astype(np.float32)
        luma = float(np.mean(0.299 * rgb_vis[:, 0] + 0.587 * rgb_vis[:, 1] + 0.114 * rgb_vis[:, 2]))
        chroma = float(np.mean(np.max(rgb_vis, axis=1) - np.min(rgb_vis, axis=1)))
        if luma < 72.0 and chroma < 28.0:
            arr[:, :, 0] = np.where(alpha > 20, 245, arr[:, :, 0])
            arr[:, :, 1] = np.where(alpha > 20, 245, arr[:, :, 1])
            arr[:, :, 2] = np.where(alpha > 20, 248, arr[:, :, 2])
            im = Image.fromarray(arr, "RGBA")
    return im

def _search_wiki_logo_png(queries, label="logo"):
    endpoints = [
        "https" + "://commons.wikimedia.org/w/api.php",
        "https" + "://en.wikipedia.org/w/api.php",
    ]
    for q in queries:
        if not q or not str(q).strip():
            continue
        for api in endpoints:
            try:
                r = requests.get(
                    api,
                    headers=WIKI_LOGO_HEADERS,
                    params={
                        "action": "query",
                        "generator": "search",
                        "gsrsearch": str(q).strip(),
                        "gsrnamespace": 6,
                        "gsrlimit": 6,
                        "prop": "imageinfo",
                        "iiprop": "url|mime|size",
                        "iiurlwidth": 600,
                        "format": "json",
                    },
                    timeout=15,
                )
                if r.status_code != 200:
                    continue
                pages = (r.json().get("query", {}) or {}).get("pages") or {}
                # Prefer SVG and PNG logos with "logo" or "wordmark" in title
                ranked = sorted(
                    pages.values(),
                    key=lambda p: (
                        0 if any(k in (p.get("title") or "").lower() for k in ("logo", "wordmark", "title")) else 1,
                        0 if ((p.get("imageinfo") or [{}])[0].get("mime") in ("image/svg+xml", "image/png")) else 2,
                    ),
                )
                for pg in ranked:
                    info = (pg.get("imageinfo") or [{}])[0]
                    mime = (info.get("mime") or "").lower()
                    if mime not in ("image/png", "image/svg+xml"):
                        continue
                    img_url = info.get("thumburl") or (info.get("url") if mime == "image/png" else "")
                    if not img_url:
                        continue
                    ir = requests.get(img_url, headers=WIKI_LOGO_HEADERS, timeout=15)
                    if ir.status_code == 200 and len(ir.content) > 1200:
                        try:
                            im = _polish_logo_rgba(Image.open(io.BytesIO(ir.content)))
                            if im is not None:
                                print(f"[LOGO] Fetched {label} via {api.split('/')[2]} ({im.width}x{im.height}) -> {pg.get('title')}", flush=True)
                                return im
                        except Exception:
                            continue
            except Exception as e:
                print(f"[LOGO WARN] {label} ({q}): {e}", flush=True)
    return None

def _fetch_universe_logo_png(slug, prof):
    """Load local transparent logo from assets/logos/<slug>.png or auto-fetch PNG/SVG-rendered logo."""
    for cand in (slug, "mcu" if slug == "marvel" else slug, "star_wars" if slug == "starwars" else slug):
        local_p = Path("assets/logos") / f"{cand}.png"
        if local_p.exists() and local_p.stat().st_size > 1200:
            try:
                im = _polish_logo_rgba(Image.open(local_p))
                if im is not None:
                    print(f"[LOGO] Loaded local universe logo: {local_p} ({im.width}x{im.height})", flush=True)
                    return im
            except Exception:
                pass
    queries = list(UNIVERSE_LOGO_QUERIES.get(slug, []))
    if prof and prof.get("logo_query"):
        queries.append(prof["logo_query"])
    if prof and prof.get("display"):
        queries.append(f"{prof['display']} logo")
    im = _search_wiki_logo_png(queries, label=f"universe:{slug}")
    if im is not None:
        try:
            cache_p = Path("assets/logos") / f"{slug}.png"
            cache_p.parent.mkdir(parents=True, exist_ok=True)
            im.save(cache_p, "PNG")
        except Exception:
            pass
    return im

def _extract_movie_title_queries(ep_title="", franchise_str=""):
    """Extract specific movie/series title from queue franchise or episode title for secondary logo badge."""
    queries = []
    # Check parenthetical hints e.g. "Marvel Cinematic Universe (Avengers: Doomsday / Secret Wars)"
    m = re.search(r"\(([^)]+)\)", franchise_str or "")
    if m:
        for part in re.split(r"[/,|]", m.group(1)):
            p = part.strip()
            if len(p) >= 4 and not any(k in p.lower() for k in ("denis villeneuve", "frank herbert", "hbo series")):
                queries.append(f"{p} logo")
                queries.append(f"{p} title logo")
    # Common major film/series patterns inside episode title
    known = [
        "Avengers: Doomsday", "Avengers: Secret Wars", "Spider-Man: Brand New Day",
        "Dune: Part Three", "Dune: Messiah", "Godzilla x Kong: Supernova", "Godzilla x Kong",
        "Beyond the Spider-Verse", "House of the Dragon", "The Batman", "Stranger Things",
        "Harry Potter", "One Piece", "Demon Slayer", "Secret Wars",
    ]
    hay = f"{ep_title} {franchise_str}".lower()
    for name in known:
        if name.lower() in hay:
            queries.append(f"{name} logo")
    # Deduplicate preserving order
    seen, out = set(), []
    for q in queries:
        ql = q.lower()
        if ql not in seen:
            seen.add(ql)
            out.append(q)
    return out[:4]

def _fetch_movie_logo_png(ep_title="", franchise_str="", slug=""):
    """Fetch specific movie/series title logo (also supports optional TMDB_API_KEY if set)."""
    queries = _extract_movie_title_queries(ep_title, franchise_str)
    if not queries:
        return None
    # Skip if movie query is identical to the universe itself
    if slug in ("harry_potter", "one_piece", "demon_slayer", "stranger_things") and all(slug.replace("_", " ") in q.lower() for q in queries):
        return None
    return _search_wiki_logo_png(queries, label="movie")



def render_chapter_card(ch_index, ch_title, out_png, prof=None):
    prof = prof or {"primary": (255, 146, 28), "accent": (255, 206, 56), "bg": (12, 12, 18), "font": "anton", "tag": SERIES_NAME}
    pri, bg_rgb, f_fam = prof["primary"], prof["bg"], prof.get("font", "anton")
    img = Image.new("RGB", (WIDTH, HEIGHT), bg_rgb)
    draw = ImageDraw.Draw(img)
    for y in range(HEIGHT):
        dist = abs(y - HEIGHT / 2) / (HEIGHT / 2)
        glow = 1.0 - dist * 0.8
        r_c = min(255, int(bg_rgb[0] + pri[0] * 0.08 * glow))
        g_c = min(255, int(bg_rgb[1] + pri[1] * 0.08 * glow))
        b_c = min(255, int(bg_rgb[2] + pri[2] * 0.08 * glow))
        draw.line([(0, y), (WIDTH, y)], fill=(r_c, g_c, b_c))

    max_text_w = WIDTH - 320  # 220px left margin, 100px right margin
    words = ch_title.upper().split()
    font_sz = 84 if f_fam == "cinzel" else 92
    lines = []
    while font_sz >= 54:
        f_title = _find_font(font_sz, style=f_fam)
        lines, cur = [], ""
        for w in words:
            cand = f"{cur} {w}".strip()
            if cur and draw.textbbox((0, 0), cand, font=f_title)[2] > max_text_w:
                lines.append(cur)
                cur = w
            else:
                cur = cand
        if cur:
            lines.append(cur)
        if len(lines) <= 2:
            break
        font_sz -= 6

    f_title = _find_font(font_sz, style=f_fam)
    line_step = int(font_sz * 1.12)
    block_h = len(lines[:3]) * line_step
    top_y = 380 if len(lines) <= 2 else 340
    bar_bottom = max(682, top_y + 120 + block_h + 76)

    draw.rectangle([(156, top_y), (174, bar_bottom)], fill=pri)
    draw.line([(216, top_y + 90), (1180, top_y + 90)], fill=prof["accent"], width=3)
    draw.text((220, top_y + 22), f"{prof['tag']}  //  FILE 0{ch_index}", font=_find_font(34, style="bold"), fill=pri)

    y_pos = top_y + 114
    for ln in lines[:3]:
        draw.text((220, y_pos), ln, font=f_title, fill=(248, 246, 240))
        y_pos += line_step

    draw.text((220, max(y_pos + 18, top_y + 252)), f"{SERIES_NAME.upper()}  •  {prof.get('display', '').upper()}", font=_find_font(24, style="bold"), fill=pri)
    draw.text((220, max(y_pos + 52, top_y + 286)), CHANNEL_NAME.upper(), font=_find_font(20, style="regular"), fill=(176, 174, 182))
    out_png.parent.mkdir(parents=True, exist_ok=True)
    img.save(out_png, "PNG")



def render_youtube_thumbnail(bg_jpg, thumb_text, out_jpg, slug="mcu", prof=None, ep_title="", franchise=""):
    """High-CTR 1280x720 thumbnail with Universe Logo + Movie Logo, cinema typography, and safe bottom stamp."""
    prof = prof or {"primary": (255, 146, 28), "accent": (255, 206, 56), "bg": (10, 10, 16), "font": "anton", "display": SERIES_NAME}
    pri, acc, bg_rgb, f_fam = prof["primary"], prof["accent"], prof["bg"], prof.get("font", "anton")

    TW, TH = 1280, 720
    base = Image.open(bg_jpg).convert("RGB")
    src_ratio, tgt_ratio = base.width / base.height, TW / TH
    if src_ratio > tgt_ratio:
        new_w = int(base.height * tgt_ratio)
        left = (base.width - new_w) // 2
        base = base.crop((left, 0, left + new_w, base.height))
    else:
        new_h = int(base.width / tgt_ratio)
        top = (base.height - new_h) // 2
        base = base.crop((0, top, base.width, top + new_h))
    base = base.resize((TW, TH), Image.Resampling.LANCZOS)
    base = ImageEnhance.Contrast(base).enhance(1.18)
    base = ImageEnhance.Color(base).enhance(1.24)
    base = ImageEnhance.Sharpness(base).enhance(1.30)
    base = base.convert("RGBA")

    # Universe-tinted cinema left gradient & rim vignette
    overlay = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
    odraw = ImageDraw.Draw(overlay)
    for x in range(int(TW * 0.74)):
        alpha = int(236 * (1.0 - (x / (TW * 0.74)) ** 1.22))
        odraw.line([(x, 0), (x, TH)], fill=bg_rgb + (alpha,))
    for y in range(96):
        a = int(135 * (1.0 - y / 96.0))
        odraw.line([(0, y), (TW, y)], fill=bg_rgb + (a,))
        odraw.line([(0, TH - 1 - y), (TW, TH - 1 - y)], fill=bg_rgb + (a,))
    comp = Image.alpha_composite(base, overlay)

    # Top-left: Universe Logo + optional Movie/Series Logo side-by-side
    uni_logo = _fetch_universe_logo_png(slug, prof)
    mov_logo = _fetch_movie_logo_png(ep_title, franchise, slug)
    logos = [im for im in (uni_logo, mov_logo) if im is not None]

    top_y_text = 166
    if logos:
        cur_x = 54
        max_h_used = 0
        max_lh = 92 if len(logos) == 2 else 108
        max_lw = 240 if len(logos) == 2 else 360
        placed = []
        for idx, lim in enumerate(logos):
            scale = min(max_lw / lim.width, max_lh / lim.height)
            lw, lh = max(44, int(lim.width * scale)), max(22, int(lim.height * scale))
            placed.append((lim.resize((lw, lh), Image.Resampling.LANCZOS), lw, lh))
            max_h_used = max(max_h_used, lh)

        total_w = sum(p[1] for p in placed) + (34 if len(placed) == 2 else 0)
        halo = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
        ImageDraw.Draw(halo).rounded_rectangle(
            [(40, 30), (68 + total_w, 56 + max_h_used)],
            radius=16,
            fill=bg_rgb + (185,),
        )
        comp = Image.alpha_composite(comp, halo.filter(ImageFilter.GaussianBlur(radius=8)))

        for idx, (lrs, lw, lh) in enumerate(placed):
            ly = 42 + (max_h_used - lh) // 2
            comp.paste(lrs, (cur_x, ly), lrs)
            cur_x += lw
            if idx == 0 and len(placed) == 2:
                div_draw = ImageDraw.Draw(comp)
                div_draw.line([(cur_x + 16, 46), (cur_x + 16, 42 + max_h_used - 4)], fill=pri + (210,), width=3)
                cur_x += 34
        top_y_text = max(164, 58 + max_h_used + 18)
    else:
        draw_badge = ImageDraw.Draw(comp)
        f_tag = _find_font(28, style="bold")
        tag_txt = prof["display"].upper()
        tb = draw_badge.textbbox((0, 0), tag_txt, font=f_tag)
        draw_badge.rounded_rectangle([(50, 42), (50 + (tb[2] - tb[0]) + 46, 98)], radius=8, fill=pri + (255,))
        draw_badge.text((73, 53), tag_txt, font=f_tag, fill=(12, 12, 16, 255))
        top_y_text = 152

    comp_rgb = comp.convert("RGB")
    draw = ImageDraw.Draw(comp_rgb)

    words, lines, cur = thumb_text.upper().split(), [], ""
    for w in words:
        if len(f"{cur} {w}".strip()) > 11 and cur:
            lines.append(cur)
            cur = w
        else:
            cur = f"{cur} {w}".strip()
    if cur:
        lines.append(cur)
    lines = lines[:3]

    base_sz = 122 if f_fam == "cinzel" else 138
    font_sz = base_sz if len(lines) <= 2 else int(base_sz * 0.80)
    f_big = _find_font(font_sz, style=f_fam)
    line_step = int(font_sz * 1.05)
    y_pos = top_y_text

    for idx, ln in enumerate(lines):
        fill = acc if idx == len(lines) - 1 else (255, 255, 255)
        draw.text((62, y_pos + 9), ln, font=f_big, fill=(0, 0, 0))
        draw.text((54, y_pos), ln, font=f_big, fill=fill, stroke_width=7, stroke_fill=bg_rgb)
        y_pos += line_step

    # Lifted bottom accent bar + F.A.N. VAULT + Universe sub-line (stays cleanly above YouTube scrub bar)
    bar_y = min(y_pos + 16, TH - 116)
    draw.rectangle([(54, bar_y), (340, bar_y + 7)], fill=pri)
    draw.text((54, bar_y + 15), SERIES_NAME.upper(), font=_find_font(26, style="bold"), fill=pri)
    draw.text((54, bar_y + 47), prof.get("display", "").upper(), font=_find_font(18, style="regular"), fill=(228, 232, 240))

    out_jpg.parent.mkdir(parents=True, exist_ok=True)
    comp_rgb.save(out_jpg, "JPEG", quality=94, optimize=True)



def _draw_vector_icon(d, kind, cx, cy, sz, color):
    r = sz // 2
    if kind == "like":
        d.rounded_rectangle([(cx - r, cy - r // 4), (cx - r // 3, cy + r)], radius=3, fill=color)
        d.polygon([
            (cx - r // 4, cy - r // 4), (cx, cy - r), (cx + r // 3, cy - r),
            (cx + r // 5, cy - r // 4), (cx + r, cy - r // 4),
            (cx + r - 2, cy + r), (cx - r // 4, cy + r),
        ], fill=color)
    elif kind == "sub":
        d.polygon([(cx - r // 2, cy - r + 2), (cx + r - 2, cy), (cx - r // 2, cy + r - 2)], fill=color)
    elif kind == "check":
        d.line([(cx - r + 2, cy), (cx - r // 5, cy + r - 3), (cx + r - 2, cy - r + 4)], fill=color, width=4)
    elif kind == "bell":
        d.pieslice([(cx - r + 2, cy - r + 2), (cx + r - 2, cy + r)], 180, 360, fill=color)
        d.rectangle([(cx - r + 2, cy), (cx + r - 2, cy + r // 2)], fill=color)
        d.rectangle([(cx - r, cy + r // 2), (cx + r, cy + r // 2 + 4)], fill=color)
        d.ellipse([(cx - 4, cy + r // 2 + 3), (cx + 4, cy + r // 2 + 10)], fill=color)
    elif kind == "comment":
        d.rounded_rectangle([(cx - r, cy - r + 2), (cx + r, cy + r // 2 + 2)], radius=6, fill=color)
        d.polygon([(cx - r // 2, cy + r // 2), (cx - r + 2, cy + r), (cx + 2, cy + r // 2)], fill=color)
    elif kind == "share":
        d.polygon([
            (cx + r, cy - 2), (cx + 1, cy - r), (cx + 1, cy - r // 3),
            (cx - r + 2, cy - r // 4), (cx - r, cy + r - 2),
            (cx - r // 3, cy + r // 4), (cx + 1, cy + r // 3), (cx + 1, cy + r - 2),
        ], fill=color)


def _pipe_rgba_frames_to_mov(frame_iter, width, height, out_mov):
    cmd = [
        "ffmpeg", "-y",
        "-f", "rawvideo", "-vcodec", "rawvideo",
        "-pix_fmt", "rgba", "-s", f"{width}x{height}", "-r", str(FPS),
        "-i", "-",
        "-an", "-r", str(FPS), "-c:v", "png", "-pix_fmt", "rgba",
        str(out_mov),
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        for pil_rgba in frame_iter:
            proc.stdin.write(pil_rgba.tobytes())
    finally:
        proc.stdin.close()
    err = proc.stderr.read().decode("utf-8", errors="ignore")
    if proc.wait() != 0:
        raise RuntimeError(f"RGBA overlay encode failed ({out_mov.name}):\n{err[-600:]}")


def render_cta_overlay_pngs(work_dir, slug="mcu", prof=None):
    """Pre-renders 2 crisp 24fps transparent RGBA .mov animations in the movie's exact universe theme."""
    prof = prof or {"primary": (255, 146, 28), "accent": (255, 206, 56), "bg": (14, 13, 18), "sub_btn": (224, 34, 42), "tag": "MCU VAULT FILE", "end_sub": "JOIN FANS ASSEMBLE NETWORK", "font": "anton"}
    pri, acc, bg_rgb, f_fam = prof["primary"], prof["accent"], prof["bg"], prof.get("font", "anton")
    f_tag = _find_font(18, style="bold")
    f_btn = _find_font(22, style="bold")
    f_tile = _find_font(22, style="bold")
    f_sub = _find_font(15, style="regular")
    f_head = _find_font(23, style=f_fam if f_fam != "bangers" else "bold")

    sw, sh, s_frames = 360, 220, int(round(5.5 * FPS))

    def _side_frames():
        dur = s_frames / float(FPS)
        for fi in range(s_frames):
            t = fi / float(FPS)
            img = Image.new("RGBA", (sw, sh), (0, 0, 0, 0))
            d = ImageDraw.Draw(img)
            if t < 0.45:
                dx = int(((1.0 - t / 0.45) ** 3) * (sw + 16))
            elif t > dur - 0.45:
                dx = int((((t - (dur - 0.45)) / 0.45) ** 3) * (sw + 16))
            else:
                dx = 0
            if dx < sw:
                x0, y0, x1, y1 = 8 + dx, 8, sw - 8 + dx, sh - 8
                glow_a = int(205 + 45 * math.sin(t * 6.0))
                d.rounded_rectangle([(x0, y0), (x1, y1)], radius=20, fill=bg_rgb + (234,), outline=pri + (glow_a,), width=3)
                d.rounded_rectangle([(x0 + 14, y0 + 12), (x1 - 14, y0 + 42)], radius=8, fill=pri + (255,))
                tb = d.textbbox((0, 0), prof["tag"], font=f_tag)
                d.text((x0 + (sw - 16 - (tb[2] - tb[0])) // 2, y0 + 17), prof["tag"], font=f_tag, fill=(12, 12, 16, 255))

                liked = t >= 1.4
                l_pad = 3 if (1.35 <= t <= 1.60) else 0
                l_fill = acc + (255,) if liked else (34, 38, 50, 255)
                l_fg = (12, 12, 16, 255) if liked else (246, 246, 252, 255)
                d.rounded_rectangle([(x0 + 18 + l_pad, y0 + 56 + l_pad), (x1 - 18 - l_pad, y0 + 114 - l_pad)], radius=14, fill=l_fill, outline=acc + (225,), width=2)
                _draw_vector_icon(d, "like", x0 + 50, y0 + 85, 22, l_fg)
                d.text((x0 + 78, y0 + 73), "LIKED!" if liked else "LIKE VIDEO", font=f_btn, fill=l_fg)

                subbed = t >= 2.7
                s_pad = 3 if (2.65 <= t <= 2.90) else 0
                s_fill = (42, 46, 58, 255) if subbed else prof["sub_btn"] + (255,)
                s_out = acc + (245,) if subbed else (255, 92, 92, 240)
                d.rounded_rectangle([(x0 + 18 + s_pad, y0 + 128 + s_pad), (x1 - 18 - s_pad, y0 + 188 - s_pad)], radius=14, fill=s_fill, outline=s_out, width=2)
                jiggle = int(3 * math.sin(t * 42.0)) if (2.7 <= t <= 3.9) else 0
                _draw_vector_icon(d, "check" if subbed else "sub", x0 + 48, y0 + 158, 20, acc + (255,) if subbed else (255, 255, 255, 255))
                d.text((x0 + 74, y0 + 146), "SUBSCRIBED" if subbed else "SUBSCRIBE", font=f_btn, fill=(255, 255, 255, 255))
                if subbed:
                    _draw_vector_icon(d, "bell", x1 - 42 + jiggle, y0 + 158, 20, acc + (255,))

                if 0.95 <= t <= 3.15:
                    cy = (y0 + 85) if t < 2.15 else (int(y0 + 85 + ((t - 2.15) / 0.5) * 73) if t < 2.65 else (y0 + 158))
                    cx = x1 - 44
                    rd = 12 if (l_pad or s_pad) else 8
                    d.ellipse([(cx - rd, cy - rd), (cx + rd, cy + rd)], fill=(255, 255, 255, 240), outline=pri + (255,), width=3)
            yield img

    ew, eh, e_frames = 980, 330, int(round(10.0 * FPS))

    def _end_frames():
        dur = e_frames / float(FPS)
        tiles = [
            ("like", "LIKE", "LIKED!", "DROP A LIKE", 1.0, acc),
            ("sub", "SUBSCRIBE", "SUBSCRIBED", "HIT THE BELL", 2.3, prof["sub_btn"]),
            ("comment", "COMMENT", "YOUR THEORY", "TELL US BELOW", 3.8, pri),
            ("share", "SHARE", "SHARED!", "SEND TO A FAN", 5.3, acc),
        ]
        for fi in range(e_frames):
            t = fi / float(FPS)
            img = Image.new("RGBA", (ew, eh), (0, 0, 0, 0))
            d = ImageDraw.Draw(img)
            af = (t / 0.55) if t < 0.55 else (max(0.0, (dur - t) / 0.55) if t > dur - 0.55 else 1.0)
            a255, a_bg = int(255 * af), int(236 * af)
            glow_a = int((205 + 45 * math.sin(t * 5.0)) * af)

            d.rounded_rectangle([(10, 10), (ew - 10, eh - 10)], radius=26, fill=bg_rgb + (a_bg,), outline=pri + (glow_a,), width=4)
            d.rounded_rectangle([(34, 28), (344, 72)], radius=10, fill=pri + (a255,))
            tb = d.textbbox((0, 0), prof["tag"], font=f_tag)
            d.text((34 + (310 - (tb[2] - tb[0])) // 2, 39), prof["tag"], font=f_tag, fill=(12, 12, 16, a255))
            d.text((368, 36), prof["end_sub"], font=f_head, fill=(246, 246, 252, a255))

            tile_w, tile_h, gap, ty = 212, 178, 20, 104
            sx = (ew - (tile_w * 4 + gap * 3)) // 2
            for idx, (icon, lbl, act_lbl, sub_lbl, act_t, col) in enumerate(tiles):
                tx = sx + idx * (tile_w + gap)
                active = t >= act_t
                pad = -4 if (act_t - 0.05 <= t <= act_t + 0.28) else 0
                if icon == "sub":
                    t_fill = (44, 48, 62, a255) if active else prof["sub_btn"] + (a255,)
                    fg = (255, 255, 255, a255)
                    ic_col = acc + (a255,) if active else (255, 255, 255, a255)
                    ic_kind = "bell" if active else "sub"
                else:
                    t_fill = col + (a255,) if active else (28, 32, 44, a255)
                    fg = (12, 12, 16, a255) if active else (246, 246, 252, a255)
                    ic_col, ic_kind = fg, icon

                t_out = acc + (a255,) if active else pri + (int(180 * af),)
                d.rounded_rectangle([(tx + pad, ty + pad), (tx + tile_w - pad, ty + tile_h - pad)], radius=18, fill=t_fill, outline=t_out, width=3)
                jiggle = int(3 * math.sin(t * 38.0)) if (icon == "sub" and active and t <= act_t + 1.4) else 0
                _draw_vector_icon(d, ic_kind, tx + tile_w // 2 + jiggle, ty + 54, 38, ic_col)

                main_txt = act_lbl if active else lbl
                mb = d.textbbox((0, 0), main_txt, font=f_tile)
                d.text((tx + (tile_w - (mb[2] - mb[0])) // 2, ty + 96), main_txt, font=f_tile, fill=fg)
                sb = d.textbbox((0, 0), sub_lbl, font=f_sub)
                sub_c = (28, 28, 32, a255) if (active and icon != "sub") else (196, 202, 218, a255)
                d.text((tx + (tile_w - (sb[2] - sb[0])) // 2, ty + 132), sub_lbl, font=f_sub, fill=sub_c)
            yield img

    side_mov = work_dir / f"cta_side_{slug}.mov"
    end_mov = work_dir / f"cta_end_{slug}.mov"
    _pipe_rgba_frames_to_mov(_side_frames(), sw, sh, side_mov)
    _pipe_rgba_frames_to_mov(_end_frames(), ew, eh, end_mov)
    print(f"[CTA] Rendered '{slug}' ({prof['tag']}) movie-themed side & center end overlays!", flush=True)
    return side_mov, end_mov


# =====================================================================
# STAGE 4: ZERO-JITTER SUB-PIXEL 24 FPS MOTION (OPENCV -> FFMPEG PIPE)
# =====================================================================
def render_smooth_motion_clip(img_path, dur_sec, out_mp4, motion_idx=0, is_comic=False):
    frames = max(12, int(round(dur_sec * FPS)))
    OV_W, OV_H = 2304, 1296
    pil_im = Image.open(img_path).convert("RGB")
    src_ratio, tgt_ratio = pil_im.width / pil_im.height, OV_W / OV_H
    if src_ratio > tgt_ratio:
        new_w = int(pil_im.height * tgt_ratio)
        left = (pil_im.width - new_w) // 2
        pil_im = pil_im.crop((left, 0, left + new_w, pil_im.height))
    else:
        new_h = int(pil_im.width / tgt_ratio)
        top = (pil_im.height - new_h) // 2
        pil_im = pil_im.crop((0, top, pil_im.width, top + new_h))
    pil_im = pil_im.resize((OV_W, OV_H), Image.Resampling.LANCZOS)
    src_bgr = cv2.cvtColor(np.array(pil_im), cv2.COLOR_RGB2BGR)

    cmd = [
        "ffmpeg", "-y",
        "-f", "rawvideo", "-vcodec", "rawvideo",
        "-pix_fmt", "bgr24", "-s", f"{WIDTH}x{HEIGHT}", "-r", str(FPS),
        "-i", "-",
        "-an", "-r", str(FPS), "-video_track_timescale", "24000",
        "-c:v", "libx264", "-profile:v", "high", "-level", "4.1",
        "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
        str(out_mp4),
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)

    base_scale = WIDTH / float(OV_W)
    mode = 0 if is_comic else (motion_idx % 4)
    fade_frames = max(3, int(round(0.18 * FPS)))

    try:
        for f in range(frames):
            t = f / float(max(1, frames - 1))
            ease = 0.5 - 0.5 * math.cos(math.pi * t)

            if is_comic:
                z = 1.00 + 0.045 * ease
                pan_x, pan_y = 0.0, 0.0
            elif mode == 0:
                z = 1.00 + 0.075 * ease
                pan_x, pan_y = 0.0, 0.0
            elif mode == 1:
                z = 1.075 - 0.075 * ease
                pan_x, pan_y = 0.0, 0.0
            elif mode == 2:
                z = 1.05 + 0.025 * ease
                pan_x = (-0.5 + ease) * 70.0
                pan_y = 0.0
            else:
                z = 1.05 + 0.025 * ease
                pan_x = (0.5 - ease) * 70.0
                pan_y = 0.0

            s = base_scale * z
            tx = (WIDTH - OV_W * s) * 0.5 + pan_x
            ty = (HEIGHT - OV_H * s) * 0.5 + pan_y
            M = np.array([[s, 0.0, tx], [0.0, s, ty]], dtype=np.float32)

            frame = cv2.warpAffine(
                src_bgr, M, (WIDTH, HEIGHT),
                flags=cv2.INTER_LINEAR,
                borderMode=cv2.BORDER_REPLICATE,
            )

            if f < fade_frames:
                alpha = (f + 1) / float(fade_frames)
                frame = cv2.convertScaleAbs(frame, alpha=alpha, beta=0)
            elif f >= frames - fade_frames:
                alpha = max(0.05, (frames - f) / float(fade_frames))
                frame = cv2.convertScaleAbs(frame, alpha=alpha, beta=0)

            proc.stdin.write(frame.tobytes())
    finally:
        proc.stdin.close()

    stderr_out = proc.stderr.read().decode("utf-8", errors="ignore")
    ret = proc.wait()
    if ret != 0:
        raise RuntimeError(f"smooth_motion {img_path.name} failed:\n{stderr_out[-800:]}")


def render_card_clip(card_png, dur_sec, out_mp4):
    frames = max(12, int(round(dur_sec * FPS)))
    fade_out_st = max(0.1, dur_sec - 0.35)
    vf = (
        f"scale={WIDTH}:{HEIGHT},fps={FPS},"
        f"fade=t=in:st=0:d=0.35,fade=t=out:st={fade_out_st:.3f}:d=0.35,setsar=1"
    )
    run_cmd([
        "ffmpeg", "-y", "-loop", "1", "-i", str(card_png),
        "-frames:v", str(frames), "-r", str(FPS),
        "-video_track_timescale", "24000", "-vf", vf, "-an",
        "-c:v", "libx264", "-profile:v", "high", "-level", "4.1",
        "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
        str(out_mp4),
    ], label=f"card {card_png.name}")


# =====================================================================
# STAGE 4B: UNIVERSE-MATCHED BGM ROUTER + CINEMA FALLBACK SCORE
# =====================================================================
def _fft_lowpass(sig, sr, cutoff_hz):
    spec = np.fft.rfft(sig)
    freqs = np.fft.rfftfreq(len(sig), d=1.0 / sr)
    rolloff = 1.0 / (1.0 + (freqs / max(60.0, float(cutoff_hz))) ** 4)
    return np.fft.irfft(spec * rolloff, n=len(sig)).astype(np.float32)

def _add_stereo_reverb(left, right, sr, wet=0.28):
    out_l = left.copy()
    out_r = right.copy()
    taps = [(0.11, 0.45), (0.23, 0.32), (0.37, 0.22), (0.53, 0.14)]
    for d_sec, gain in taps:
        shift = int(d_sec * sr)
        out_l += np.roll(right, shift) * (gain * wet)
        out_r += np.roll(left, int(shift * 1.07)) * (gain * wet)
    return out_l, out_r

def _synth_universe_score_wav(slug, prof, out_wav):
    """Synthesize a rich, universe-specific cinematic documentary score (7 distinct orchestral/synth profiles)."""
    import wave
    sr = 48000
    loop_sec = 24.0
    n = int(sr * loop_sec)
    t = np.linspace(0, loop_sec, n, endpoint=False, dtype=np.float32)

    style_map = {
        "mcu": "brass_epic", "marvel": "brass_epic", "dc": "brass_epic",
        "dune": "desert_epic", "scifi": "desert_epic", "avatar_pandora": "desert_epic",
        "harry_potter": "mystical_fantasy", "lotr": "mystical_fantasy", "wednesday": "mystical_fantasy",
        "stranger_things": "retro_synth", "spider_verse": "retro_synth",
        "monsterverse": "titan_dark", "got": "titan_dark",
        "star_wars": "space_opera", "starwars": "space_opera",
        "one_piece": "anime_heroic", "demon_slayer": "anime_heroic", "atla": "anime_heroic",
        "sonic": "anime_heroic", "nintendo": "anime_heroic", "minecraft": "anime_heroic",
    }
    style = style_map.get(slug, "brass_epic")

    chords = prof.get("chords", [146.83, 116.54, 130.81, 110.00])
    arp_ratios = prof.get("arp", [1.0, 1.5, 2.0, 1.2, 1.5, 2.0, 2.4, 2.0])
    step_dur = float(prof.get("step_sec", 0.50))
    bright = float(prof.get("bright", 0.95))
    chord_dur = loop_sec / len(chords)

    left = np.zeros(n, dtype=np.float32)
    right = np.zeros(n, dtype=np.float32)

    def _saw(freq, tc):
        return (2.0 * ((freq * tc) % 1.0) - 1.0).astype(np.float32)

    # Layer 1: Universe-tailored harmonic bed (strings / brass / desert drone / analog synth)
    for idx, root in enumerate(chords):
        s_i, e_i = int(idx * chord_dur * sr), int((idx + 1) * chord_dur * sr)
        tc = t[s_i:e_i] - (idx * chord_dur)
        env = np.minimum(1.0, tc / 0.65) * np.minimum(1.0, (chord_dur - tc) / 0.65)
        swell = 0.78 + 0.22 * np.sin(2.0 * np.pi * (tc / chord_dur) * 0.5)

        if style in ("brass_epic", "titan_dark", "space_opera"):
            pad_l = (0.35 * _saw(root * 0.5, tc) + 0.30 * _saw(root * 1.002, tc) + 0.22 * _saw(root * 1.498, tc) + 0.18 * np.sin(2 * np.pi * root * 0.25 * tc))
            pad_r = (0.35 * _saw(root * 0.501, tc) + 0.30 * _saw(root * 0.998, tc) + 0.22 * _saw(root * 1.502, tc) + 0.18 * np.sin(2 * np.pi * root * 0.25 * tc))
            if style == "titan_dark":
                # Deep cinematic braaam growl on chord entry
                braam = _saw(root * 0.5, tc) * np.exp(-tc * 0.9) * 0.45
                pad_l += braam
                pad_r += braam * 0.95
            cutoff = 720.0 if style == "titan_dark" else (1100.0 if style == "space_opera" else 920.0)
        elif style == "desert_epic":
            # Deep Dune-style modal fifth drone + airy formant shimmer
            vib = 1.0 + 0.004 * np.sin(2 * np.pi * 4.2 * tc)
            pad_l = 0.42 * np.sin(2 * np.pi * root * 0.5 * tc) + 0.28 * _saw(root * vib, tc) + 0.22 * np.sin(2 * np.pi * root * 1.498 * tc) + 0.14 * np.sin(2 * np.pi * root * 2.11 * vib * tc)
            pad_r = 0.42 * np.sin(2 * np.pi * root * 0.501 * tc) + 0.28 * _saw(root * 1.003 * vib, tc) + 0.22 * np.sin(2 * np.pi * root * 1.501 * tc) + 0.14 * np.sin(2 * np.pi * root * 2.12 * vib * tc)
            cutoff = 850.0
        elif style == "mystical_fantasy":
            # Warm bowed string ensemble (odd/even soft harmonics)
            pad_l = sum(a * np.sin(2 * np.pi * root * m * tc) for m, a in [(0.5, 0.24), (1.0, 0.32), (1.189, 0.22), (1.498, 0.24), (2.0, 0.14), (3.0, 0.06)])
            pad_r = sum(a * np.sin(2 * np.pi * root * (m * 1.0025) * tc) for m, a in [(0.5, 0.24), (1.0, 0.32), (1.189, 0.22), (1.498, 0.24), (2.0, 0.14), (3.0, 0.06)])
            cutoff = 1400.0
        elif style == "retro_synth":
            # 80s analog chorus saw pad
            pad_l = 0.32 * _saw(root * 0.5, tc) + 0.26 * _saw(root * 1.004, tc) + 0.22 * _saw(root * 1.189, tc) + 0.20 * _saw(root * 1.498, tc)
            pad_r = 0.32 * _saw(root * 0.5, tc) + 0.26 * _saw(root * 0.996, tc) + 0.22 * _saw(root * 1.193, tc) + 0.20 * _saw(root * 1.503, tc)
            cutoff = 1250.0
        else:
            # Anime heroic uplifting pad
            pad_l = 0.30 * _saw(root * 0.5, tc) + 0.30 * np.sin(2 * np.pi * root * tc) + 0.24 * np.sin(2 * np.pi * root * 1.498 * tc) + 0.16 * _saw(root * 2.0, tc)
            pad_r = 0.30 * _saw(root * 0.501, tc) + 0.30 * np.sin(2 * np.pi * root * 1.002 * tc) + 0.24 * np.sin(2 * np.pi * root * 1.502 * tc) + 0.16 * _saw(root * 2.004, tc)
            cutoff = 1350.0

        left[s_i:e_i] += _fft_lowpass(pad_l, sr, cutoff * bright) * env * swell * 0.48
        right[s_i:e_i] += _fft_lowpass(pad_r, sr, cutoff * bright) * env * swell * 0.48

    # Layer 2: Universe-specific melodic motif & percussion pulse
    for st in range(int(loop_sec / step_dur)):
        s_i, e_i = int(st * step_dur * sr), min(n, int((st + 1) * step_dur * sr))
        ts = t[s_i:e_i] - (st * step_dur)
        root = chords[min(len(chords) - 1, int((st * step_dur) / chord_dur))]
        f_note = root * 2.0 * arp_ratios[st % len(arp_ratios)]

        if style == "mystical_fantasy":
            # Crystalline FM celesta / Hogwarts bell shimmer
            mod = 1.8 * np.exp(-ts * 9.0) * np.sin(2 * np.pi * (f_note * 2.756) * ts)
            note = np.sin(2 * np.pi * f_note * ts + mod) * np.exp(-ts * 4.2) * np.minimum(1.0, ts / 0.008) * 0.24
        elif style == "retro_synth":
            # Driving 80s pulsing synth bass + arpeggio
            bass_f = root * 0.5
            bass = _fft_lowpass(_saw(bass_f, ts), sr, 420.0) * np.exp(-ts * 7.0) * 0.26
            arp = _fft_lowpass(_saw(f_note, ts), sr, 1800.0) * np.exp(-ts * 8.5) * 0.16
            note = bass + arp
        elif style == "desert_epic":
            # Subtle haunted wind chime + slow pulse
            note = (0.65 * np.sin(2 * np.pi * f_note * 0.5 * ts) + 0.35 * np.sin(2 * np.pi * f_note * 1.5 * ts)) * np.exp(-ts * 3.0) * np.minimum(1.0, ts / 0.04) * 0.16
        elif style == "anime_heroic":
            # Crisp plucked koto/shamisen-style melodic hit
            note = (0.55 * _saw(f_note, ts) + 0.45 * np.sin(2 * np.pi * f_note * 2.0 * ts)) * np.exp(-ts * 10.0) * np.minimum(1.0, ts / 0.004) * 0.19
            note = _fft_lowpass(note, sr, 2400.0)
        else:
            # Heroic orchestral ostinato string/horn pulse
            note = (0.6 * np.sin(2 * np.pi * f_note * ts) + 0.4 * _saw(f_note * 0.5, ts)) * np.exp(-ts * 5.8) * np.minimum(1.0, ts / 0.015) * 0.18
            note = _fft_lowpass(note, sr, 1600.0)

        pan = 0.5 + 0.28 * math.sin(st * 0.85)
        left[s_i:e_i] += note * (1.0 - pan * 0.45)
        right[s_i:e_i] += note * (0.55 + pan * 0.45)

        # Cinematic drum hits tailored to vibe
        drum_mod = 4 if style in ("mystical_fantasy", "desert_epic") else 2
        if st % drum_mod == 0:
            base_f = 48.0 if style in ("titan_dark", "desert_epic") else 62.0
            decay = 6.5 if style in ("titan_dark", "desert_epic") else 10.5
            drum = np.sin(2 * np.pi * (base_f + 42.0 * np.exp(-ts * 22.0)) * ts) * np.exp(-ts * decay) * 0.26
            left[s_i:e_i] += drum
            right[s_i:e_i] += drum

    left, right = _add_stereo_reverb(left, right, sr, wet=0.30 if style in ("mystical_fantasy", "desert_epic", "space_opera") else 0.22)
    left = _fft_lowpass(left, sr, 6200.0)
    right = _fft_lowpass(right, sr, 6200.0)

    peak = max(1e-5, float(max(np.max(np.abs(left)), np.max(np.abs(right)))))
    stereo = np.stack([left * (0.86 / peak), right * (0.86 / peak)], axis=1)
    pcm = np.clip(stereo * 32767.0, -32768, 32767).astype(np.int16)
    with wave.open(str(out_wav), "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(pcm.tobytes())



def resolve_universe_bgm(slug, prof, bgm_root, total_sec, build_dir):
    aliases = {"mcu": "marvel", "marvel": "mcu", "star_wars": "starwars", "starwars": "star_wars"}
    search_dirs = [bgm_root / slug]
    if slug in aliases:
        search_dirs.append(bgm_root / aliases[slug])
    search_dirs.extend([bgm_root / "default", bgm_root])

    for d in search_dirs:
        if d.exists():
            tracks = sorted(list(d.glob("*.mp3")) + list(d.glob("*.wav")) + list(d.glob("*.m4a")))
            if tracks:
                print(f"[BGM] Universe '{slug}' matched custom track -> {tracks[0]}", flush=True)
                return tracks[0], 0.36

    score_wav = build_dir / f"universe_score_{slug}.wav"
    print(f"[BGM] Synthesizing cinematic '{slug}' universe score (drop .mp3 into assets/bgm/{slug}/ anytime to override)...", flush=True)
    _synth_universe_score_wav(slug, prof, score_wav)
    return score_wav, 0.34



def finalize_master_with_subs_and_ctas(
    master_v, master_voice, bgm_path, bgm_vol, ass_path, cta_movs, total_sec, final_mp4
):
    side_mov, end_mov = cta_movs
    t_mid = max(45.0, total_sec * 0.48)
    t_end = max(t_mid + 30.0, total_sec - 8.5)
    print(f"[CTA SCHEDULE] Single side pop-up @ {t_mid:.1f}s | Center end card @ {t_end:.1f}s", flush=True)

    ass_esc = ass_path.resolve().as_posix().replace(":", r"\:").replace("'", r"\'")
    sub_filter = f"subtitles='{ass_esc}'"

    v_filter = (
        f"[0:v]{sub_filter}[vsub];"
        f"[vsub][3:v]overlay=x=W-w-26:y=(H-h)/2:eof_action=pass[vc1];"
        f"[vc1][4:v]overlay=x=(W-w)/2:y=(H-h)/2-45:eof_action=pass[vout];"
        f"[1:a]loudnorm=I=-16:TP=-1.5:LRA=11,asplit=2[vox_out][vox_sc];"
        f"[2:a]aresample=48000,aformat=channel_layouts=stereo,loudnorm=I=-16:TP=-1.5:LRA=11,"
        f"aloop=loop=-1:size=2e+09,atrim=0:{total_sec:.2f},"
        f"volume={bgm_vol:.3f},afade=t=in:st=0:d=1.5,afade=t=out:st={max(0, total_sec-3):.2f}:d=3[bgm_raw];"
        f"[bgm_raw][vox_sc]sidechaincompress=threshold=0.08:ratio=1.8:attack=80:release=450[bgm_duck];"
        f"[vox_out][bgm_duck]amix=inputs=2:duration=first:dropout_transition=2:normalize=0[aout]"
    )

    run_cmd([
        "ffmpeg", "-y",
        "-i", str(master_v),
        "-i", str(master_voice),
        "-i", str(bgm_path),
        "-itsoffset", f"{t_mid:.2f}", "-i", str(side_mov),
        "-itsoffset", f"{t_end:.2f}", "-i", str(end_mov),
        "-filter_complex", v_filter,
        "-map", "[vout]", "-map", "[aout]",
        "-c:v", "libx264", "-profile:v", "high", "-level", "4.1",
        "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
        "-c:a", "aac", "-b:a", "192k",
        "-shortest", "-movflags", "+faststart",
        str(final_mp4),
    ], label="final master render (subs + animated CTAs + ducked BGM)")


# =====================================================================
# STAGE 5: HEADLESS YOUTUBE UPLOAD + THUMBNAIL
# =====================================================================
def upload_to_youtube(mp4_path, thumb_jpg, title, description, tags, privacy="unlisted"):
    from googleapiclient.discovery import build
    from googleapiclient.http import MediaFileUpload

    creds = _build_youtube_credentials()
    yt = build("youtube", "v3", credentials=creds)

    body = {
        "snippet": {"title": title[:100], "description": description[:5000], "tags": tags[:15], "categoryId": "24"},
        "status": {"privacyStatus": privacy, "selfDeclaredMadeForKids": False},
    }
    if privacy == "public" and _PUBLISH_AT_ET and _PUBLISH_AT_ET.lower() not in ("now", "none", "immediate", "off"):
        publish_at_utc = _compute_next_publish_at_utc(_PUBLISH_AT_ET)
        if publish_at_utc:
            body["status"]["privacyStatus"] = "private"
            body["status"]["publishAt"] = publish_at_utc
            print(f"  [YOUTUBE SCHEDULE] Holding as private until {publish_at_utc} ({_PUBLISH_AT_ET} America/New_York)", flush=True)
        else:
            print(f"  [YOUTUBE SCHEDULE] Within late grace window of {_PUBLISH_AT_ET} ET — publishing immediately as public!", flush=True)
    media = MediaFileUpload(str(mp4_path), mimetype="video/mp4", resumable=True, chunksize=8 * 1024 * 1024)
    req = yt.videos().insert(part="snippet,status", body=body, media_body=media)
    resp = None
    while resp is None:
        status, resp = req.next_chunk()
        if status:
            print(f"  [YOUTUBE UPLOAD] {int(status.progress() * 100)}%", flush=True)

    vid = resp["id"]
    yt_base = "https" + "://www.youtube.com/watch?v="
    print(f"[YOUTUBE] Uploaded ({privacy}): {yt_base}{vid}", flush=True)

    if thumb_jpg and Path(thumb_jpg).exists():
        try:
            yt.thumbnails().set(videoId=vid, media_body=MediaFileUpload(str(thumb_jpg), mimetype="image/jpeg")).execute()
            print("[YOUTUBE] Custom 1280x720 thumbnail uploaded!", flush=True)
        except Exception as te:
            print(f"[YOUTUBE WARN] Thumbnail upload skipped: {te}", flush=True)

    if _ACTIVE_PINNED_COMMENT:
        try:
            yt.commentThreads().insert(
                part="snippet",
                body={"snippet": {"videoId": vid, "topLevelComment": {"snippet": {"textOriginal": _ACTIVE_PINNED_COMMENT}}}},
            ).execute()
            print(f"  [YOUTUBE COMMENT POSTED] Pin in Studio: {_ACTIVE_PINNED_COMMENT}", flush=True)
        except Exception as ce:
            print(f"  [PIN THIS COMMENT IN STUDIO] {_ACTIVE_PINNED_COMMENT} (auto-post skipped: {ce})", flush=True)
    return vid


def main():
    parser = argparse.ArgumentParser(description=f"{SERIES_NAME} Automated Long-Form Runner (v3.0)")
    parser.add_argument("--queue", default="queue.json")
    parser.add_argument("--episode-id", default="")
    parser.add_argument("--privacy", default="unlisted", choices=["unlisted", "public", "private"])
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--regen", action="store_true", help="Ignore cached episode.json and regenerate fresh script")
    parser.add_argument("--init-sheet-only", action="store_true")
    parser.add_argument("--publish-at-et", default=os.getenv("PUBLISH_AT_ET", "").strip())
    args = parser.parse_args()
    global _PUBLISH_AT_ET, _ACTIVE_EPISODE_CONTEXT
    _PUBLISH_AT_ET = (args.publish_at_et or "").strip()

    queue_path = Path(args.queue)
    sheets_svc = None
    sheet_row_num = None
    local_queue = None
    target = None

    if not args.init_sheet_only:
        run_preflight_checks(dry_run=args.dry_run)

    if GOOGLE_SHEET_ID:
        print(f"[QUEUE] Reading Google Sheet ({GOOGLE_SHEET_ID} -> tab '{GOOGLE_SHEET_TAB}')...", flush=True)
        if args.init_sheet_only:
            svc = _get_sheets_service()
            _ensure_sheet_tab_and_seed(svc, GOOGLE_SHEET_ID, GOOGLE_SHEET_TAB, queue_path)
            print("[SHEETS] Tab ready & seeded!")
            return
        sheets_svc, target, sheet_row_num = load_next_from_sheet(
            GOOGLE_SHEET_ID, GOOGLE_SHEET_TAB, args.episode_id, queue_path
        )
    else:
        print(f"[QUEUE] GOOGLE_SHEET_ID not set — reading local {queue_path}...", flush=True)
        local_queue = json.loads(queue_path.read_text(encoding="utf-8"))
        for item in local_queue:
            if args.episode_id:
                if item["id"] == args.episode_id:
                    target = item
                    break
            elif item.get("status", "pending") == "pending":
                target = item
                break

    if not target:
        print("[IDLE] No pending topics found. Add a row with status='pending' in your Sheet and wait for the next run.")
        return

    ep_id = target["id"]
    effective_privacy = target.get("privacy") if target.get("privacy") in ("unlisted", "public", "private") else args.privacy
    uni_slug, uni_prof = resolve_universe_profile(target.get("franchise", ""), target.get("title", ""))
    wiki_base = uni_prof.get("wiki") or resolve_wiki_base(target.get("franchise", ""))
    print(f"[UNIVERSE] Matched '{uni_slug}' ({uni_prof['display']}) | Font: {uni_prof['font']} | Theme: {uni_prof['tag']}", flush=True)
    _ACTIVE_EPISODE_CONTEXT = f"{target.get('id','')} {target.get('franchise','')} {target.get('title','')}"
    print(f"\n=== STARTING {SERIES_NAME}: {ep_id} | {target['title']} (privacy={effective_privacy}) ===", flush=True)

    work_dir = Path("build") / ep_id
    cards_dir, scenes_dir = work_dir / "cards", work_dir / "scenes"
    audio_dir, segs_dir = work_dir / "audio", work_dir / "segments"
    out_dir = Path("output") / ep_id
    local_comics_dir = Path("episodes") / ep_id / "comics"
    for d in (cards_dir, scenes_dir, audio_dir, segs_dir, out_dir):
        d.mkdir(parents=True, exist_ok=True)

    prebuilt = Path("episodes") / ep_id / "episode.json"
    if prebuilt.exists() and not (args.regen or os.getenv("FORCE_REGEN", "").strip().lower() in ("1", "true", "yes")):
        print(f"[STAGE 1] Using prebuilt script: {prebuilt}", flush=True)
        ep_data = json.loads(prebuilt.read_text(encoding="utf-8"))
        for _ci, _ch in enumerate(ep_data.get("chapters") or []):
            _ch["title"] = _sanitize_chapter_title(_ch.get("title", ""), _ci)
    else:
        print(f"[STAGE 1] Auto-scripting beat-synced {SERIES_NAME} episode via Gemini...", flush=True)
        ep_data = generate_episode_script(target)
        prebuilt.parent.mkdir(parents=True, exist_ok=True)
        prebuilt.write_text(json.dumps(ep_data, indent=2, ensure_ascii=False), encoding="utf-8")

    video_segments, audio_segments, chapter_timestamps, beat_records = [], [], [], []
    used_comic_urls = set()
    visual_stats = {"comic": 0, "ai": 0}
    timeline_sec, motion_idx = 0.0, 0

    total_ai_beats = sum(
        1 for ch in ep_data.get("chapters", []) for b in normalize_chapter_beats(ch)
        if (b.get("visual") or {}).get("mode", "ai") != "comic"
    )
    if total_ai_beats <= 24:
        ai_w, ai_h, ai_steps = 1280, 720, 6
    elif total_ai_beats <= 36:
        ai_w, ai_h, ai_steps = 1152, 648, 5
    else:
        ai_w, ai_h, ai_steps = 1024, 576, 5
    print(f"[FLUX BUDGET] {total_ai_beats} AI beats -> {ai_w}x{ai_h} @ {ai_steps} steps (tuned for <7k neurons)", flush=True)
    for ch_idx, ch in enumerate(ep_data["chapters"]):
        ch_id, ch_title = ch["id"], ch["title"]
        chapter_timestamps.append(f"{fmt_timestamp(timeline_sec)} {ch_title}")

        if ch_idx > 0:
            card_dur = 2.2
            card_png = cards_dir / f"{ch_id}_card.png"
            card_mp4 = segs_dir / f"{ch_id}_card.mp4"
            card_sil = audio_dir / f"{ch_id}_card_sil.wav"
            render_chapter_card(ch_idx, ch_title, card_png, prof=uni_prof)
            render_card_clip(card_png, card_dur, card_mp4)
            run_cmd([
                "ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=48000:cl=stereo",
                "-t", f"{card_dur:.3f}", "-c:a", "pcm_s16le", str(card_sil),
            ], label="card silence")
            video_segments.append(card_mp4)
            audio_segments.append(card_sil)
            timeline_sec += card_dur

        beats = normalize_chapter_beats(ch)
        print(f"[CHAPTER {ch_idx}] {ch_title} ({len(beats)} synced beats)", flush=True)

        for b_i, beat in enumerate(beats, 1):
            b_tag = f"{ch_id}_b{b_i:02d}"
            b_wav = audio_dir / f"{b_tag}.wav"
            pad_s = 0.14 if ch_idx == 0 else 0.22
            b_dur = synthesize_beat_audio(b_tag, beat["narration"], audio_dir, b_wav, pad_sec=pad_s)
            audio_segments.append(b_wav)

            beat_records.append((timeline_sec, timeline_sec + max(0.3, b_dur - pad_s * 0.5), beat["narration"]))

            jpg_p = scenes_dir / f"{b_tag}.jpg"
            src_kind = "cached"
            if isinstance(beat.get("visual"), dict) and beat["visual"].get("mode") == "ai":
                    # Connect ~1/3 of non-comic beats (including Beat 1) to real franchise stills matching the spoken narration
                    if (ch_idx == 0 and b_i in (1, 4)) or (ch_idx > 0 and b_i in (1, 4, 7)):
                        narr_txt = beat.get("narration", "")
                        # Extract Proper-Noun character/place entities (e.g., "Paul Atreides", "Arrakis", "Chani", "Bene Gesserit")
                        ents = re.findall(r"\b[A-Z][a-z]+(?:\s+(?:II|III|IV|of\s+[A-Z][a-z]+|[A-Z][a-z]+)){0,2}\b", narr_txt)
                        stop = {"The", "This", "That", "When", "While", "Without", "Because", "During", "Following", "Welcome", "Drop", "Make", "Our", "Yet", "His", "Her", "Their", "These", "Into", "From", "Part", "Three", "Twenty", "Year", "Golden", "Path", "Holy", "War", "Vault", "Network", "Fans", "Assemble", "Denis", "Villeneuve", "Frank", "Herbert", "IMAX"}
                        stop = set(stop) | {"By", "In", "On", "At", "To", "Of", "As", "Up", "Or", "So", "If", "For", "From", "Into", "Onto", "Over", "Under", "With", "Without", "Within", "Through", "Across", "Behind", "Beyond", "During", "Despite", "Before", "After", "Between", "Among", "Around", "Against", "About", "Above", "Below", "Because", "Although", "However", "Meanwhile", "Instead", "Finally", "Suddenly", "Ultimately", "Today", "Tonight", "Now", "Then", "Once", "Still", "Even", "Just", "Only", "Yet", "But", "And", "The", "This", "That", "These", "Those", "Every", "Each", "Both", "Some", "Many", "Most", "More", "All", "Any", "Neither", "Either", "When", "Where", "While", "What", "Which", "Who", "Why", "How", "Here", "There", "His", "Her", "Its", "Our", "Your", "Their", "They", "He", "She", "We", "You", "Let"}
                        picked = next((e for e in ents if e not in stop and not any(w in stop for w in e.split()) and len(e) >= 4), "")
                        if picked:
                            beat["visual"] = {
                                "mode": "comic",
                                "comic_query": f"{picked}" if bool(target.get("use_comics", True)) else f"{picked} {uni_prof['display']}",
                                "wiki_page": picked,
                                "label": f"{uni_prof['display'].upper()} • {picked.upper()}",
                                "fallback_prompt": beat["visual"].get("prompt", ""),
                            }
            if not (jpg_p.exists() and jpg_p.stat().st_size > 15000):
                src_kind = build_scene_visual(beat["visual"], jpg_p, wiki_base, used_comic_urls, local_comics_dir, width=ai_w, height=ai_h, steps=ai_steps, prefer_tmdb=(not bool(target.get("use_comics", True))), fallback_media_title=target.get("title", ""))
                print(f"  [BEAT {b_tag}] {b_dur:.1f}s -> {src_kind}", flush=True)
                time.sleep(0.5)
            is_comic_frame = src_kind.startswith("comic")
            visual_stats["comic" if is_comic_frame else "ai"] += 1

            seg_mp4 = segs_dir / f"{b_tag}.mp4"
            render_smooth_motion_clip(jpg_p, b_dur, seg_mp4, motion_idx=motion_idx, is_comic=is_comic_frame)
            video_segments.append(seg_mp4)
            motion_idx += 1
            timeline_sec += b_dur

    print(f"[VISUAL MIX] Real Comic Art: {visual_stats['comic']} | FLUX.2 AI: {visual_stats['ai']}", flush=True)

    ass_path = work_dir / f"{ep_id}_movie.ass"
    srt_path = out_dir / f"{ep_id}_subtitles.srt"
    write_movie_subtitles(beat_records, ass_path, srt_path)

    thumb_raw = scenes_dir / "thumb_bg.jpg"
    thumb_prompt = ep_data.get("thumbnail_prompt") or "Silver-masked monarch overlooking a fractured sci-fi planet"
    generate_flux_frame(thumb_prompt, thumb_raw, width=1280, height=720, steps=8)
    thumb_jpg = out_dir / f"{ep_id}_thumbnail.jpg"
    thumb_text = ep_data.get("thumbnail_text") or target.get("thumbnail_text") or SERIES_NAME
    render_youtube_thumbnail(thumb_raw, thumb_text, thumb_jpg, slug=uni_slug, prof=uni_prof, ep_title=ep_data.get("title", ""), franchise=target.get("franchise", ""))
    print(f"[THUMBNAIL] Built high-CTR thumbnail -> {thumb_jpg}", flush=True)

    cta_pngs = render_cta_overlay_pngs(work_dir, slug=uni_slug, prof=uni_prof)

    v_list, a_list = work_dir / "v_concat.txt", work_dir / "a_concat.txt"
    v_list.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in video_segments), encoding="utf-8")
    a_list.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in audio_segments), encoding="utf-8")

    master_v, master_voice = work_dir / "master_video.mp4", work_dir / "master_voice.wav"
    run_cmd(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(v_list), "-c", "copy", str(master_v)], "concat v")
    run_cmd(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(a_list), "-c", "copy", str(master_voice)], "concat a")

    bgm_path, bgm_vol = resolve_universe_bgm(uni_slug, uni_prof, Path("assets/bgm"), timeline_sec, work_dir)
    globals()["_ACTIVE_BGM_NAME"] = Path(bgm_path).name if bgm_path else ""
    final_mp4 = out_dir / f"{ep_id}_1080p.mp4"
    finalize_master_with_subs_and_ctas(
        master_v, master_voice, bgm_path, bgm_vol, ass_path, cta_pngs, timeline_sec, final_mp4
    )

    actual_dur = probe_duration(final_mp4)
    chapters_txt = "\n".join(chapter_timestamps)
    full_desc = (
        f"{ep_data['description']}\n\n"
        f"CHAPTERS:\n{chapters_txt}\n\n"
        f"Subscribe to {CHANNEL_NAME} for daily '{SERIES_NAME}' deep dives (12:28 PM ET) "
        f"and daily 60-second multiverse breakdowns.\n"
        f"Comic artwork is used for commentary, lore education, and analysis under Fair Use, "
        f"alongside original AI concept illustrations.{_active_music_credit_line()}\n\n"
        f"{' '.join(ep_data.get('hashtags', []))}"
    )
    full_desc = enforce_fan_vault_branding(full_desc)
    ep_data["title"] = enforce_fan_vault_branding(ep_data.get("title", ""))
    ep_data["tags"] = [enforce_fan_vault_branding(t) for t in ep_data.get("tags", []) if "tva" not in t.lower()]
    (out_dir / "youtube_description.txt").write_text(full_desc, encoding="utf-8")
    print(f"[STAGE 4 DONE] {final_mp4} ({actual_dur/60:.2f} min)\n{chapters_txt}", flush=True)

    if not args.dry_run:
        vid = upload_to_youtube(final_mp4, thumb_jpg, ep_data["title"], full_desc, ep_data.get("tags", []), privacy=effective_privacy)
        yt_url = "https" + f"://www.youtube.com/watch?v={vid}"
        pub_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

        if sheets_svc is not None and sheet_row_num is not None:
            mark_sheet_row_published(sheets_svc, GOOGLE_SHEET_ID, GOOGLE_SHEET_TAB, sheet_row_num, ep_id, effective_privacy, yt_url, pub_utc)
        elif local_queue is not None:
            target["status"] = "published"
            target["privacy"] = effective_privacy
            target["youtube_id"] = vid
            target["youtube_url"] = yt_url
            target["published_utc"] = pub_utc
            queue_path.write_text(json.dumps(local_queue, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            print(f"[QUEUE UPDATED] Marked {ep_id} as published ({vid})", flush=True)


if __name__ == "__main__":
    main()
