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

FPS = 24
WIDTH, HEIGHT = 1920, 1080

SERIES_NAME = os.getenv("SERIES_NAME", "THE TVA FILES").strip() or "THE TVA FILES"
CHANNEL_NAME = os.getenv("CHANNEL_NAME", "FANS ASSEMBLE NETWORK").strip() or "FANS ASSEMBLE NETWORK"

CF_ACCOUNT_ID = os.getenv("CF_LONGFORM_ACCOUNT_ID", "").strip()
CF_API_TOKEN = os.getenv("CF_LONGFORM_API_TOKEN", "").strip()
CF_FLUX2_MODEL = os.getenv("CF_FLUX2_MODEL", "@cf/black-forest-labs/flux-2-klein-4b").strip()
CF_FLUX1_MODEL = os.getenv("CF_FLUX1_MODEL", "@cf/black-forest-labs/flux-1-schnell").strip()

COMICVINE_API_KEY = os.getenv("COMICVINE_API_KEY", "").strip()
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "").strip()
GEMINI_MODELS = [
    m.strip()
    for m in os.getenv(
        "GEMINI_MODELS",
        "gemini-2.5-flash,gemini-2.5-flash-lite,gemini-2.5-pro,gemini-2.0-flash",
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
    ", IMAX 16:9 theatrical live-action cinema frame, 35mm film grain, "
    "dramatic volumetric lighting, ultra-detailed textures, photorealistic, "
    "clean full-bleed uncluttered cinematography"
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


def sanitize_tts_text(text):
    """Fix acronyms & Marvel comic proper nouns so Chirp 3: HD pronounces them cleanly."""
    t = re.sub(r"\b(Earth|Universe|Dimension)-(\d+)\b", r"\1 \2", text)
    pronunciations = [
        (r"\bF\.A\.N\.", "F A N"),
        (r"\bTVA\b", "T V A"),
        (r"\bMCU\b", "M C U"),
        (r"\bS\.H\.I\.E\.L\.D\.", "SHIELD"),
        (r"\bDoomstadt\b", "Doom-stat"),
        (r"\bThor Corps\b", "Thor Core"),
        (r"\bTechnopolis\b", "Tek-nop-oh-lis"),
        (r"\bDossier\b", "File"),
    ]
    for pat, rep in pronunciations:
        t = re.sub(pat, rep, t)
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
    if style == "display":
        candidates = [
            str(fonts_dir / "Anton-Regular.ttf"),
            str(fonts_dir / "BebasNeue-Regular.ttf"),
            "/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Black.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        ]
    elif style == "bold":
        candidates = [
            "/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Bold.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
        ]
    else:
        candidates = [
            "/usr/share/fonts/truetype/roboto/unhinted/RobotoTTF/Roboto-Medium.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        ]
    for p in candidates:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, size)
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

    yt_scope = "https" + "://[www.googleapis.com/auth/youtube.upload](https://www.googleapis.com/auth/youtube.upload)"
    token_uri = "https" + "://[oauth2.googleapis.com/token](https://oauth2.googleapis.com/token)"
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

    sheets_scope = "https" + "://[www.googleapis.com/auth/spreadsheets](https://www.googleapis.com/auth/spreadsheets)"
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
        base = "https" + "://[generativelanguage.googleapis.com/v1beta/models](https://generativelanguage.googleapis.com/v1beta/models)"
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
        else """4. BEAT-BY-BEAT WIDESCREEN FLUX.2 VISUAL SYNC:
   - EVERY beat pairs ONE spoken line (`narration`) with the EXACT `visual`:
     `{"mode": "ai", "prompt": "Detailed positive-only IMAX live-action scene description (avoid violent verbs)"}`."""
    )

    prompt = f"""You are the head documentary writer for '{CHANNEL_NAME}' creating an 8.5-to-9.5 minute episode of '{SERIES_NAME}' titled:
"{queue_item['title']}"
Franchise / Universe: {queue_item.get('franchise', 'Cinema & Sci-Fi')}
Core Angle & Canon Notes: {queue_item.get('angle', 'Explore the deepest canon lore and build a sharp theory payoff.')}

RULES (STRICT):
1. 70/30 LORE-TO-THEORY FORMULA:
   - Chapters 0-3 (70%): Deep, searchable comic/book/film canon lore answering what fans are actively searching for.
   - Chapter 4 (30%): A sharp theory payoff + topic-specific comment-bait question + tight subscribe CTA to '{SERIES_NAME}' on {CHANNEL_NAME}.
2. HIGH-RETENTION OPENING HOOK + FAST VISUAL PACING (42-48 TOTAL BEATS):
   - Chapter 0 (Cold Hook, 8-9 SHORT punchy beats, 14-20 words per beat so visuals cut every 4-5 seconds!):
     * Beat 1 MUST deliver an unforgettable visual + jaw-dropping claim in the very first 3 seconds (ZERO greeting or intro).
     * Stack 4 hook layers: Bold Claim + Specific Number + Verifiable Canon Proof + Clear Mystery Payoff promise.
   - Chapters 1-4 (8-10 beats per chapter, 24-34 words per beat so visuals cut every 6-9 seconds, total ~1,300-1,450 words so video exceeds 8:30):
     * Every chapter closes the previous chapter's question while immediately opening a deeper mystery.
3. NATURAL SPOKEN ENGLISH:
   - Write fluid documentary sentences. ALWAYS write universe numbers with a SPACE ("Earth 616", never "Earth-616").
   - Refer to the series as "{SERIES_NAME}" (never say "Dossier").
{visual_rule}
5. Output a punchy 2-to-4 word ALL-CAPS `thumbnail_text` and one ultra-dramatic `thumbnail_prompt` (main subject on the right, moody negative space on the left for bold display typography).

Return STRICT JSON:
{{
  "id": "{queue_item['id']}",
  "title": "{queue_item['title']}",
  "thumbnail_text": "{queue_item.get('thumbnail_text') or '2-4 ALL-CAPS WORDS'}",
  "thumbnail_prompt": "Ultra-dramatic wide hero shot with subject on right and dark moody space on left",
  "description": "3-sentence SEO curiosity summary",
  "tags": ["tag1", "tag2", "tag3", "tag4", "tag5", "tag6", "tag7", "tag8"],
  "hashtags": ["#Tag1", "#Tag2", "#Tag3", "#Tag4"],
  "chapters": [
    {{
      "id": "ch00_hook",
      "title": "Short Chapter Title",
      "beats": [
        {{
          "narration": "One punchy hook sentence matching the exact image.",
          "visual": {{"mode": "ai", "prompt": "Detailed live-action scene matching this exact sentence"}}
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
            if model in tried:
                continue
            tried.add(model)
            url = f"{api_base}/{model}:generateContent?key={GEMINI_API_KEY}"
            payload = {
                "contents": [{"parts": [{"text": prompt}]}],
                "generationConfig": {"temperature": 0.7, "responseMimeType": "application/json"},
            }
            try:
                r = requests.post(url, json=payload, timeout=120)
                if r.status_code != 200:
                    last_err = f"{model} HTTP {r.status_code}: {r.text[:250]}"
                    print(f"[SCRIPT WARN] {last_err}", flush=True)
                    continue
                raw_text = r.json()["candidates"][0]["content"]["parts"][0]["text"]
                ep_data = _parse_json_response(raw_text)
                if len(ep_data.get("chapters", [])) >= 4:
                    print(f"[SCRIPT OK] Generated beat-synced script via {model}", flush=True)
                    return ep_data
            except Exception as e:
                last_err = f"{model}: {e}"
                print(f"[SCRIPT WARN] {last_err}", flush=True)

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
                "resources": "issue,story_arc,volume,character",
                "limit": 8,
            },
            timeout=20,
        )
        if r.status_code != 200:
            return None, ""
        for item in (r.json().get("results") or []):
            img_obj = item.get("image") or {}
            img_url = img_obj.get("super_url") or img_obj.get("original_url") or img_obj.get("medium_url") or ""
            if not img_url or "question_mark" in img_url or "blank" in img_url or img_url in used_urls:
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
                if not img_url or img_url.lower().endswith((".svg", ".gif")) or img_url in used_urls:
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
    ]
    cleaned = prompt
    for pat, rep in replacements:
        cleaned = re.sub(pat, rep, cleaned, flags=re.IGNORECASE)
    return cleaned


def generate_flux_frame(prompt, out_jpg, width=1024, height=576):
    if not CF_ACCOUNT_ID or not CF_API_TOKEN:
        raise RuntimeError("Missing CF_LONGFORM_ACCOUNT_ID or CF_LONGFORM_API_TOKEN secrets.")

    headers = {"Authorization": f"Bearer {CF_API_TOKEN}"}
    clean_orig = prompt.strip().rstrip(".") + STYLE_SUFFIX
    clean_safe = _sanitize_flagged_prompt(prompt).strip().rstrip(".") + STYLE_SUFFIX
    emergency_prompt = (
        "Wide atmospheric sci-fi citadel beneath fractured golden cosmic energy streams and twilight clouds"
        + STYLE_SUFFIX
    )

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
        out_jpg.parent.mkdir(parents=True, exist_ok=True)
        out_jpg.write_bytes(img_bytes)
        return True

    cf_base = "https" + f"://api.cloudflare.com/client/v4/accounts/{CF_ACCOUNT_ID}/ai/run"
    flux2_url = f"{cf_base}/{CF_FLUX2_MODEL}"
    flux2_prompts = [clean_orig]
    if clean_safe != clean_orig:
        flux2_prompts.append(clean_safe)
    flux2_prompts.append(emergency_prompt)

    for p_idx, p_text in enumerate(flux2_prompts):
        try:
            files = {
                "prompt": (None, p_text),
                "width": (None, str(width)),
                "height": (None, str(height)),
                "steps": (None, "4"),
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

    flux1_url = f"{cf_base}/{CF_FLUX1_MODEL}"
    for payload in (
        {"prompt": clean_safe, "steps": 4},
        {"prompt": clean_safe},
        {"prompt": emergency_prompt},
    ):
        try:
            r = requests.post(flux1_url, headers=headers, json=payload, timeout=90)
            if r.status_code == 200 and _save_response(r):
                return CF_FLUX1_MODEL
            print(f"  [FLUX WARN] {CF_FLUX1_MODEL} HTTP {r.status_code}: {r.text[:160]}", flush=True)
            if r.status_code == 429:
                time.sleep(5)
        except Exception as e:
            print(f"  [FLUX WARN] {CF_FLUX1_MODEL} error: {e}", flush=True)
            time.sleep(2)

    raise RuntimeError(f"All Cloudflare FLUX models failed for prompt: {prompt[:60]}")


def build_scene_visual(scene_spec, out_jpg, wiki_base, used_comic_urls, local_comics_dir):
    if isinstance(scene_spec, str):
        used = generate_flux_frame(scene_spec, out_jpg)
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
        img, credit = _fetch_from_comicvine(q, used_comic_urls)
        source_tag = "comicvine"
        if img is None:
            img, credit = _fetch_from_fandom_wiki(wiki_base, q, wp, used_comic_urls)
            source_tag = "fandom_wiki"

        if img is not None:
            compose_comic_showcase_frame(img, label or credit, out_jpg)
            return f"comic:{source_tag}"

        print(f"  [COMIC FALLBACK->FLUX] No hit for '{q}', using AI fallback...", flush=True)
        fb = scene_spec.get("fallback_prompt") or scene_spec.get("prompt") or q
        used = generate_flux_frame(fb, out_jpg)
        return f"ai_fallback:{used.split('/')[-1]}"

    prompt = scene_spec.get("prompt") or scene_spec.get("fallback_prompt") or ""
    used = generate_flux_frame(prompt, out_jpg)
    return f"ai:{used.split('/')[-1]}"


# =====================================================================
# STAGE 3C: TVA CHAPTER CARDS, HIGH-CTR THUMBNAIL & ANIMATED CTA CARDS
# =====================================================================
def render_chapter_card(ch_index, ch_title, out_png):
    img = Image.new("RGB", (WIDTH, HEIGHT), (10, 11, 16))
    draw = ImageDraw.Draw(img)
    for y in range(HEIGHT):
        dist = abs(y - HEIGHT / 2) / (HEIGHT / 2)
        amber = int(18 * (1 - dist * 0.8))
        draw.line([(0, y), (WIDTH, y)], fill=(12 + amber, 11 + amber // 2, 15))

    for y in range(0, HEIGHT, 6):
        draw.line([(0, y), (WIDTH, y)], fill=(18, 16, 20))

    draw.rectangle([(156, 398), (174, 682)], fill=(255, 146, 34))
    draw.line([(216, 488), (1180, 488)], fill=(255, 168, 46), width=3)

    draw.text(
        (220, 420),
        f"{SERIES_NAME.upper()}  //  FILE 0{ch_index}",
        font=_find_font(36, style="bold"),
        fill=(255, 168, 46),
    )
    words, lines, cur = ch_title.upper().split(), [], ""
    for w in words:
        test = f"{cur} {w}".strip()
        if len(test) > 26 and cur:
            lines.append(cur)
            cur = w
        else:
            cur = test
    if cur:
        lines.append(cur)
    y_pos = 514
    f_title = _find_font(94, style="display")
    for ln in lines[:2]:
        draw.text((220, y_pos), ln, font=f_title, fill=(248, 246, 240))
        y_pos += 102
    draw.text((220, max(y_pos + 18, 650)), CHANNEL_NAME.upper(), font=_find_font(26, style="regular"), fill=(170, 164, 156))
    out_png.parent.mkdir(parents=True, exist_ok=True)
    img.save(out_png, "PNG")


def render_youtube_thumbnail(bg_jpg, thumb_text, out_jpg):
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

    overlay = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
    odraw = ImageDraw.Draw(overlay)
    for x in range(int(TW * 0.72)):
        alpha = int(232 * (1.0 - (x / (TW * 0.72)) ** 1.25))
        odraw.line([(x, 0), (x, TH)], fill=(8, 9, 14, alpha))
    for y in range(90):
        a = int(110 * (1.0 - y / 90.0))
        odraw.line([(0, y), (TW, y)], fill=(8, 9, 14, a))
        odraw.line([(0, TH - 1 - y), (TW, TH - 1 - y)], fill=(8, 9, 14, a))

    comp = Image.alpha_composite(base, overlay).convert("RGB")
    draw = ImageDraw.Draw(comp)

    f_tag = _find_font(30, style="bold")
    tag_txt = SERIES_NAME.upper()
    tb = draw.textbbox((0, 0), tag_txt, font=f_tag)
    tw_tag = tb[2] - tb[0]
    draw.rounded_rectangle([(50, 44), (50 + tw_tag + 48, 102)], radius=8, fill=(255, 146, 28))
    draw.text((74, 54), tag_txt, font=f_tag, fill=(12, 12, 16))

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

    font_sz = 148 if len(lines) <= 2 else 122
    f_big = _find_font(font_sz, style="display")
    line_step = int(font_sz * 1.06)
    y_pos = 160 if len(lines) <= 2 else 132

    for idx, ln in enumerate(lines):
        fill = (255, 206, 46) if idx == len(lines) - 1 else (255, 255, 255)
        draw.text((62, y_pos + 10), ln, font=f_big, fill=(0, 0, 0))
        draw.text((54, y_pos), ln, font=f_big, fill=fill, stroke_width=7, stroke_fill=(8, 10, 16))
        y_pos += line_step

    draw.rectangle([(54, min(y_pos + 14, TH - 46)), (310, min(y_pos + 22, TH - 38))], fill=(255, 146, 28))

    out_jpg.parent.mkdir(parents=True, exist_ok=True)
    comp.save(out_jpg, "JPEG", quality=94, optimize=True)


def render_cta_overlay_pngs(work_dir):
    W_CARD, H_CARD = 660, 108

    def _draw_sub_card(clicked=False, out_path=None):
        img = Image.new("RGBA", (W_CARD, H_CARD), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)
        d.rounded_rectangle([(4, 4), (W_CARD - 4, H_CARD - 4)], radius=24, fill=(14, 16, 24, 232), outline=(255, 158, 42, 230), width=3)
        d.ellipse([(22, 18), (94, 90)], fill=(255, 146, 28, 255))
        d.text((34, 34), "FAN", font=_find_font(28, style="display"), fill=(12, 12, 16, 255))
        d.text((112, 22), "FANS ASSEMBLE", font=_find_font(22, style="bold"), fill=(255, 255, 255, 255))
        d.text((112, 54), "LIKE  •  COMMENT  •  BELL", font=_find_font(16, style="regular"), fill=(200, 206, 220, 255))

        btn_fill = (44, 48, 60, 255) if clicked else (228, 28, 38, 255)
        btn_txt = "SUBSCRIBED  ✓" if clicked else "SUBSCRIBE"
        btn_outline = (255, 206, 56, 255) if clicked else (255, 80, 80, 255)
        d.rounded_rectangle([(394, 22), (636, 86)], radius=30, fill=btn_fill, outline=btn_outline, width=2)
        f_btn = _find_font(24, style="bold")
        bb = d.textbbox((0, 0), btn_txt, font=f_btn)
        tw, th = bb[2] - bb[0], bb[3] - bb[1]
        d.text((394 + (242 - tw) // 2, 22 + (64 - th) // 2 - 2), btn_txt, font=f_btn, fill=(255, 255, 255, 255))
        img.save(out_path, "PNG")

    def _draw_comment_card(out_path):
        img = Image.new("RGBA", (W_CARD, H_CARD), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)
        d.rounded_rectangle([(4, 4), (W_CARD - 4, H_CARD - 4)], radius=24, fill=(14, 16, 24, 232), outline=(255, 206, 56, 240), width=3)
        d.rounded_rectangle([(22, 22), (86, 86)], radius=18, fill=(255, 146, 28, 255))
        d.text((40, 30), "?", font=_find_font(44, style="display"), fill=(12, 12, 16, 255))
        d.text((106, 20), "DROP YOUR THEORY BELOW!", font=_find_font(26, style="bold"), fill=(255, 206, 56, 255))
        d.text((106, 56), "LIKE & SUBSCRIBE FOR NEXT WEEK'S FILE", font=_find_font(17, style="regular"), fill=(240, 242, 248, 255))
        img.save(out_path, "PNG")

    p_sub1 = work_dir / "cta_sub_1.png"
    p_sub2 = work_dir / "cta_sub_2.png"
    p_cmt = work_dir / "cta_comment.png"
    _draw_sub_card(clicked=False, out_path=p_sub1)
    _draw_sub_card(clicked=True, out_path=p_sub2)
    _draw_comment_card(p_cmt)
    return p_sub1, p_sub2, p_cmt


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
def resolve_universe_bgm(franchise_str, bgm_root, total_sec, build_dir):
    low = (franchise_str or "").lower()
    if any(k in low for k in ("marvel", "mcu", "avengers", "x-men", "spider", "doom", "loki")):
        bucket = "marvel"
    elif any(k in low for k in ("dc", "batman", "superman", "gotham", "justice")):
        bucket = "dc"
    elif any(k in low for k in ("star wars", "jedi", "sith", "mandalorian")):
        bucket = "starwars"
    elif any(k in low for k in ("dune", "godzilla", "monsterverse", "sci-fi", "avatar", "alien")):
        bucket = "scifi"
    else:
        bucket = "default"

    for d in (bgm_root / bucket, bgm_root / "default", bgm_root):
        if d.exists():
            tracks = sorted(list(d.glob("*.mp3")) + list(d.glob("*.wav")) + list(d.glob("*.m4a")))
            if tracks:
                print(f"[BGM] Universe '{bucket}' matched -> {tracks[0]}", flush=True)
                return tracks[0], 0.13

    print(f"[BGM] No track in assets/bgm/{bucket}/ yet — generating cinematic dark underscore pad...", flush=True)
    pad_wav = build_dir / "cinema_pad.wav"
    run_cmd([
        "ffmpeg", "-y",
        "-f", "lavfi", "-i", f"sine=frequency=55:sample_rate=48000:duration={total_sec:.1f}",
        "-f", "lavfi", "-i", f"sine=frequency=110:sample_rate=48000:duration={total_sec:.1f}",
        "-f", "lavfi", "-i", f"sine=frequency=164.81:sample_rate=48000:duration={total_sec:.1f}",
        "-f", "lavfi", "-i", f"anoisesrc=color=pink:amplitude=0.03:sample_rate=48000:duration={total_sec:.1f}",
        "-filter_complex",
        "[0:a]volume=0.22[a0];"
        "[1:a]volume=0.12,tremolo=f=0.25:d=0.45[a1];"
        "[2:a]volume=0.07,tremolo=f=0.18:d=0.55[a2];"
        "[3:a]lowpass=f=240[a3];"
        "[a0][a1][a2][a3]amix=inputs=4:normalize=0,lowpass=f=420,aformat=channel_layouts=stereo[out]",
        "-map", "[out]", "-c:a", "pcm_s16le", str(pad_wav),
    ], label="synth cinema pad")
    return pad_wav, 0.24


def finalize_master_with_subs_and_ctas(
    master_v, master_voice, bgm_path, bgm_vol, ass_path, cta_pngs, total_sec, final_mp4
):
    p_sub1, p_sub2, p_cmt = cta_pngs
    t_mid = max(40.0, min(total_sec * 0.36, total_sec - 40.0))
    t_end = max(t_mid + 12.0, total_sec - 24.0)
    png_t = f"{total_sec + 2.0:.1f}"

    ass_esc = ass_path.resolve().as_posix().replace(":", r"\:").replace("'", r"\'")
    sub_filter = f"subtitles='{ass_esc}'"

    def _slide_x(t0, t_hold_end):
        return (
            f"if(lt(t,{t0:.2f}),W,"
            f"if(lt(t,{t0+0.45:.2f}),W-(w+44)*(t-{t0:.2f})/0.45,"
            f"if(lt(t,{t_hold_end:.2f}),W-w-44,"
            f"if(lt(t,{t_hold_end+0.45:.2f}),(W-w-44)+(w+44)*(t-{t_hold_end:.2f})/0.45,W))))"
        )

    v_filter = (
        f"[0:v]{sub_filter}[vsub];"
        f"[vsub][3:v]overlay=x='{_slide_x(t_mid, t_mid+2.1)}':y=42:enable='between(t,{t_mid:.2f},{t_mid+2.12:.2f})':shortest=1[vc1];"
        f"[vc1][4:v]overlay=x='{_slide_x(t_mid-10.0, t_mid+5.2)}':y=42:enable='between(t,{t_mid+2.10:.2f},{t_mid+5.65:.2f})':shortest=1[vc2];"
        f"[vc2][5:v]overlay=x='{_slide_x(t_end, t_end+8.5)}':y=42:enable='between(t,{t_end:.2f},{t_end+9.0:.2f})':shortest=1[vout];"
        f"[1:a]loudnorm=I=-16:TP=-1.5:LRA=11[vox];"
        f"[2:a]aloop=loop=-1:size=2e+09,atrim=0:{total_sec:.2f},"
        f"volume={bgm_vol:.3f},afade=t=in:st=0:d=1.8,afade=t=out:st={max(0, total_sec-3):.2f}:d=3[bgm];"
        f"[vox][bgm]amix=inputs=2:duration=first:dropout_transition=2:normalize=0[aout]"
    )

    run_cmd([
        "ffmpeg", "-y",
        "-i", str(master_v),
        "-i", str(master_voice),
        "-i", str(bgm_path),
        "-loop", "1", "-t", png_t, "-i", str(p_sub1),
        "-loop", "1", "-t", png_t, "-i", str(p_sub2),
        "-loop", "1", "-t", png_t, "-i", str(p_cmt),
        "-filter_complex", v_filter,
        "-map", "[vout]", "-map", "[aout]",
        "-c:v", "libx264", "-profile:v", "high", "-level", "4.1",
        "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
        "-c:a", "aac", "-b:a", "192k",
        "-shortest", "-movflags", "+faststart",
        str(final_mp4),
    ], label="final master render (subs + CTAs + BGM)")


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

    return vid


def main():
    parser = argparse.ArgumentParser(description=f"{SERIES_NAME} Automated Long-Form Runner (v3.0)")
    parser.add_argument("--queue", default="queue.json")
    parser.add_argument("--episode-id", default="")
    parser.add_argument("--privacy", default="unlisted", choices=["unlisted", "public", "private"])
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--init-sheet-only", action="store_true")
    args = parser.parse_args()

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
    wiki_base = resolve_wiki_base(target.get("franchise", ""))
    print(f"\n=== STARTING {SERIES_NAME}: {ep_id} | {target['title']} (privacy={effective_privacy}) ===", flush=True)

    work_dir = Path("build") / ep_id
    cards_dir, scenes_dir = work_dir / "cards", work_dir / "scenes"
    audio_dir, segs_dir = work_dir / "audio", work_dir / "segments"
    out_dir = Path("output") / ep_id
    local_comics_dir = Path("episodes") / ep_id / "comics"
    for d in (cards_dir, scenes_dir, audio_dir, segs_dir, out_dir):
        d.mkdir(parents=True, exist_ok=True)

    prebuilt = Path("episodes") / ep_id / "episode.json"
    if prebuilt.exists():
        print(f"[STAGE 1] Using prebuilt script: {prebuilt}", flush=True)
        ep_data = json.loads(prebuilt.read_text(encoding="utf-8"))
    else:
        print(f"[STAGE 1] Auto-scripting beat-synced {SERIES_NAME} episode via Gemini...", flush=True)
        ep_data = generate_episode_script(target)
        prebuilt.parent.mkdir(parents=True, exist_ok=True)
        prebuilt.write_text(json.dumps(ep_data, indent=2, ensure_ascii=False), encoding="utf-8")

    video_segments, audio_segments, chapter_timestamps, beat_records = [], [], [], []
    used_comic_urls = set()
    visual_stats = {"comic": 0, "ai": 0}
    timeline_sec, motion_idx = 0.0, 0

    for ch_idx, ch in enumerate(ep_data["chapters"]):
        ch_id, ch_title = ch["id"], ch["title"]
        chapter_timestamps.append(f"{fmt_timestamp(timeline_sec)} {ch_title}")

        if ch_idx > 0:
            card_dur = 2.2
            card_png = cards_dir / f"{ch_id}_card.png"
            card_mp4 = segs_dir / f"{ch_id}_card.mp4"
            card_sil = audio_dir / f"{ch_id}_card_sil.wav"
            render_chapter_card(ch_idx, ch_title, card_png)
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
            if not (jpg_p.exists() and jpg_p.stat().st_size > 15000):
                src_kind = build_scene_visual(beat["visual"], jpg_p, wiki_base, used_comic_urls, local_comics_dir)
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
    generate_flux_frame(thumb_prompt, thumb_raw, width=1024, height=576)
    thumb_jpg = out_dir / f"{ep_id}_thumbnail.jpg"
    thumb_text = ep_data.get("thumbnail_text") or target.get("thumbnail_text") or SERIES_NAME
    render_youtube_thumbnail(thumb_raw, thumb_text, thumb_jpg)
    print(f"[THUMBNAIL] Built high-CTR thumbnail -> {thumb_jpg}", flush=True)

    cta_pngs = render_cta_overlay_pngs(work_dir)

    v_list, a_list = work_dir / "v_concat.txt", work_dir / "a_concat.txt"
    v_list.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in video_segments), encoding="utf-8")
    a_list.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in audio_segments), encoding="utf-8")

    master_v, master_voice = work_dir / "master_video.mp4", work_dir / "master_voice.wav"
    run_cmd(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(v_list), "-c", "copy", str(master_v)], "concat v")
    run_cmd(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(a_list), "-c", "copy", str(master_voice)], "concat a")

    bgm_path, bgm_vol = resolve_universe_bgm(target.get("franchise", ""), Path("assets/bgm"), timeline_sec, work_dir)
    final_mp4 = out_dir / f"{ep_id}_1080p.mp4"
    finalize_master_with_subs_and_ctas(
        master_v, master_voice, bgm_path, bgm_vol, ass_path, cta_pngs, timeline_sec, final_mp4
    )

    actual_dur = probe_duration(final_mp4)
    chapters_txt = "\n".join(chapter_timestamps)
    full_desc = (
        f"{ep_data['description']}\n\n"
        f"CHAPTERS:\n{chapters_txt}\n\n"
        f"Subscribe to {CHANNEL_NAME} for weekly '{SERIES_NAME}' deep dives "
        f"and daily 60-second multiverse breakdowns.\n"
        f"Comic artwork is used for commentary, lore education, and analysis under Fair Use, "
        f"alongside original AI concept illustrations.\n\n"
        f"{' '.join(ep_data.get('hashtags', []))}"
    )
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
