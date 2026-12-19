#!/usr/bin/env python3
"""
The F.A.N. Dossier — Hybrid Automated \$0/Month Long-Form YouTube Pipeline (v2.0)
- Pre-flight validates FFmpeg, Cloudflare, TTS, and YouTube OAuth in <3s before burning quota
- Reads/updates Google Sheet (`Longform_Queue` tab) with automatic fallback to `queue.json`
- Hybrid Visual Engine: Real Marvel/DC/Star Wars comic art (Fandom Wiki API) + 16:9 FLUX.2 AI
- 0.95 speakingRate on Chirp 3: HD (Charon) -> clears YouTube's 8:00 mid-roll threshold
- Locked FFmpeg timescale (-video_track_timescale 30000) across cards and Ken Burns clips
"""
import argparse
import base64
import datetime
import io
import json
import os
import re
import subprocess
import time
from pathlib import Path

import requests
from PIL import Image, ImageDraw, ImageFilter, ImageFont

FPS = 30
WIDTH, HEIGHT = 1920, 1080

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
TTS_SPEAKING_RATE = float(os.getenv("TTS_SPEAKING_RATE", "0.95"))

HTTP_HEADERS = {
    "User-Agent": "FansAssembleNetworkDossier/2.0 (Automated Lore Documentary)"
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
        raise RuntimeError(f"{label} failed:\n{res.stderr[-1000:]}")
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
    text = re.sub(r"\b(Earth|Universe|Dimension)-(\d+)\b", r"\1 \2", text)
    return re.sub(r"\s+", " ", text).strip()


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


def _find_font(size, bold=True):
    candidates = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        "/System/Library/Fonts/Supplemental/Arial Bold.ttf" if bold else "/System/Library/Fonts/Supplemental/Arial.ttf",
    ]
    for p in candidates:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, size)
            except Exception:
                pass
    return ImageFont.load_default()


# =====================================================================
# STAGE 0: PRE-FLIGHT AUTH & DEPENDENCY VERIFICATION (<3 SECONDS)
# =====================================================================
def _build_youtube_credentials():
    """Refresh YouTube OAuth token using its exact original scopes (prevents invalid_scope)."""
    from google.oauth2.credentials import Credentials
    from google.auth.transport.requests import Request as GoogleAuthRequest

    client_id = os.getenv("YT_CLIENT_ID", "").strip()
    client_secret = os.getenv("YT_CLIENT_SECRET", "").strip()
    refresh_token = os.getenv("YT_REFRESH_TOKEN", "").strip()
    if not (client_id and client_secret and refresh_token):
        raise RuntimeError("Missing YT_CLIENT_ID, YT_CLIENT_SECRET, or YT_REFRESH_TOKEN secrets.")

    creds = Credentials(
        token=None,
        refresh_token=refresh_token,
        token_uri="https://oauth2.googleapis.com/token",
        client_id=client_id,
        client_secret=client_secret,
    )
    creds.refresh(GoogleAuthRequest())
    return creds


def run_preflight_checks(dry_run=False):
    print("[PREFLIGHT] Verifying FFmpeg, Cloudflare, TTS, and YouTube auth...", flush=True)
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

    creds = service_account.Credentials.from_service_account_info(
        json.loads(sa_raw),
        scopes=["https://www.googleapis.com/auth/spreadsheets"],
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
# STAGE 1: SCRIPT GENERATOR (HOOK LADDER + OPEN/CLOSED LOOPS + HYBRID)
# =====================================================================
def _discover_gemini_models():
    try:
        r = requests.get(
            f"https://generativelanguage.googleapis.com/v1beta/models?key={GEMINI_API_KEY}",
            timeout=20,
        )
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


def generate_episode_script(queue_item):
    if not GEMINI_API_KEY:
        raise RuntimeError("GEMINI_API_KEY is required to auto-script pending queue items.")

    use_comics = bool(queue_item.get("use_comics", True))
    comic_rule = (
        """4. HYBRID VISUALS — REAL COMIC ART + WIDESCREEN FLUX.2 AI (32 to 38 total scenes):
   - Use a rich ~45% REAL COMIC / ~55% AI CINEMA mix (especially in Chapters 1-3 Lore sections).
   - Each item in `visual_prompts` MUST be a JSON object:
     * For real comic covers/panels/character art (use when citing comics, origins, issues, or Marvel/DC/Star Wars lore):
       {"mode": "comic", "comic_query": "Secret Wars 2015 Doctor Doom", "wiki_page": "Secret Wars (2015)", "label": "MARVEL COMICS • SECRET WARS (2015)", "fallback_prompt": "Detailed positive-only live-action FLUX prompt if comic lookup misses"}
     * For unfilmed MCU/movie scenes, dramatic hooks, and theory payoffs:
       {"mode": "ai", "prompt": "Detailed positive-only IMAX live-action scene description (avoid violent verbs)"}
   - Provide 4 scenes for Chapter 0 and 6-8 scenes each for Chapters 1-4."""
        if use_comics
        else """4. WIDESCREEN FLUX.2 VISUAL PROMPTS (32 to 38 total scenes):
   - Provide 4 scenes for Chapter 0 and 6-8 scenes each for Chapters 1-4 as objects:
     {"mode": "ai", "prompt": "Detailed positive-only IMAX live-action scene description (avoid violent verbs)"}"""
    )

    prompt = f"""You are the head documentary writer for 'Fans Assemble Network (F.A.N.)' creating a flagship 8.5-to-9.5 minute YouTube video titled:
"{queue_item['title']}"
Franchise / Universe: {queue_item.get('franchise', 'Cinema & Sci-Fi')}
Core Angle & Canon Notes: {queue_item.get('angle', 'Explore the deepest canon lore and build a sharp theory payoff.')}

RULES (STRICT):
1. 70/30 F.A.N. DOSSIER FORMULA:
   - First 70% (Chapters 0-3): Deep, accurate searchable comic/book/film lore answering what viewers are actively searching for.
   - Final 30% (Chapter 4): A sharp F.A.N. theory payoff + topic-specific comment-bait question + tight subscribe CTA.
2. 4-LAYER HOOK LADDER + OPEN & CLOSED LOOPS RETENTION CHAIN:
   - Chapter 0 (Cold Hook, ~160 words, ZERO greeting or logo intro): Stack 4 layers in the first 15 seconds:
     (1) Bold Claim contradicting what casual fans assume, (2) Specific Number ("3 hidden rules", "the 1 flaw"),
     (3) Verifiable Canon Proof (exact comic issue, book chapter, or confirmed scene), and (4) Clear Mystery Payoff promise.
   - Chapters 1-4 (~270-320 words each, total ~1,250-1,400 words so final video exceeds 8:30): Every chapter MUST close the previous chapter's burning question while immediately opening a deeper mystery that pulls the viewer forward.
3. NATURAL SPOKEN ENGLISH & TTS SAFETY:
   - Write fluid documentary prose with complete sentences and `[PAUSE]` markers between major beats.
   - ALWAYS write universe numbers with a SPACE, never a hyphen (e.g. "Earth 616", "Earth 10005").
{comic_rule}
5. Also output a 2-to-4 word ultra-bold `thumbnail_text` and one dramatic `thumbnail_prompt`.

Return STRICT JSON:
{{
  "id": "{queue_item['id']}",
  "title": "{queue_item['title']}",
  "thumbnail_text": "{queue_item.get('thumbnail_text') or '2-4 ALL-CAPS WORDS'}",
  "thumbnail_prompt": "Ultra-dramatic wide hero shot with subject on the right and dark moody negative space on the left for bold text",
  "description": "3-sentence SEO curiosity summary",
  "tags": ["tag1", "tag2", "tag3", "tag4", "tag5", "tag6", "tag7", "tag8"],
  "hashtags": ["#Tag1", "#Tag2", "#Tag3", "#Tag4"],
  "chapters": [
    {{
      "id": "ch00_hook",
      "title": "Short Chapter Title",
      "narration": "Full spoken text with [PAUSE] markers...",
      "visual_prompts": [
        {{"mode": "ai", "prompt": "scene 1..."}},
        {{"mode": "comic", "comic_query": "Secret Wars 2015", "wiki_page": "Battleworld", "label": "MARVEL COMICS • SECRET WARS", "fallback_prompt": "fallback scene..."}}
      ]
    }}
  ]
}}"""

    candidates = list(GEMINI_MODELS)
    tried = set()
    last_err = None

    for pass_num in range(2):
        for model in candidates:
            if model in tried:
                continue
            tried.add(model)
            url = f"[https://generativelanguage.googleapis.com/v1beta/models/](https://generativelanguage.googleapis.com/v1beta/models/){model}:generateContent?key={GEMINI_API_KEY}"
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
                    print(f"[SCRIPT OK] Generated via {model}", flush=True)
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
# STAGE 2: GOOGLE CLOUD TTS (CHIRP 3: HD)
# =====================================================================
def _get_tts_auth_headers():
    sa_raw = os.getenv("GCP_SA_JSON", "").strip()
    if sa_raw:
        from google.oauth2 import service_account
        from google.auth.transport.requests import Request as GoogleAuthRequest

        creds = service_account.Credentials.from_service_account_info(
            json.loads(sa_raw), scopes=["[https://www.googleapis.com/auth/cloud-platform](https://www.googleapis.com/auth/cloud-platform)"]
        )
        creds.refresh(GoogleAuthRequest())
        return {"Authorization": f"Bearer {creds.token}"}, {}

    api_key = os.getenv("GCP_TTS_API_KEY", "").strip()
    if api_key:
        return {}, {"key": api_key}

    raise RuntimeError("Set GCP_SA_JSON (recommended) or GCP_TTS_API_KEY secret for Google Cloud TTS.")


def _split_for_tts(narration):
    segments = [s.strip() for s in re.split(r"\[PAUSE\]", narration, flags=re.IGNORECASE) if s.strip()]
    chunks = []
    for seg in segments:
        seg = sanitize_tts_text(seg)
        if len(seg) <= 1600:
            chunks.append(seg)
            continue
        cur = ""
        for sent in re.split(r"(?<=[.!?])\s+", seg):
            if len(cur) + len(sent) + 1 > 1600 and cur:
                chunks.append(cur.strip())
                cur = sent
            else:
                cur = f"{cur} {sent}".strip()
        if cur:
            chunks.append(cur.strip())
    return chunks


def synthesize_chapter_audio(ch_id, narration, work_dir, out_wav):
    headers, params = _get_tts_auth_headers()
    url = "[https://texttospeech.googleapis.com/v1/text:synthesize](https://texttospeech.googleapis.com/v1/text:synthesize)"
    chunks = _split_for_tts(narration)
    if not chunks:
        raise RuntimeError(f"Empty narration for {ch_id}")

    sil_wav = work_dir / "pause_450ms.wav"
    if not sil_wav.exists():
        run_cmd([
            "ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=48000:cl=stereo",
            "-t", "0.45", "-c:a", "pcm_s16le", str(sil_wav),
        ], label="make pause silence")

    part_wavs = []
    for idx, chunk_text in enumerate(chunks):
        payload = {
            "input": {"text": chunk_text},
            "voice": {"languageCode": TTS_LANGUAGE, "name": TTS_VOICE_NAME},
            "audioConfig": {
                "audioEncoding": "LINEAR16",
                "sampleRateHertz": 24000,
                "speakingRate": TTS_SPEAKING_RATE,
            },
        }
        r = requests.post(url, headers=headers, params=params, json=payload, timeout=60)
        if r.status_code != 200:
            raise RuntimeError(f"TTS failed ({r.status_code}) on {ch_id}[{idx}]: {r.text[:300]}")
        audio_b64 = r.json().get("audioContent")
        if not audio_b64:
            raise RuntimeError(f"TTS returned empty audioContent for {ch_id}[{idx}]")

        raw_p = work_dir / f"{ch_id}_part{idx:02d}_raw.wav"
        std_p = work_dir / f"{ch_id}_part{idx:02d}.wav"
        raw_p.write_bytes(base64.b64decode(audio_b64))
        run_cmd([
            "ffmpeg", "-y", "-i", str(raw_p),
            "-ar", "48000", "-ac", "2", "-c:a", "pcm_s16le", str(std_p),
        ], label=f"resample {ch_id}[{idx}]")
        part_wavs.append(std_p)
        if idx < len(chunks) - 1:
            part_wavs.append(sil_wav)

    concat_txt = work_dir / f"{ch_id}_tts_concat.txt"
    concat_txt.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in part_wavs), encoding="utf-8")
    merged_wav = work_dir / f"{ch_id}_merged.wav"
    run_cmd([
        "ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(concat_txt),
        "-c", "copy", str(merged_wav),
    ], label=f"concat tts {ch_id}")

    run_cmd([
        "ffmpeg", "-y", "-i", str(merged_wav),
        "-af", "loudnorm=I=-16:TP=-1.5:LRA=11,apad=pad_dur=0.6",
        "-ar", "48000", "-ac", "2", "-c:a", "pcm_s16le", str(out_wav),
    ], label=f"loudnorm {ch_id}")
    return probe_duration(out_wav)


# =====================================================================
# STAGE 3A: REAL COMIC ART FETCHER + 16:9 DOCUMENTARY COMPOSITOR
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
        r = requests.get(
            "[https://comicvine.gamespot.com/api/search/](https://comicvine.gamespot.com/api/search/)",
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
            url = img_obj.get("super_url") or img_obj.get("original_url") or img_obj.get("medium_url") or ""
            if not url or "question_mark" in url or "blank" in url or url in used_urls:
                continue
            img = _download_valid_image(url)
            if img is not None:
                used_urls.add(url)
                vol_name = (item.get("volume") or {}).get("name") or item.get("name") or ""
                iss_num = item.get("issue_number")
                credit = f"{vol_name} #{iss_num}" if (vol_name and iss_num) else vol_name
                return img, credit
    except Exception as e:
        print(f"  [COMICVINE WARN] {query}: {e}", flush=True)
    return None, ""


def _fetch_from_fandom_wiki(wiki_base, query, wiki_page, used_urls):
    api_url = f"https://{wiki_base}/api.php"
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
                url = (pg.get("original") or {}).get("source") or (pg.get("thumbnail") or {}).get("source") or ""
                if not url or url.lower().endswith((".svg", ".gif")) or url in used_urls:
                    continue
                img = _download_valid_image(url)
                if img is not None:
                    used_urls.add(url)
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
        canvas = Image.alpha_composite(bg.convert("RGBA"), Image.new("RGBA", (WIDTH, HEIGHT), (8, 10, 16, 155)))

        scale = min((WIDTH * 0.82) / comic_img.width, (HEIGHT * 0.86) / comic_img.height)
        fg_w, fg_h = int(comic_img.width * scale), int(comic_img.height * scale)
        fg = comic_img.resize((fg_w, fg_h), Image.Resampling.LANCZOS).convert("RGBA")
        px, py = (WIDTH - fg_w) // 2, (HEIGHT - fg_h) // 2 - 14

        shadow = Image.new("RGBA", (WIDTH, HEIGHT), (0, 0, 0, 0))
        ImageDraw.Draw(shadow).rectangle([(px - 10, py + 12), (px + fg_w + 18, py + fg_h + 26)], fill=(0, 0, 0, 175))
        canvas = Image.alpha_composite(canvas, shadow.filter(ImageFilter.GaussianBlur(radius=22)))

        border = Image.new("RGBA", (fg_w + 12, fg_h + 12), (242, 238, 226, 255))
        canvas.paste(border, (px - 6, py - 6), border)
        canvas.paste(fg, (px, py), fg)

    if label_text:
        badge_layer = Image.new("RGBA", (WIDTH, HEIGHT), (0, 0, 0, 0))
        bdraw = ImageDraw.Draw(badge_layer)
        f_badge = _find_font(28, bold=True)
        clean_lbl = str(label_text).strip().upper()[:58]
        bbox = bdraw.textbbox((0, 0), clean_lbl, font=f_badge)
        tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
        bx, by = 64, HEIGHT - 104
        bdraw.rounded_rectangle(
            [(bx, by), (bx + tw + 44, by + th + 28)],
            radius=8, fill=(12, 14, 22, 220), outline=(255, 206, 72, 230), width=2,
        )
        bdraw.rectangle([(bx, by + 6), (bx + 8, by + th + 22)], fill=(212, 32, 46, 255))
        bdraw.text((bx + 24, by + 11), clean_lbl, font=f_badge, fill=(248, 248, 250, 255))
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

    flux2_url = f"[https://api.cloudflare.com/client/v4/accounts/](https://api.cloudflare.com/client/v4/accounts/){CF_ACCOUNT_ID}/ai/run/{CF_FLUX2_MODEL}"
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

    flux1_url = f"[https://api.cloudflare.com/client/v4/accounts/](https://api.cloudflare.com/client/v4/accounts/){CF_ACCOUNT_ID}/ai/run/{CF_FLUX1_MODEL}"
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


def render_chapter_card(ch_index, ch_title, out_png):
    img = Image.new("RGB", (WIDTH, HEIGHT), (10, 12, 18))
    draw = ImageDraw.Draw(img)
    for y in range(HEIGHT):
        dist = abs(y - HEIGHT / 2) / (HEIGHT / 2)
        shade = int(20 * (1 - dist * 0.75))
        draw.line([(0, y), (WIDTH, y)], fill=(10 + shade // 2, 12 + shade // 2, 20 + shade))

    draw.rectangle([(160, 410), (182, 670)], fill=(212, 32, 46))
    draw.line([(220, 492), (1050, 492)], fill=(255, 206, 72), width=4)

    draw.text((224, 424), f"THE F.A.N. DOSSIER  •  CHAPTER {ch_index}", font=_find_font(38, True), fill=(255, 206, 72))
    words, lines, cur = ch_title.split(), [], ""
    for w in words:
        test = f"{cur} {w}".strip()
        if len(test) > 28 and cur:
            lines.append(cur)
            cur = w
        else:
            cur = test
    if cur:
        lines.append(cur)
    y_pos = 518
    f_title = _find_font(78, True)
    for ln in lines[:2]:
        draw.text((224, y_pos), ln, font=f_title, fill=(246, 248, 252))
        y_pos += 88
    draw.text((224, max(y_pos + 16, 650)), "FANS ASSEMBLE NETWORK", font=_find_font(28, False), fill=(155, 165, 184))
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
    base = base.resize((TW, TH), Image.Resampling.LANCZOS).convert("RGBA")

    overlay = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
    odraw = ImageDraw.Draw(overlay)
    for x in range(int(TW * 0.68)):
        alpha = int(215 * (1.0 - (x / (TW * 0.68)) ** 1.35))
        odraw.line([(x, 0), (x, TH)], fill=(8, 10, 16, alpha))
    comp = Image.alpha_composite(base, overlay).convert("RGB")
    draw = ImageDraw.Draw(comp)

    draw.rounded_rectangle([(54, 52), (370, 108)], radius=10, fill=(212, 32, 46))
    draw.text((78, 63), "F.A.N. DOSSIER", font=_find_font(32, True), fill=(255, 255, 255))

    words, lines, cur = thumb_text.upper().split(), [], ""
    for w in words:
        if len(f"{cur} {w}".strip()) > 12 and cur:
            lines.append(cur)
            cur = w
        else:
            cur = f"{cur} {w}".strip()
    if cur:
        lines.append(cur)

    f_big = _find_font(104 if len(lines) <= 2 else 88, True)
    y_pos = 185 if len(lines) <= 2 else 155
    for idx, ln in enumerate(lines[:3]):
        fill = (255, 214, 56) if idx == len(lines[:3]) - 1 else (255, 255, 255)
        draw.text((58, y_pos + 6), ln, font=f_big, fill=(0, 0, 0))
        draw.text((54, y_pos), ln, font=f_big, fill=fill, stroke_width=4, stroke_fill=(10, 12, 18))
        y_pos += 116 if len(lines) <= 2 else 98

    out_jpg.parent.mkdir(parents=True, exist_ok=True)
    comp.save(out_jpg, "JPEG", quality=92, optimize=True)


# =====================================================================
# STAGE 4: 1080P FFMPEG RENDER (LOCKED TIMESCALE FOR CLEAN CONCAT)
# =====================================================================
def render_ken_burns_clip(img_path, dur_sec, out_mp4, motion_idx=0, is_comic=False):
    frames = max(15, int(round(dur_sec * FPS)))
    if is_comic:
        z_expr, x_expr, y_expr = f"1+0.045*on/{frames}", "iw/2-(iw/zoom/2)", "ih/2-(ih/zoom/2)"
    else:
        mode = motion_idx % 4
        if mode == 0:
            z_expr, x_expr, y_expr = f"1+0.07*on/{frames}", "iw/2-(iw/zoom/2)", "ih/2-(ih/zoom/2)"
        elif mode == 1:
            z_expr, x_expr, y_expr = f"1.07-0.07*on/{frames}", "iw/2-(iw/zoom/2)", "ih/2-(ih/zoom/2)"
        elif mode == 2:
            z_expr, x_expr, y_expr = "1.07", f"(iw-iw/zoom)*on/{frames}", "ih/2-(ih/zoom/2)"
        else:
            z_expr, x_expr, y_expr = "1.07", f"(iw-iw/zoom)*(1-on/{frames})", "ih/2-(ih/zoom/2)"

    fade_out_st = max(0.1, dur_sec - 0.35)
    vf = (
        f"scale=2240:1260:force_original_aspect_ratio=increase,"
        f"crop=2240:1260,"
        f"zoompan=z='{z_expr}':x='{x_expr}':y='{y_expr}':d={frames}:s={WIDTH}x{HEIGHT}:fps={FPS},"
        f"fade=t=in:st=0:d=0.35,fade=t=out:st={fade_out_st:.3f}:d=0.35,"
        f"setsar=1"
    )
    run_cmd([
        "ffmpeg", "-y", "-i", str(img_path),
        "-vf", vf, "-frames:v", str(frames), "-r", str(FPS),
        "-video_track_timescale", "30000", "-an",
        "-c:v", "libx264", "-profile:v", "high", "-level", "4.1",
        "-preset", "veryfast", "-crf", "21", "-pix_fmt", "yuv420p",
        str(out_mp4),
    ], label=f"ken_burns {img_path.name}")


def render_card_clip(card_png, dur_sec, out_mp4):
    frames = max(15, int(round(dur_sec * FPS)))
    fade_out_st = max(0.1, dur_sec - 0.4)
    vf = (
        f"scale={WIDTH}:{HEIGHT},fps={FPS},"
        f"fade=t=in:st=0:d=0.4,fade=t=out:st={fade_out_st:.3f}:d=0.4,setsar=1"
    )
    run_cmd([
        "ffmpeg", "-y", "-loop", "1", "-i", str(card_png),
        "-frames:v", str(frames), "-r", str(FPS),
        "-video_track_timescale", "30000", "-vf", vf, "-an",
        "-c:v", "libx264", "-profile:v", "high", "-level", "4.1",
        "-preset", "veryfast", "-crf", "21", "-pix_fmt", "yuv420p",
        str(out_mp4),
    ], label=f"card {card_png.name}")


def resolve_or_create_bgm(bgm_dir, total_sec, build_dir):
    if bgm_dir.exists():
        tracks = sorted(list(bgm_dir.glob("*.mp3")) + list(bgm_dir.glob("*.wav")))
        if tracks:
            return tracks[0], 0.10
    drone_wav = build_dir / "ambient_drone.wav"
    run_cmd([
        "ffmpeg", "-y",
        "-f", "lavfi", "-i", f"sine=frequency=55:sample_rate=48000:duration={total_sec:.1f}",
        "-f", "lavfi", "-i", f"sine=frequency=82.41:sample_rate=48000:duration={total_sec:.1f}",
        "-f", "lavfi", "-i", f"anoisesrc=color=pink:amplitude=0.04:sample_rate=48000:duration={total_sec:.1f}",
        "-filter_complex",
        "[0:a]volume=0.18[a0];[1:a]volume=0.10[a1];[2:a]lowpass=f=220[a2];"
        "[a0][a1][a2]amix=inputs=3:normalize=0,lowpass=f=320,aformat=channel_layouts=stereo[out]",
        "-map", "[out]", "-c:a", "pcm_s16le", str(drone_wav),
    ], label="synth ambient drone")
    return drone_wav, 0.22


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
    print(f"[YOUTUBE] Uploaded ({privacy}): [https://www.youtube.com/watch?v=](https://www.youtube.com/watch?v=){vid}", flush=True)

    if thumb_jpg and Path(thumb_jpg).exists():
        try:
            yt.thumbnails().set(videoId=vid, media_body=MediaFileUpload(str(thumb_jpg), mimetype="image/jpeg")).execute()
            print("[YOUTUBE] Custom 1280x720 thumbnail uploaded!", flush=True)
        except Exception as te:
            print(f"[YOUTUBE WARN] Thumbnail upload skipped: {te}", flush=True)

    return vid


def main():
    parser = argparse.ArgumentParser(description="Hybrid Automated F.A.N. Dossier Long-Form Runner (v2.0)")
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
    print(f"\n=== STARTING F.A.N. DOSSIER: {ep_id} | {target['title']} (privacy={effective_privacy}) ===", flush=True)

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
        print("[STAGE 1] Auto-scripting hybrid 5-chapter 70/30 Dossier via Gemini...", flush=True)
        ep_data = generate_episode_script(target)
        prebuilt.parent.mkdir(parents=True, exist_ok=True)
        prebuilt.write_text(json.dumps(ep_data, indent=2, ensure_ascii=False), encoding="utf-8")

    video_segments, audio_segments, chapter_timestamps = [], [], []
    used_comic_urls = set()
    visual_stats = {"comic": 0, "ai": 0}
    timeline_sec, motion_idx = 0.0, 0

    for idx, ch in enumerate(ep_data["chapters"]):
        ch_id, ch_title = ch["id"], ch["title"]
        chapter_timestamps.append(f"{fmt_timestamp(timeline_sec)} {ch_title}")

        if idx > 0:
            card_dur = 2.4
            card_png = cards_dir / f"{ch_id}_card.png"
            card_mp4 = segs_dir / f"{ch_id}_card.mp4"
            card_sil = audio_dir / f"{ch_id}_card_sil.wav"
            render_chapter_card(idx, ch_title, card_png)
            render_card_clip(card_png, card_dur, card_mp4)
            run_cmd([
                "ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=48000:cl=stereo",
                "-t", f"{card_dur:.3f}", "-c:a", "pcm_s16le", str(card_sil),
            ], label="card silence")
            video_segments.append(card_mp4)
            audio_segments.append(card_sil)
            timeline_sec += card_dur

        ch_wav = audio_dir / f"{ch_id}.wav"
        print(f"[STAGE 2] Synthesizing TTS ({TTS_VOICE_NAME} @ {TTS_SPEAKING_RATE}x) -> {ch_id}...", flush=True)
        ch_dur = synthesize_chapter_audio(ch_id, ch["narration"], audio_dir, ch_wav)
        audio_segments.append(ch_wav)

        prompts = ch.get("visual_prompts", [])
        per_scene = ch_dur / max(1, len(prompts))
        print(f"[STAGE 3] {ch_title}: voice={ch_dur:.1f}s | {len(prompts)} scenes ({per_scene:.1f}s each)", flush=True)

        for s_i, spec in enumerate(prompts, 1):
            jpg_p = scenes_dir / f"{ch_id}_s{s_i:02d}.jpg"
            src_kind = "cached"
            if not (jpg_p.exists() and jpg_p.stat().st_size > 15000):
                src_kind = build_scene_visual(spec, jpg_p, wiki_base, used_comic_urls, local_comics_dir)
                print(f"  [VISUAL] {jpg_p.name} -> {src_kind}", flush=True)
                time.sleep(0.8)
            is_comic_frame = src_kind.startswith("comic")
            visual_stats["comic" if is_comic_frame else "ai"] += 1
            seg_mp4 = segs_dir / f"{ch_id}_s{s_i:02d}.mp4"
            render_ken_burns_clip(jpg_p, per_scene, seg_mp4, motion_idx=motion_idx, is_comic=is_comic_frame)
            video_segments.append(seg_mp4)
            motion_idx += 1

        timeline_sec += ch_dur

    print(f"[VISUAL MIX] Real Comic Art: {visual_stats['comic']} | FLUX.2 AI: {visual_stats['ai']}", flush=True)

    thumb_raw = scenes_dir / "thumb_bg.jpg"
    thumb_prompt = ep_data.get("thumbnail_prompt") or "Silver-masked monarch overlooking a fractured sci-fi planet"
    generate_flux_frame(thumb_prompt, thumb_raw, width=1024, height=576)
    thumb_jpg = out_dir / f"{ep_id}_thumbnail.jpg"
    thumb_text = ep_data.get("thumbnail_text") or target.get("thumbnail_text") or "F.A.N. DOSSIER"
    render_youtube_thumbnail(thumb_raw, thumb_text, thumb_jpg)
    print(f"[THUMBNAIL] Built {thumb_jpg}", flush=True)

    v_list, a_list = work_dir / "v_concat.txt", work_dir / "a_concat.txt"
    v_list.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in video_segments), encoding="utf-8")
    a_list.write_text("\n".join(f"file '{p.resolve().as_posix()}'" for p in audio_segments), encoding="utf-8")

    master_v, master_voice = work_dir / "master_video.mp4", work_dir / "master_voice.wav"
    run_cmd(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(v_list), "-c", "copy", str(master_v)], "concat v")
    run_cmd(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(a_list), "-c", "copy", str(master_voice)], "concat a")

    bgm_path, bgm_vol = resolve_or_create_bgm(Path("assets/bgm"), timeline_sec, work_dir)
    final_mp4 = out_dir / f"{ep_id}_1080p.mp4"
    bgm_filt = (
        f"[2:a]aloop=loop=-1:size=2e+09,atrim=0:{timeline_sec:.2f},"
        f"volume={bgm_vol:.3f},afade=t=in:st=0:d=2,afade=t=out:st={max(0, timeline_sec-3):.2f}:d=3[bgm];"
        f"[1:a][bgm]amix=inputs=2:duration=first:dropout_transition=2:normalize=0[aout]"
    )
    run_cmd([
        "ffmpeg", "-y", "-i", str(master_v), "-i", str(master_voice), "-i", str(bgm_path),
        "-filter_complex", bgm_filt, "-map", "0:v", "-map", "[aout]",
        "-c:v", "copy", "-c:a", "aac", "-b:a", "192k", "-shortest", "-movflags", "+faststart", str(final_mp4),
    ], "final mux")

    actual_dur = probe_duration(final_mp4)
    chapters_txt = "\n".join(chapter_timestamps)
    full_desc = (
        f"{ep_data['description']}\n\n"
        f"CHAPTERS:\n{chapters_txt}\n\n"
        f"Subscribe to Fans Assemble Network (F.A.N.) for weekly long-form Lore Dossiers "
        f"and daily 60-second multiverse breakdowns.\n"
        f"Comic artwork is used for commentary, lore education, and analysis under Fair Use, "
        f"alongside original AI concept illustrations.\n\n"
        f"{' '.join(ep_data.get('hashtags', []))}"
    )
    (out_dir / "youtube_description.txt").write_text(full_desc, encoding="utf-8")
    print(f"[STAGE 4 DONE] {final_mp4} ({actual_dur/60:.2f} min)\n{chapters_txt}", flush=True)

    if not args.dry_run:
        vid = upload_to_youtube(final_mp4, thumb_jpg, ep_data["title"], full_desc, ep_data.get("tags", []), privacy=effective_privacy)
        yt_url = f"[https://www.youtube.com/watch?v=](https://www.youtube.com/watch?v=){vid}"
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
