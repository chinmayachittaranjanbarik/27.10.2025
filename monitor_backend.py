import os
import csv
import time
import ssl
import socket
import logging
import sys
import json
import traceback
from datetime import datetime, timezone, timedelta
from urllib.parse import urlparse, urljoin, quote
from contextlib import closing
import warnings
import re 
import schedule # Required for reporting scheduling

# --- NEW IMPORTS FOR REPORTING ---
import smtplib
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.mime.application import MIMEApplication 
# --- END NEW IMPORTS ---

from dateutil import parser as dateutil_parser
from dateutil import tz as dateutil_tz

# Optional libs & Lock imports
HAS_REQUESTS = False
HAS_ICMPLIB = False
HAS_DNS = False

from filelock import FileLock, Timeout
from dotenv import dotenv_values

try:
    import requests
    from requests.exceptions import RequestException, Timeout as RequestsTimeout
    HAS_REQUESTS = True
except Exception:
    pass

try:
    import icmplib
    HAS_ICMPLIB = True
except Exception:
    pass

try:
    import dns.resolver
    HAS_DNS = True
except Exception:
    pass

# ---------------------------
# Load env defaults
# ---------------------------
def load_env_defaults():
    """Loads environment variables from .env using standard assignment and sanitization."""
    try:
        # Use os.environ.setdefault to load environment variables from .env if they aren't already set
        for k, v in dotenv_values().items():
            if k and v is not None:
                os.environ.setdefault(k, str(v))
    except Exception as e:
        logging.warning(f"Error loading environment variables: {e}")

load_env_defaults()

CONFIG_FILE = os.getenv("SITES_YAML", "sites.yaml")
LOG_FILE = os.getenv("LOG_FILE", "website_monitor_log.csv")
LOCK_FILE = LOG_FILE + ".lock"
LOG_LEVEL = os.getenv("LOG_LEVEL", "DEBUG").upper() # SET TO DEBUG FOR EASIER TROUBLESHOOTING
logging.basicConfig(level=getattr(logging, LOG_LEVEL, logging.INFO), format="%(asctime)s - %(levelname)s - %(message)s")

# --- MONITORING CONFIG ---
MONITOR_INTERVAL = int(os.getenv("MONITOR_INTERVAL", "30"))
DEFAULT_TIMEOUT = float(os.getenv("DEFAULT_TIMEOUT", "10"))
DEFAULT_HTTP_CHECK_TIMEOUT = float(os.getenv("HTTP_CHECK_TIMEOUT", str(DEFAULT_TIMEOUT)))
USE_ICMP_BY_DEFAULT = os.getenv("USE_ICMP_BY_DEFAULT", "true").lower() in ("1", "true", "yes")
RETRY_ATTEMPTS = int(os.getenv("RETRY_ATTEMPTS", "0")) 
RETRY_DELAY = int(os.getenv("RETRY_DELAY", "3"))

EXTERNAL_DNS_SERVERS = [s.strip() for s in os.getenv("EXTERNAL_DNS_SERVERS", "8.8.8.8,1.1.1.1,9.9.9.9").split(",") if s.strip()]
EXTERNAL_HTTP_PROBES = [s.strip() for s in os.getenv("EXTERNAL_HTTP_PROBES", "DIRECT,https://api.allorigins.win/raw?url=").split(",") if s.strip()]
EXTERNAL_CHECK_TIMEOUT = int(os.getenv("EXTERNAL_CHECK_TIMEOUT", "10"))
VERIFY_SSL = os.getenv("VERIFY_SSL", "true").lower() in ("1", "true", "yes")
FORCE_RUN_ON_START = os.getenv("FORCE_RUN_ON_START", "false").lower() in ("1", "true", "yes")
SSL_ALERT_DAYS = int(os.getenv("SSL_ALERT_DAYS", "30"))
RESPONSE_TIME_THRESHOLD = float(os.getenv("RESPONSE_TIME_THRESHOLD", "3000"))

# Email / alerts (optional — fill via .env)
EMAIL_ENABLED = os.getenv("EMAIL_ENABLED", "false").lower() in ("1", "true", "yes")
EMAIL_SMTP = os.getenv("EMAIL_SMTP", "")
EMAIL_PORT = int(os.getenv("EMAIL_PORT", "587"))
EMAIL_USER = os.getenv("EMAIL_USER", "")
EMAIL_PASS = os.getenv("EMAIL_PASS", "")
EMAIL_FROM = os.getenv("EMAIL_FROM", EMAIL_USER)
EMAIL_TO = [e.strip() for e in os.getenv("EMAIL_TO", "").split(",") if e.strip()]

# --- ALERTING CONFIG (SET TO 1 FOR IMMEDIATE ALERTING) ---
ALERT_CONSECUTIVE_FAILURES = int(os.getenv("ALERT_CONSECUTIVE_FAILURES", "1")) 
ALERT_MINUTES_DOWN = int(os.getenv("ALERT_MINUTES_DOWN", "0")) 

SITE_STATE_FILE = os.getenv("SITE_STATE_FILE", "site_state.json")
SITE_STATE_LOCK = SITE_STATE_FILE + ".lock"
REPORT_STATE_FILE = "daily_report_state.json" 
REPORT_STATE_LOCK = REPORT_STATE_FILE + ".lock" 

# --- REPORT SCHEDULE (IST) ---
REPORT_TIMES_IST = [(17, 0), (9, 0)] # 5:00 PM and 9:00 AM IST

# ---------------------------
# Load Report State 
# ---------------------------
def load_report_state():
    """Loads the daily report state from a file, tracking the last report time."""
    initial_time = datetime(2000, 1, 1, 0, 0, 0, tzinfo=timezone.utc).isoformat()
    default_state = {"last_report_time": initial_time, "sent_slots": [False] * len(REPORT_TIMES_IST), "date": None}
    if not os.path.exists(REPORT_STATE_FILE):
        return default_state
    try:
        with FileLock(REPORT_STATE_LOCK, timeout=5): 
            with open(REPORT_STATE_FILE, "r") as f:
                state = json.load(f)
                if "last_report_time" not in state or "sent_slots" not in state or len(state["sent_slots"]) != len(REPORT_TIMES_IST):
                    return default_state 
                return state
    except Exception:
        logging.warning("Failed to load or parse report state file. Resetting.")
        return default_state

def save_report_state(state):
    """Saves the daily report state to a file."""
    try:
        with FileLock(REPORT_STATE_LOCK, timeout=5):
            with open(REPORT_STATE_FILE, "w") as f:
                json.dump(state, f, default=str)
    except Exception:
        logging.error("Failed to save report state.")

DAILY_REPORT_STATE = load_report_state() 

# ---------------------------
# Load sites.yaml
# ---------------------------
try:
    import yaml
    with open(CONFIG_FILE, "r", encoding="utf-8") as f:
        cfg = yaml.safe_load(f) or {}
except FileNotFoundError:
    logging.error("sites.yaml not found; exiting.")
    sys.exit(1)
except Exception as e:
    logging.error("Failed to load sites.yaml: %s", e)
    sys.exit(1)

sites = cfg.get("sites", []) or []
settings = cfg.get("settings", {}) or {}

# apply settings overrides (if present)
MONITOR_INTERVAL = int(os.getenv("MONITOR_INTERVAL", settings.get("monitor_interval", MONITOR_INTERVAL)))
DEFAULT_TIMEOUT = float(os.getenv("DEFAULT_TIMEOUT", settings.get("default_timeout", DEFAULT_TIMEOUT)))
DEFAULT_HTTP_CHECK_TIMEOUT = float(os.getenv("HTTP_CHECK_TIMEOUT", settings.get("http_check_timeout", DEFAULT_HTTP_CHECK_TIMEOUT)))
RETRY_ATTEMPTS = int(os.getenv("RETRY_ATTEMPTS", settings.get("retry_attempts", RETRY_ATTEMPTS)))
RETRY_DELAY = int(os.getenv("RETRY_DELAY", settings.get("retry_delay", RETRY_DELAY)))
RESPONSE_TIME_THRESHOLD = float(os.getenv("RESPONSE_TIME_THRESHOLD", settings.get("response_time_threshold", RESPONSE_TIME_THRESHOLD)))

# ---------------------------
# HTTP session
# ---------------------------
HTTP_SESSION = None
if HAS_REQUESTS:
    HTTP_SESSION = requests.Session()
    HTTP_SESSION.headers.update({"User-Agent": "ORSAC-Monitor/1.0"})
    HTTP_SESSION.verify = VERIFY_SSL
    if not VERIFY_SSL:
        try:
            from urllib3.exceptions import InsecureRequestWarning
            warnings.filterwarnings("ignore", category=InsecureRequestWarning)
        except Exception:
            pass

# ---------------------------
# CSV header
# ---------------------------
CSV_FIELDNAMES = [
    "DateTime", "Website Name", "URL", "Status",
    "Ping (ms)", 
    "Connection Time (ms)", # <-- DNS + TCP only in backend
    "TCP Connect (ms)", "TLS Handshake (ms)",
    "DNS Time (ms)",
    "HTTP TTFB (ms)", "HTTP FirstChunk (ms)", "HTTP Total (ms)",
    "Redirects", "Redirect Times (ms)", "Content Size (KB)",
    "Keyword Check", "SSL Days Left", "SSL Expiry Date",
    "Probes Summary", "Notes"
]

def ensure_log_header():
    # Ensures the log file exists and has the correct header, handling file locks.
    try:
        if os.path.exists(LOCK_FILE):
             try:
                 with FileLock(LOCK_FILE, timeout=0.1):
                     pass
             except Timeout:
                 pass
             except Exception:
                 logging.warning(f"Removing potentially stale lock file: {LOCK_FILE}")
                 try: os.remove(LOCK_FILE)
                 except Exception: logging.error(f"Failed to remove lock file: {LOCK_FILE}")

        if not os.path.exists(LOG_FILE) or os.stat(LOG_FILE).st_size == 0:
            with FileLock(LOCK_FILE, timeout=10):
                with open(LOG_FILE, "w", newline="", encoding="utf-8") as f:
                    writer = csv.DictWriter(f, fieldnames=CSV_FIELDNAMES)
                    writer.writeheader()
                    f.flush(); os.fsync(f.fileno())
            logging.info(f"Created log file header: {LOG_FILE}")
    except Exception:
        logging.exception("Could not ensure log header. Check permissions.")

def write_log_rows(rows):
    if not rows:
        return
    try:
        with FileLock(LOCK_FILE, timeout=15):
            file_exists = os.path.exists(LOG_FILE)
            write_header = not file_exists or os.stat(LOG_FILE).st_size == 0
            with open(LOG_FILE, "a", newline="", encoding="utf-8") as f:
                writer = csv.DictWriter(f, fieldnames=CSV_FIELDNAMES)
                if write_header:
                    writer.writeheader()
                for r in rows:
                    out = {}
                    for k in CSV_FIELDNAMES:
                        v = r.get(k, "")
                        if isinstance(v, (dict, list)):
                            out[k] = json.dumps(v, default=str)
                        else:
                            out[k] = "" if v is None else str(v)
                    writer.writerow(out)
                f.flush(); os.fsync(f.fileno())
    except Exception:
        logging.exception("Failed to write logs. Check permissions.")

ensure_log_header()

# ---------------------------
# site state persistence
# ---------------------------
def load_site_state():
    if not os.path.exists(SITE_STATE_FILE):
        return {}
    try:
        with FileLock(SITE_STATE_LOCK, timeout=5):
            with open(SITE_STATE_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        try:
            with open(SITE_STATE_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return {}

def save_site_state(state):
    """
    Saves the site state reliably using file locking and atomic rename.
    This replaces the potentially bugged logic from the previous attempt.
    """
    temp_file = SITE_STATE_FILE + ".tmp"
    
    try:
        # 1. Write the current state to a temporary file
        with open(temp_file, "w", encoding="utf-8") as f:
            # Ensure complex objects (like datetime) are converted to string
            json.dump(state, f, indent=2, default=str)
        
        # 2. Use file lock to acquire exclusive access to the target file
        with FileLock(SITE_STATE_LOCK, timeout=10):
            # 3. Replace the old file with the new, temp file
            if os.path.exists(SITE_STATE_FILE):
                try:
                    os.remove(SITE_STATE_FILE) # Required for atomic rename on Windows
                except Exception:
                    # Ignore if file is in use, attempt rename anyway
                    pass 
            
            os.rename(temp_file, SITE_STATE_FILE)
            logging.debug("Site state successfully saved and replaced on disk.")
            
    except Timeout:
        logging.error("TIMEOUT: Could not acquire lock for saving site state. State NOT SAVED.")
    except Exception as e:
        logging.error(f"FATAL ERROR during state save: {e}")
        logging.error(traceback.format_exc())
    finally:
        if os.path.exists(temp_file):
            try:
                os.remove(temp_file)
            except Exception:
                pass

site_state = load_site_state()

# ---------------------------
# helpers & external probes
# ---------------------------
def get_hostname(url_or_host):
    try:
        parsed = urlparse(url_or_host)
        host = parsed.hostname or parsed.path
        host = host.split('@')[-1].split(':')[0].strip()
        return host.encode('idna').decode('ascii')
    except Exception:
        return url_or_host

def probe_external_dns(hostname, nameserver, timeout=5):
    if not hostname or not HAS_DNS:
        return False
    try:
        resolver = dns.resolver.Resolver()
        resolver.nameservers = [nameserver]
        resolver.lifetime = timeout
        answers = resolver.resolve(hostname, "A", lifetime=timeout)
        return bool(answers)
    except Exception:
        return False

def probe_external_http(url, probe_prefix, timeout=EXTERNAL_CHECK_TIMEOUT):
    if not HAS_REQUESTS or not url or not HTTP_SESSION:
        return False
    try:
        prefix = probe_prefix.strip()
        if prefix.upper() == "DIRECT":
            r = HTTP_SESSION.get(url, timeout=timeout, allow_redirects=True, verify=VERIFY_SSL, stream=True)
        else:
            if "{url}" in prefix:
                probe_url = prefix.format(url=quote(url, safe=''))
            else:
                probe_url = prefix + quote(url, safe='')
            r = HTTP_SESSION.get(probe_url, timeout=timeout, allow_redirects=True, verify=VERIFY_SSL, stream=True)
        ok = 200 <= r.status_code < 400
        try: r.close()
        except: pass
        return ok
    except Exception:
        return False

# ---------------------------
# Measurement: phase-by-phase HTTP timings
# ---------------------------
def measure_http_phases(url, timeout=DEFAULT_HTTP_CHECK_TIMEOUT, max_first_bytes=65536):
    out = {
        "dns_ms": None, "tcp_ms": None, "tls_ms": None, "ttfb_ms": None,
        "first_chunk_ms": None, "total_transfer_ms": None, "redirects": 0,
        "redirect_times_ms": [], "status_code": None, "content_length": None
    }

    parsed = urlparse(url)
    hostname = parsed.hostname
    port = parsed.port or (443 if parsed.scheme == "https" else 80)
    scheme = parsed.scheme.lower()

    # DNS
    try:
        t0 = time.perf_counter()
        if HAS_DNS:
            resolver = dns.resolver.Resolver()
            resolver.lifetime = min(3, timeout)
            answers = resolver.resolve(hostname, "A", lifetime=min(3, timeout))
            ip = answers[0].to_text() if answers else None
        else:
            addrs = socket.getaddrinfo(hostname, None)
            ip = addrs[0][4][0] if addrs else None
        out["dns_ms"] = round((time.perf_counter() - t0) * 1000, 2)
    except Exception:
        out["dns_ms"] = None
        ip = None

    # TCP connect
    try:
        t0 = time.perf_counter()
        with closing(socket.create_connection((hostname, port), timeout=min(timeout, 10))):
            out["tcp_ms"] = round((time.perf_counter() - t0) * 1000, 2)
    except Exception:
        out["tcp_ms"] = None

    # TLS handshake
    if scheme == "https":
        try:
            ctx = ssl.create_default_context()
            t0 = time.perf_counter()
            with closing(socket.create_connection((hostname, 443), timeout=min(timeout, 10))) as sock:
                with ctx.wrap_socket(sock, server_hostname=hostname) as ssock:
                    out["tls_ms"] = round((time.perf_counter() - t0) * 1000, 2)
        except Exception:
            out["tls_ms"] = None

    # requests measurement (TTFB, first chunk, total chunk) - follow redirects manually
    if not HAS_REQUESTS or not HTTP_SESSION:
        return out

    try:
        def _measure_hop(target_url, timeout_hop=timeout):
            hop = {"ttfb": None, "first_chunk": None, "total_chunk": None, "status": None, "content_length": None}
            try:
                s = time.perf_counter()
                r = HTTP_SESSION.get(target_url, timeout=timeout_hop, allow_redirects=False, verify=VERIFY_SSL, stream=True)
                ttfb = (time.perf_counter() - s) * 1000.0
                hop["ttfb"] = round(ttfb, 2)
                hop["status"] = int(r.status_code) if r.status_code is not None else None
                hop["content_length"] = r.headers.get("Content-Length")
                try:
                    s2 = time.perf_counter()
                    chunk = next(r.iter_content(chunk_size=16384), b"")
                    hop["first_chunk"] = round((time.perf_counter() - s2) * 1000.0, 2)
                    total_read = len(chunk) if chunk else 0
                    start_total = time.perf_counter()
                    while total_read < max_first_bytes:
                        nxt = next(r.iter_content(chunk_size=16384), b"")
                        if not nxt:
                            break
                        total_read += len(nxt)
                    hop["total_chunk"] = round((time.perf_counter() - start_total) * 1000.0, 2) if total_read > 0 else 0.0
                except StopIteration:
                    hop["first_chunk"] = 0.0
                    hop["total_chunk"] = 0.0
                except Exception:
                    pass 
                    
                try: r.close()
                except Exception: pass
            except RequestsTimeout:
                hop["ttfb"] = None; hop["status"] = None
            except RequestException:
                hop["ttfb"] = None; hop["status"] = None
            except Exception:
                hop["ttfb"] = None; hop["status"] = None
            return hop

        MAX_REDIRECTS = 6
        cur_url = url
        redirect_times = []
        redirects = 0
        last_hop = None
        for hop_i in range(MAX_REDIRECTS):
            hop = _measure_hop(cur_url, timeout_hop=timeout)
            last_hop = hop
            if hop["ttfb"] is not None:
                if hop_i == 0:
                    out["ttfb_ms"] = hop["ttfb"]
                    out["first_chunk_ms"] = hop.get("first_chunk")
                    out["total_transfer_ms"] = hop.get("total_chunk")
                    out["status_code"] = hop.get("status")
                    out["content_length"] = hop.get("content_length")
                else:
                    redirect_times.append(hop["ttfb"])
                
            status = hop.get("status") or 0
            if 300 <= status < 400 and hop_i < MAX_REDIRECTS - 1:
                try:
                    r = HTTP_SESSION.get(cur_url, timeout=min(5, timeout), allow_redirects=False, verify=VERIFY_SSL, stream=True)
                    loc = r.headers.get("Location") or r.headers.get("location")
                    try: r.close()
                    except: pass
                    if not loc:
                        break
                    cur_url = urljoin(cur_url, loc)
                    redirects += 1
                    continue
                except Exception:
                    break
            else:
                break

        out["redirects"] = redirects
        out["redirect_times_ms"] = [round(float(x), 2) for x in redirect_times]
        if out["ttfb_ms"] is None and last_hop:
            out["ttfb_ms"] = last_hop.get("ttfb")
            out["first_chunk_ms"] = last_hop.get("first_chunk")
            out["total_transfer_ms"] = last_hop.get("total_chunk")
            out["status_code"] = last_hop.get("status")
            out["content_length"] = last_hop.get("content_length")
    except Exception:
        logging.exception("HTTP phase measurement failed for %s", url)

    return out

# ---------------------------
# Core site check (single-run)
# ---------------------------
def check_site_core(site):
    name = site.get("name") or site.get("Website") or site.get("url") or "Unnamed"
    url = (site.get("url") or site.get("URL") or "").strip()
    timeout = float(site.get("timeout", DEFAULT_TIMEOUT))
    http_timeout = float(site.get("http_check_timeout", DEFAULT_HTTP_CHECK_TIMEOUT))
    expected_status = site.get("expected_status", 200)
    try:
        expected_status = int(expected_status)
    except Exception:
        expected_status = 200
    
    # KEYWORD CHECK PARAMETERS
    keyword = site.get("keyword", "")
    check_keyword_flag = bool(site.get("check_keyword", False)) and bool(keyword)
    keyword_is_critical = bool(site.get("keyword_is_critical", False))
    notes = []

    row = {
        "DateTime": datetime.now(timezone.utc).isoformat(),
        "Website Name": name,
        "URL": url,
        "Status": "Down", # Default status
        "Ping (ms)": "N/A", 
        "Connection Time (ms)": "N/A", # <-- NEW FIELD INITIALIZED
        "TCP Connect (ms)": "N/A", "TLS Handshake (ms)": "N/A",
        "DNS Time (ms)": "N/A", "HTTP TTFB (ms)": "N/A", "HTTP FirstChunk (ms)": "N/A",
        "HTTP Total (ms)": "N/A", "Redirects": 0, "Redirect Times (ms)": "[]",
        "Content Size (KB)": "N/A", "Keyword Check": "Skipped", 
        "SSL Days Left": "N/A", "SSL Expiry Date": "N/A", "Probes Summary": {},
        "Notes": ""
    }

    hostname = get_hostname(url or name)
    ip_addr = None
    
    dns_time = "N/A"; tcp_time = "N/A"; tls_time = "N/A" # Variables to hold times for Connection Time calculation

    # DNS local
    try:
        start = time.perf_counter()
        if HAS_DNS:
            resolver = dns.resolver.Resolver()
            resolver.lifetime = min(3, timeout)
            answers = resolver.resolve(hostname, "A", lifetime=min(3, timeout))
            ip_addr = answers[0].to_text() if answers else None
        else:
            addrs = socket.getaddrinfo(hostname, None)
            ip_addr = addrs[0][4][0] if addrs else None
        dns_time = round((time.perf_counter() - start) * 1000, 2)
        row["DNS Time (ms)"] = dns_time
    except Exception:
        row["DNS Time (ms)"] = "Failed"
        notes.append("DNS failed")

    # TCP connect
    try:
        port = 443 if (url or "").lower().startswith("https") else 80
        start = time.perf_counter()
        with closing(socket.create_connection((hostname, port), timeout=min(timeout, 10))):
            tcp_time = round((time.perf_counter() - start) * 1000, 2)
            row["TCP Connect (ms)"] = tcp_time
    except Exception:
        row["TCP Connect (ms)"] = "Failed"
        notes.append("TCP failed")

    # TLS handshake (only for HTTPS)
    if (url or "").lower().startswith("https"):
        try:
            # We skip the precise socket-level TLS check here since measure_http_phases handles it more accurately,
            # but we'll try to get a quick estimate/success indicator for the Connection Time sum.
            # Using the TLS value from measure_http_phases (below) is more reliable, but if we need 
            # the most accurate connection time possible for the local pre-check, we'd repeat the TLS check here.
            # For simplicity, we'll rely on the value reported back from measure_http_phases (if available) for logging the three parts.
            pass
        except Exception:
            # We don't fail the overall check here; we wait for measure_http_phases.
            pass
    
    # --- CALCULATE CONNECTION TIME (DNS + TCP) - TLS OMITTED ---
    # This initial calculation ensures the field has a value if the main check fails early.
    connection_time_sum = 0.0
    is_connect_time_valid = True
    
    # DNS Time
    if isinstance(dns_time, (int, float)):
        connection_time_sum += dns_time
    else:
        is_connect_time_valid = False
    
    # TCP Time
    if isinstance(tcp_time, (int, float)):
        connection_time_sum += tcp_time
    else:
        is_connect_time_valid = False
        
    # TLS Time is intentionally OMITTED from this calculation per user request.
    
    if is_connect_time_valid:
        row["Connection Time (ms)"] = round(connection_time_sum, 2)
    else:
        # If DNS or TCP failed, mark total as failure
        row["Connection Time (ms)"] = "Partial Fail"
    # --- END CALCULATE CONNECTION TIME (TLS OMITTED) ---

    # ICMP Ping
    site_use_icmp = site.get("use_icmp", None)
    if site_use_icmp is None:
        site_use_icmp = USE_ICMP_BY_DEFAULT
    if site_use_icmp and HAS_ICMPLIB and ip_addr:
        try:
            ping_res = icmplib.ping(ip_addr, count=1, timeout=2)
            if getattr(ping_res, "is_alive", False):
                row["Ping (ms)"] = round(getattr(ping_res, "avg_rtt", 0.0), 2)
            else:
                row["Ping (ms)"] = "Failed (No Response)"
                notes.append("ICMP failed")
        except Exception:
            row["Ping (ms)"] = "Error"
            notes.append("ICMP error")
    else:
        if not site_use_icmp:
            row["Ping (ms)"] = "Skipped"
        elif not HAS_ICMPLIB:
            row["Ping (ms)"] = "Library Missing"
        else:
            row["Ping (ms)"] = "No IP/Skipped"

    # Measure HTTP phases (primary metric is HTTP TTFB)
    if HAS_REQUESTS and url:
        phases = measure_http_phases(url, timeout=http_timeout, max_first_bytes=65536)
        row["HTTP TTFB (ms)"] = phases.get("ttfb_ms")
        row["HTTP FirstChunk (ms)"] = phases.get("first_chunk_ms")
        row["HTTP Total (ms)"] = phases.get("total_transfer_ms")
        row["Redirects"] = phases.get("redirects", 0)
        row["Redirect Times (ms)"] = json.dumps(phases.get("redirect_times_ms", []))
        row["Content Size (KB)"] = phases.get("content_length") or "Unknown"

        # Update timings with potentially more accurate values from requests/socket helper
        # These are used by the UI for the individual charts and chatbot diagnosis
        if phases.get("dns_ms") is not None:
            row["DNS Time (ms)"] = phases.get("dns_ms")
            dns_time = phases.get("dns_ms")
        if phases.get("tcp_ms") is not None:
            row["TCP Connect (ms)"] = phases.get("tcp_ms")
            tcp_time = phases.get("tcp_ms")
        if phases.get("tls_ms") is not None:
            row["TLS Handshake (ms)"] = phases.get("tls_ms")
            tls_time = phases.get("tls_ms")

        # --- RE-CALCULATE CONNECTION TIME (DNS + TCP) - TLS OMITTED (using updated times) ---
        # The UI uses this CSV value for the stable Connection Time field.
        connection_time_sum = 0.0
        is_connect_time_valid = True
        
        if isinstance(dns_time, (int, float)):
            connection_time_sum += dns_time
        else:
            is_connect_time_valid = False
        
        if isinstance(tcp_time, (int, float)):
            connection_time_sum += tcp_time
        else:
            is_connect_time_valid = False
        
        if is_connect_time_valid:
            row["Connection Time (ms)"] = round(connection_time_sum, 2)
        else:
            row["Connection Time (ms)"] = "Partial Fail"
        # --- END RE-CALCULATE CONNECTION TIME (TLS OMITTED) ---


        sc = phases.get("status_code")
        if sc is None:
            row["Status"] = "Down (HTTP Error)"
            notes.append("HTTP error or timeout")
        else:
            # ALL successful HTTP status codes (200-399) lead to an "Up" status
            if 200 <= int(sc) < 400:
                ttfb = phases.get("ttfb_ms")
                if isinstance(ttfb, (int, float)) and ttfb > RESPONSE_TIME_THRESHOLD:
                    row["Status"] = "Up (Slow)"
                    notes.append(f"TTFB {ttfb}ms > threshold {RESPONSE_TIME_THRESHOLD}ms")
                else:
                    row["Status"] = "Up"
            # ALL client/server errors (400-599) lead to a "Down" status
            else:
                row["Status"] = f"Down (Status {sc})"
                notes.append(f"HTTP status {sc}")
    else:
        if url:
            row["Status"] = "Down (No requests lib)"
            notes.append("requests missing")

    # KEYWORD CHECK: Now conditionally CRITICAL (Can affect row["Status"])
    if HAS_REQUESTS and url and check_keyword_flag:
        try:
            # We use a direct GET request here to check content
            r = requests.get(url, timeout=min(5, DEFAULT_HTTP_CHECK_TIMEOUT), allow_redirects=True, verify=VERIFY_SSL)
            
            if keyword.lower() in r.text.lower():
                row["Keyword Check"] = "Pass"
            else:
                row["Keyword Check"] = "Fail"
                
                # --- NEW CRITICAL ALERT LOGIC ---
                if keyword_is_critical and row["Status"].startswith("Up"):
                    # Only override 'Up' status; if already 'Down' from HTTP check, keep that status.
                    row["Status"] = "Down (Keyword Missing)"
                    notes.append("Critical keyword missing (alert trigger)") 
                elif keyword_is_critical:
                    notes.append("Critical keyword missing (HTTP status already Down)")
                else:
                    notes.append("Keyword missing (record only)")
                # --- END NEW CRITICAL ALERT LOGIC ---

        except Exception:
            row["Keyword Check"] = "Error"
            notes.append("Keyword check error")


    # SSL Expiry
    if (url or "").lower().startswith("https"):
        try:
            ctx = ssl.create_default_context()
            with closing(socket.create_connection((hostname, 443), timeout=min(timeout, 10))) as sock:
                with ctx.wrap_socket(sock, server_hostname=hostname, do_handshake_on_connect=True) as ssock:
                    cert = ssock.getpeercert()
                    not_after = cert.get("notAfter")
                    if not_after:
                        try:
                            expiry = datetime.strptime(not_after, "%b %d %H:%M:%S %Y %Z")
                        except Exception:
                            expiry = dateutil_parser.parse(not_after)
                        
                        if expiry.tzinfo is None:
                            expiry = expiry.replace(tzinfo=timezone.utc)
                        else:
                            expiry = expiry.astimezone(timezone.utc)
                            
                        row["SSL Expiry Date"] = expiry.isoformat()
                        row["SSL Days Left"] = (expiry - datetime.now(timezone.utc)).days
        except Exception:
            row["SSL Days Left"] = "Failed"
            notes.append("SSL check failed")

    row["Probes Summary"] = {}
    row["Notes"] = "; ".join(notes).strip()
    return row

# ---------------------------
# confirmation & alerting logic
# ---------------------------
def evaluate_confirmation_strategy(local_failed_bool, external_dns_results, external_http_results, strategy):
    local_failed = bool(local_failed_bool)
    dns_vals = list(external_dns_results.values()) if isinstance(external_dns_results, dict) else []
    http_vals = list(external_http_results.values()) if isinstance(external_http_results, dict) else []
    successes = 0; total = 0
    
    # 1. Local Check
    total += 1
    if not local_failed:
        successes += 1
        
    # 2. External Checks
    for v in dns_vals:
        total += 1
        if v: successes += 1
    for v in http_vals:
        total += 1
        if v: successes += 1
        
    if total == 0:
        return True 

    strategy = (strategy or "majority").lower()
    failures = total - successes

    if strategy == "all":
        return successes == 0
    elif strategy == "majority":
        return failures > successes
    elif strategy == "any":
        return successes != total
    else:
        return successes == 0

def process_result_and_maybe_alert(final_result):
    global site_state
    if final_result is None:
        return None
    name = final_result.get("Website Name", "")
    url = final_result.get("URL", "")
    now_iso = datetime.now(timezone.utc).isoformat()
    status = final_result.get("Status", "")
    
    local_failure = isinstance(status, str) and status.lower().startswith("down")
    
    sstate = site_state.get(name, {"consecutive_failures":0,"down_since":None,"alert_sent":False,"last_status":None})
    site_cfg = next((s for s in sites if (s.get("name")==name or s.get("url")==url)), {})
    sensitive = bool(site_cfg.get("sensitive", False))
    strategy = site_cfg.get("confirm_strategy", "all" if sensitive else "majority")
    
    final_result.setdefault("Probes Summary", {})
    final_result["Probes Summary"]["confirm_strategy"] = strategy
    ps = final_result.get("Probes Summary", {})
    ext_dns = ps.get("external_dns", {}); ext_http = ps.get("external_http", {})
    
    considered_down = evaluate_confirmation_strategy(local_failure, ext_dns, ext_http, strategy)
    
    # --- State Update Logic ---
    if considered_down:
        # Site is confirmed to be down
        sstate["consecutive_failures"] = int(sstate.get("consecutive_failures", 0) or 0) + 1
        
        logging.debug(f"[{name}] Consecutive failures incremented to: {sstate['consecutive_failures']}")
        
        if sstate.get("down_since") is None:
            sstate["down_since"] = now_iso
            
        alert_now = False
        alert_reason = None
        
        # Check consecutive failures threshold
        if sstate.get("consecutive_failures",0) >= ALERT_CONSECUTIVE_FAILURES and not sstate.get("alert_sent", False):
            alert_now = True
            alert_reason = f"Confirmed down by strategy '{strategy}' and {sstate['consecutive_failures']} consecutive failures."
        
        # Check the 'minutes down' threshold (secondary alert check)
        if not alert_now and not sstate.get("alert_sent", False) and sstate.get("down_since") and ALERT_MINUTES_DOWN > 0:
            try:
                ds = sstate["down_since"]
                ds_dt = datetime.fromisoformat(ds).replace(tzinfo=timezone.utc)
                down_minutes = (datetime.now(timezone.utc) - ds_dt).total_seconds() / 60.0
                
                if down_minutes >= ALERT_MINUTES_DOWN:
                    alert_now = True
                    alert_reason = f"Confirmed down by strategy '{strategy}' and down time reached >= {ALERT_MINUTES_DOWN} minutes"
            except Exception:
                pass

        if alert_now:
            if EMAIL_ENABLED and EMAIL_TO and EMAIL_USER and EMAIL_PASS:
                try:
                    send_email_alert(name, final_result, alert_reason)
                except Exception:
                    logging.exception("Failed to send alert email")
            logging.critical("ALERT SENT for %s: %s", name, alert_reason)
            sstate["alert_sent"] = True
            
    else:
        # Site is UP/Recovered
        if sstate.get("alert_sent", False):
            # Send recovery email only if a previous alert was sent
            if EMAIL_ENABLED and EMAIL_TO and EMAIL_USER and EMAIL_PASS:
                try:
                    send_recovery_email(name, final_result)
                except Exception:
                    logging.exception("Failed to send recovery email")
            logging.info("RECOVERY for %s", name)
            
        # CRITICAL FIX: Reset the state fields upon confirmed UP/Recovery
        sstate["alert_sent"] = False
        sstate["consecutive_failures"] = 0
        sstate["down_since"] = None
        
    sstate["last_status"] = final_result.get("Status")
    site_state[name] = sstate
    save_site_state(site_state) # CRITICAL: SAVE the updated state
    
    final_result["Probes Summary"]["considered_down"] = considered_down
    return final_result

# ---------------------------
# Email helpers 
# ---------------------------

def _send_email_generic(subject, body, is_html=False):
    """Generic function to send an email, supporting HTML content."""
    if not EMAIL_ENABLED or not EMAIL_TO or not EMAIL_USER or not EMAIL_PASS:
        logging.warning("Email reports disabled or credentials/recipient not fully set in .env.")
        return

    try:
        if is_html:
            msg = MIMEMultipart("alternative")
            msg.attach(MIMEText(body, 'html'))
        else:
            msg = MIMEText(body)
        
        msg['Subject'] = subject
        msg['From'] = EMAIL_FROM
        msg['To'] = ", ".join(EMAIL_TO)

        recipients = [r.strip() for r in EMAIL_TO if r.strip()]

        smtp_server = EMAIL_SMTP or "smtp.gmail.com"
        
        if EMAIL_PORT == 465:
            with smtplib.SMTP_SSL(smtp_server, EMAIL_PORT, timeout=10) as s:
                s.login(EMAIL_USER, EMAIL_PASS)
                s.sendmail(EMAIL_FROM, recipients, msg.as_string())
        else:
            with smtplib.SMTP(smtp_server, EMAIL_PORT, timeout=10) as s:
                s.ehlo()
                try: s.starttls(); s.ehlo()
                except Exception: pass
                s.login(EMAIL_USER, EMAIL_PASS)
                s.sendmail(EMAIL_FROM, recipients, msg.as_string())
        
        logging.info("Successfully sent email: %s", subject)

    except Exception as e:
        logging.error("Failed to send email: %s", e)
        logging.error(traceback.format_exc())

def send_email_alert(site_name, final_result, reason):
    try:
        subject = f"🚨 CRITICAL ALERT: {site_name} - DOWN"
        body = f"""
        <html><body>
        <div style="border: 2px solid red; padding: 15px; border-radius: 8px; background-color: #ffe0e0;">
            <h3 style="color: red;">Site Down Alert!</h3>
            <p><strong>Site:</strong> {site_name}</p>
            <p><strong>URL:</strong> <a href="{final_result.get('URL')}">{final_result.get('URL')}</a></p>
            <p><strong>Status:</strong> {final_result.get('Status')}</p>
            <p><strong>Reason:</strong> {reason}</p>
            <p><strong>Time (UTC):</strong> {datetime.now(timezone.utc).isoformat()}</p>
            <p><strong>Notes:</strong> {final_result.get('Notes','')}</p>
            <p style="font-size: 10px;">Probes Summary: {json.dumps(final_result.get('Probes Summary', {}), indent=2)}</p>
        </div>
        </body></html>
        """
        _send_email_generic(subject, body, is_html=True)
    except Exception:
        logging.exception("Failed to send alert email")

def send_recovery_email(site_name, final_result):
    try:
        subject = f"✅ RECOVERY: {site_name} - UP"
        body = f"""
        <html><body>
        <div style="border: 2px solid green; padding: 15px; border-radius: 8px; background-color: #e0ffe0;">
            <h3 style="color: green;">Site Recovery!</h3>
            <p><strong>Site:</strong> {site_name}</p>
            <p><strong>URL:</strong> <a href="{final_result.get('URL')}">{final_result.get('URL')}</a></p>
            <p><strong>Status:</strong> {final_result.get('Status')}</p>
            <p><strong>Time (UTC):</strong> {datetime.now(timezone.utc).isoformat()}</p>
        </div>
        </body></html>
        """
        _send_email_generic(subject, body, is_html=True)
    except Exception:
        logging.exception("Failed to send recovery email")

# Helper function to parse ISO time, accounting for dateutil_parser fallback
def parse_time(iso_str):
    if not iso_str:
        return None
    try:
        return datetime.fromisoformat(iso_str).astimezone(dateutil_tz.gettz('Asia/Kolkata'))
    except ValueError:
        try:
            return dateutil_parser.parse(iso_str).astimezone(dateutil_tz.gettz('Asia/Kolkata'))
        except Exception:
            return None

def generate_hourly_summary(start_time_ist, end_time_ist):
    """Reads logs between start_time_ist and end_time_ist and generates a summary."""
    
    hourly_status = {} 
    summary_metrics = {}
    
    try:
        with FileLock(LOCK_FILE, timeout=10):
            with open(LOG_FILE, 'r', newline='', encoding='utf-8') as f:
                reader = csv.DictReader(f)
                for row in reader:
                    log_dt_ist = parse_time(row.get('DateTime', ''))
                    
                    if log_dt_ist and start_time_ist <= log_dt_ist < end_time_ist:
                        site_name = row.get('Website Name', 'Unknown Site')
                        status = row.get('Status', 'Unknown')
                        ttfb_ms = row.get('HTTP TTFB (ms)')
                        
                        log_key = log_dt_ist.strftime("%d %H")
                        hourly_status.setdefault(site_name, {})
                        hourly_status[site_name][log_key] = status
                        
                        summary_metrics.setdefault(site_name, {
                            'total_checks': 0, 'down_checks': 0, 'slow_checks': 0,
                            'total_ttfb': 0.0, 'ttfb_count': 0
                        })
                        
                        metrics = summary_metrics[site_name]
                        metrics['total_checks'] += 1
                        
                        if status.startswith('Down'):
                            metrics['down_checks'] += 1
                        elif 'Slow' in status:
                             metrics['slow_checks'] += 1
                        
                        try:
                            ttfb_val = float(ttfb_ms)
                            if ttfb_val > 0:
                                metrics['total_ttfb'] += ttfb_val
                                metrics['ttfb_count'] += 1
                        except Exception:
                            pass
                        
    except Exception as e:
        logging.error(f"Error reading or processing log file for report: {e}")
        return {}, {}
    
    return hourly_status, summary_metrics

def generate_and_send_daily_report(now_ist):
    """Calculates the reporting window and generates the HTML summary."""
    
    ist_tz = dateutil_tz.gettz('Asia/Kolkata')
    
    if now_ist.hour == 17 and now_ist.minute == 0: 
        report_type = "Daily Business Hours (9 AM to 5 PM)"
        end_time_ist = now_ist.replace(second=0, microsecond=0)
        start_time_ist = end_time_ist.replace(hour=9, minute=0, second=0, microsecond=0)
        
    elif now_ist.hour == 9 and now_ist.minute == 0: 
        report_type = "Overnight & Morning (5 PM to 9 AM)"
        end_time_ist = now_ist.replace(second=0, microsecond=0)
        start_time_ist = end_time_ist.replace(hour=17, minute=0, second=0, microsecond=0) - timedelta(days=1)
        
    else:
        logging.error("Report triggered outside of 9:00 AM or 5:00 PM schedule.")
        return None 
    
    hourly_summary, summary_metrics = generate_hourly_summary(start_time_ist, end_time_ist)
    
    if not hourly_summary:
        logging.warning("No log data available in the required window. Skipping email.")
        return now_ist.isoformat()

    all_site_names = sorted(summary_metrics.keys())
    
    hour_range = []
    current_time_pointer = start_time_ist.replace(minute=0, second=0, microsecond=0)
    
    while current_time_pointer < end_time_ist:
        hour_range.append(current_time_pointer)
        current_time_pointer += timedelta(hours=1)
        if len(hour_range) > 30: break 
            
    # --- HTML Building (Retained from previous response for consistency) ---
    report_time = now_ist.strftime("%Y-%m-%d %I:%M %p IST")
    report_period = f"**{start_time_ist.strftime('%Y-%m-%d %I:%M %p')}** to **{end_time_ist.strftime('%Y-%m-%d %I:%M %p')}**"
    
    html_body = f"""
    <html>
    <head>
        <style>
            body {{ font-family: Arial, sans-serif; line-height: 1.6; color: #333; }}
            .container {{ max-width: 900px; margin: auto; padding: 20px; border: 1px solid #ddd; border-radius: 5px; background-color: #fcfcfc; }}
            h2 {{ color: #004d99; border-bottom: 2px solid #004d99; padding-bottom: 5px; }}
            h3 {{ color: #008080; border-bottom: 1px solid #eee; padding-bottom: 5px; margin-top: 30px;}}
            .data-table {{ width: 100%; border-collapse: collapse; margin-top: 15px; table-layout: auto; }}
            .data-table th, .data-table td {{ border: 1px solid #ddd; padding: 8px 10px; text-align: left; font-size: 13px; }}
            .data-table th {{ background-color: #004d99; color: #fff; text-align: center; }}
            .data-table td:first-child {{ font-weight: bold; text-align: left; }}
            .data-table .site-name {{ text-align: left; font-weight: bold; width: 180px; }}

            .status-ok {{ color: #155724; }}
            .status-warn {{ color: #856404; font-weight: bold; }}
            .status-fail {{ color: #721c24; font-weight: bold; }}
            
            .hourly-grid {{ table-layout: fixed; }}
            .hourly-grid th {{ font-size: 11px; padding: 3px 0; }}
            .hourly-grid td {{ padding: 2px 0; font-size: 11px; text-align: center; }}
            .grid-up {{ background-color: #c3e6cb; }}
            .grid-slow {{ background-color: #ffeeba; }}
            .grid-down {{ background-color: #f5c6cb; }}
            .grid-none {{ background-color: #f8f9fa; color: #999; }}
        </style>
    </head>
    <body>
        <div class="container">
            <h2>ORSAC Monitor - {report_type} Summary</h2>
            <p><strong>Report Generated:</strong> {report_time}</p>
            <p><strong>Reporting Period:</strong> {report_period} IST</p>
            <p style="border-bottom: 1px solid #ddd; padding-bottom: 10px;">This report summarizes the performance for all monitored sites during the specified period.</p>

            <h3>1. Executive Performance Summary (Overall Period)</h3>
            <table class="data-table">
                <tr>
                    <th class="site-name">Website Name</th>
                    <th>Total Checks</th>
                    <th>Downtime (Checks)</th>
                    <th>Uptime %</th>
                    <th>Avg. Response (TTFB)</th>
                </tr>
    """
    
    for site_name in all_site_names:
        metrics = summary_metrics[site_name]
        total = metrics['total_checks']
        down = metrics['down_checks']
        slow = metrics['slow_checks']
        uptime_percent_val = ((total - down) / total) * 100 if total > 0 else 100.0
        uptime_percent = f"{uptime_percent_val:.2f}%"
        
        if down > 0:
            uptime_class = "status-fail"
        elif slow > 0:
            uptime_class = "status-warn"
        else:
            uptime_class = "status-ok"

        avg_ttfb = f"{metrics['total_ttfb'] / metrics['ttfb_count']:.2f} ms" if metrics['ttfb_count'] > 0 else "N/A"
        down_checks_str = f"{down} (Slow: {slow})"
        
        html_body += f"""
                <tr>
                    <td class="site-name" style="text-align: left;"><a href="{site_name} URL Placeholder">{site_name}</a></td>
                    <td>{total}</td>
                    <td class="{"status-fail" if down > 0 else "status-ok"}">{down_checks_str}</td>
                    <td class="{uptime_class}">{uptime_percent}</td>
                    <td>{avg_ttfb}</td>
                </tr>
        """
    html_body += "</table>"
    
    html_body += f"""
            <h3>2. Hourly Activity Grid (Last Logged Status per Hour)</h3>
            <p>Status is for the hour starting at the time shown (IST). Hover over cells for full status details.</p>
            <table class="data-table hourly-grid">
                <tr><th class="site-name">Website Name</th>"""
    
    for dt_obj in hour_range:
        display_hour = dt_obj.strftime("%H:%M") 
        html_body += f"<th>{display_hour}</th>"
    html_body += "</tr>"

    for site_name in all_site_names:
        html_body += f"<tr><td class='site-name'>{site_name}</td>"
        
        for dt_obj in hour_range:
            log_key = dt_obj.strftime("%d %H")
            raw_status = hourly_summary.get(site_name, {}).get(log_key, 'No Log')
            
            if raw_status.startswith('Up') and 'Slow' not in raw_status:
                status_class = 'grid-up'
                display_char = 'U' 
            elif 'Slow' in raw_status:
                status_class = 'grid-slow'
                display_char = 'S' 
            elif raw_status.startswith('Down'):
                status_class = 'grid-down'
                display_char = 'D' 
            else:
                status_class = 'grid-none'
                display_char = '-'
            
            html_body += f'<td class="{status_class}" title="{raw_status}">{display_char}</td>'
        
        html_body += "</tr>"

    html_body += """
            </table>
            <p style="margin-top: 15px;">
                <strong>Legend:</strong> 
                <span class="grid-up" style="padding: 2px 5px;">U (Up/Normal)</span> 
                &middot; <span class="grid-slow" style="padding: 2px 5px;">S (Up - Slow)</span> 
                &middot; <span class="grid-down" style="padding: 2px 5px;">D (Down/Failed)</span>
                &middot; <span class="grid-none" style="padding: 2px 5px; color: #333;">- (No Check/Log)</span>
            </p>
        </div>
    </body>
    </html>
    """
    # --- END HTML Building ---

    subject = f"ORSAC Monitor {report_type} Summary: {now_ist.strftime('%d-%b %I:%M %p')}"
    _send_email_generic(subject, html_body, is_html=True) 
    
    return now_ist.isoformat()

# ---------------------------
# Wrapper: retries + external verification
# ---------------------------
def verify_with_retries_and_external(site):
    name = site.get("name") or site.get("Website") or site.get("url")
    url = site.get("url") or site.get("URL") or ""
    hostname = get_hostname(url or name)
    sensitive = bool(site.get("sensitive", False))
    strategy = site.get("confirm_strategy", "all" if sensitive else "majority")

    local = check_site_core(site)
    if local is None:
        return None

    status = local.get("Status", "")
    local_failure = isinstance(status, str) and status.lower().startswith("down")

    if not local_failure:
        local["Probes Summary"] = {"local_ok": True}
        return process_result_and_maybe_alert(local)

    # Retries loop (skipped if RETRY_ATTEMPTS is 0)
    logging.debug("[%s] initial down -> retries=%s delay=%s", name, RETRY_ATTEMPTS, RETRY_DELAY)
    backoff = RETRY_DELAY
    for i in range(RETRY_ATTEMPTS):
        time.sleep(backoff)
        retry = check_site_core(site)
        if retry is None:
            backoff *= 2; continue
        rstatus = retry.get("Status", "")
        if not (isinstance(rstatus, str) and rstatus.lower().startswith("down")):
            retry["Probes Summary"] = {"local_ok_after_retry": True, "retry_index": i+1}
            return process_result_and_maybe_alert(retry)
        local = retry
        backoff *= 2

    # External probes (for confirmation strategy)
    ext_dns_results = {}
    for ns in EXTERNAL_DNS_SERVERS:
        try:
            ext_dns_results[ns] = probe_external_dns(hostname, ns, timeout=3)
        except Exception:
            ext_dns_results[ns] = False

    ext_http_results = {}
    for probe in EXTERNAL_HTTP_PROBES:
        try:
            ext_http_results[probe] = probe_external_http(url, probe, timeout=EXTERNAL_CHECK_TIMEOUT)
        except Exception:
            ext_http_results[probe] = False

    local["Probes Summary"] = {
        "local_status": local.get("Status"),
        "external_dns": ext_dns_results,
        "external_http": ext_http_results,
        "confirm_strategy": strategy
    }

    return process_result_and_maybe_alert(local)

# ---------------------------
# run checks and log rows
# ---------------------------
def run_checks_and_log():
    rows = []
    if not sites:
        logging.error("No sites configured. Please check sites.yaml or configuration.")
        return

    try:
        for site in sites:
            try:
                if site is None or not isinstance(site, dict):
                    logging.error("Found a non-dictionary/None entry in the 'sites' list. Skipping.")
                    continue
                
                if not bool(site.get("enabled", True)):
                    continue
                res = verify_with_retries_and_external(site)
                if res:
                    rows.append(res)
            except Exception:
                site_name_safe = site.get("name") if isinstance(site, dict) else "Unknown/Corrupted Site Object"
                logging.exception("Error checking site %s", site_name_safe)
    finally:
        if not rows:
            logging.warning("No results produced during this run.")
        write_log_rows(rows)

# ---------------------------
# CLI diagnostics
# ---------------------------
def diag_url(url):
    print("Diagnostic phase breakdown for:", url)
    phases = measure_http_phases(url, timeout=DEFAULT_HTTP_CHECK_TIMEOUT, max_first_bytes=65536)
    print(json.dumps(phases, indent=2))
    return phases

# ---------------------------
# main loop (FIXED)
# ---------------------------
def monitor_loop():
    
    ist_tz = dateutil_tz.gettz('Asia/Kolkata')
    
    if FORCE_RUN_ON_START:
        try:
            logging.info("FORCE_RUN_ON_START enabled — running initial pass.")
            run_checks_and_log()
        except Exception:
            logging.error("Initial forced run failed (check sites.yaml and basic libraries).")
            
    # initial run
    try:
        run_checks_and_log()
    except Exception:
        logging.exception("Initial run failed.")

    logging.info("Entering interval monitor loop (interval %s seconds)", MONITOR_INTERVAL)
    while True:
        start = time.time()
        
        # --- CRITICAL FIX: Reload the state from disk at the beginning of the loop ---
        global DAILY_REPORT_STATE
        DAILY_REPORT_STATE = load_report_state() 
        global site_state
        site_state = load_site_state()
        # --- END CRITICAL FIX ---
        
        # --- Daily Report Check ---
        now_ist = datetime.now(ist_tz)
        last_report_time_ist = parse_time(DAILY_REPORT_STATE.get("last_report_time"))
        
        report_sent = False
        for report_hour, report_minute in REPORT_TIMES_IST:
            
            scheduled_time_ist = now_ist.replace(hour=report_hour, minute=report_minute, second=0, microsecond=0)
            
            if now_ist >= scheduled_time_ist and scheduled_time_ist > last_report_time_ist:
                
                logging.info("Scheduled report time reached (%02d:%02d IST). Generating and sending HOURLY SUMMARY.", report_hour, report_minute)
                
                new_report_time_iso = generate_and_send_daily_report(scheduled_time_ist)
                
                if new_report_time_iso:
                    DAILY_REPORT_STATE["last_report_time"] = new_report_time_iso
                    save_report_state(DAILY_REPORT_STATE)
                    report_sent = True
                    break 

        # --- End Daily Report Check ---

        try:
            run_checks_and_log()
        except Exception:
            logging.exception("Error during scheduled run")
        elapsed = time.time() - start
        time.sleep(max(1, MONITOR_INTERVAL - elapsed))

if __name__ == "__main__":
    if "--run-now" in sys.argv:
        run_checks_and_log()
        sys.exit(0)
    if "--diag" in sys.argv:
        idx = sys.argv.index("--diag")
        if idx + 1 < len(sys.argv):
            target = sys.argv[idx + 1]
            diag_url(target)
            sys.exit(0)
        else:
            print("Usage: monitor_backend.py --diag https://example.org")
            sys.exit(1)
    if not sites:
        print("Fatal: No sites loaded from config. Exiting.")
        sys.exit(1)
    monitor_loop()
