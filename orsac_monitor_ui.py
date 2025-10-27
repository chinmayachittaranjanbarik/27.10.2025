import os
import sys
import logging
import subprocess
import yaml
import numpy as np
import pandas as pd
import streamlit as st
from datetime import datetime, timedelta, date, timezone
from filelock import FileLock, Timeout
from dotenv import dotenv_values
from streamlit_echarts import st_echarts
from streamlit_autorefresh import st_autorefresh
from dateutil import parser as dateutil_parser
from dateutil import tz as dateutil_tz
import math
import json
import base64

# --- Robot Constants ---
ROBOT_NAME = "ORSA-AI"

# --- NEW SLA CONSTANTS ---
DEFAULT_SLA_TARGET = 99.99
SLA_WINDOW_DAYS_DEFAULT = 30 # For default SLA KPI calculation
# --- END NEW ---

# ==================================================================================================
# CORE CONFIGURATION & SETUP
# ==================================================================================================
try:
    env_vars = dotenv_values()
    # CRITICAL FIX: Corrected variable name and comparison logic
    for key, value in env_vars.items():
        if key is not None and value is not None:
            os.environ[key] = value
except Exception as e:
    logging.warning("Failed to load environment variables from .env: %s", e)

CONFIG_FILE = os.getenv("SITES_YAML", "sites.yaml")
LOG_FILE = os.getenv("LOG_FILE", "website_monitor_log.csv")
LOCK_FILE = LOG_FILE + ".lock"
SITE_STATE_FILE = os.getenv("SITE_STATE_FILE", "site_state.json")
SITE_STATE_LOCK = SITE_STATE_FILE + ".lock"

LOG_LEVEL = os.getenv("LOG_LEVEL", "INFO").upper()
logging.basicConfig(level=getattr(logging, LOG_LEVEL, logging.INFO),
                    format="%(asctime)s - %(levelname)s - %(message)s")

IST_TZ = "Asia/Kolkata"
IST_LABEL = "IST"
LOG_PAGE_SIZE = 20 

# Runtime overrides
try:
    MONITOR_INTERVAL = int(os.getenv("MONITOR_INTERVAL", 1800))
except Exception:
    MONITOR_INTERVAL = 1800
try:
    SSL_ALERT_DAYS = int(os.getenv("SSL_ALERT_DAYS", 30))
except Exception:
    SSL_ALERT_DAYS = 30
try:
    RESPONSE_TIME_THRESHOLD = float(os.getenv("RESPONSE_TIME_THRESHOLD", 3000)) 
except Exception:
    RESPONSE_TIME_THRESHOLD = 3000.0
try:
    DEFAULT_TIMEOUT = int(os.getenv("DEFAULT_TIMEOUT", 10))
except Exception:
    DEFAULT_TIMEOUT = 10

# NEW PROBE INFO (READ FROM ENV)
PROBE_NODE = os.getenv("PROBE_NODE", "ORSAC-PROBE-01")
PROBE_REGION = os.getenv("PROBE_REGION", "ODISHA")


# Calculate expected interval in minutes (used for downtime estimation)
MONITOR_INTERVAL_MINUTES = MONITOR_INTERVAL / 60 

USE_ICMP_BY_DEFAULT = os.getenv("USE_ICMP_BY_DEFAULT", "true").lower() in ("1", "true", "yes")
START_BACKEND = os.getenv("START_BACKEND", "true").lower() in ("1", "true", "yes")

MONITOR_SCRIPT = "monitor_backend.py"

# ------------------------------
# Helper: sanitize options to JSON-serializable types (Needed for ECharts)
# ------------------------------
def _to_native(x):
    """Convert numpy / pandas scalar to native python types."""
    if x is None:
        return None
    try:
        if pd.isna(x):
            return None
    except Exception:
        pass
    if isinstance(x, (np.integer, np.int64, np.int32)):
        return int(x)
    if isinstance(x, (np.floating, np.float64, np.float32)):
        return float(x)
    if isinstance(x, (np.bool_, bool)):
        return bool(x)
    if isinstance(x, (pd.Timestamp, datetime)):
        try:
            return str(x)
        except Exception:
            return x.isoformat() if hasattr(x, "isoformat") else str(x)
    if isinstance(x, np.ndarray):
        return [_to_native(y) for y in x.tolist()]
    if isinstance(x, pd.Series):
        return [_to_native(y) for y in x.tolist()]
    if isinstance(x, (int, float, str, bool)):
        return x
    try:
        return int(x)
    except Exception:
        try:
            return float(x)
        except Exception:
            return str(x)

def sanitize_for_json(obj):
    """Recursively convert an object (dict/list) to JSON-serializable Python builtins."""
    if isinstance(obj, dict):
        out = {}
        for k, v in obj.items():
            out[str(k)] = sanitize_for_json(v)
        return out
    elif isinstance(obj, list):
        return [sanitize_for_json(v) for v in obj]
    elif isinstance(obj, tuple):
        return [sanitize_for_json(v) for v in obj]
    else:
        return _to_native(obj)

# ------------------------------
# Backend Control Functions
# ------------------------------
def run_monitor_instant_check(site_name=None):
    """Starts the backend script with --run-now flag for a single check."""
    try:
        cmd = [sys.executable, MONITOR_SCRIPT, "--run-now"]
        # NEW: Conditional site specific check (requires backend logic to implement)
        if site_name:
             # The current backend doesn't support --site, so we just run the whole check 
             # and rely on the quick refresh. If it did, the command would be:
             # cmd = [sys.executable, MONITOR_SCRIPT, "--run-site", site_name]
             logging.info(f"Starting instant check for {site_name} (running full check)...")
        else:
            logging.info("Starting instant check...")
            
        p = subprocess.Popen(cmd)
        p.wait()
        # CRITICAL: Clear the cache *before* rerunning to ensure fresh data load
        st.cache_data.clear() 
        st.rerun() 
    except Exception as e:
        st.error(f"Failed to run instant check: {e}")
        logging.error(f"Failed to run instant check: {e}")

# NEW: Wrapper for single-site recheck
def run_monitor_instant_check_site(site_name):
     run_monitor_instant_check(site_name)


# ------------------------------
# Data Loading and Utility Functions
# ------------------------------
def parse_dt_flexible_scalar(x):
    """Parses a flexible date string to a timezone-aware Pandas Timestamp."""
    try:
        if pd.isna(x):
            return pd.NaT
        t = pd.to_datetime(x, utc=True, errors="coerce")
        if not pd.isna(t):
            return t
    except Exception:
        pass
    try:
        dt = dateutil_parser.parse(str(x), fuzzy=True)
        ts = pd.Timestamp(dt)
        ts = ts.tz_localize("UTC") if ts.tzinfo is None else ts.tz_convert("UTC")
        return ts
    except Exception:
        return pd.NaT

def parse_dt_flexible_series(series):
    """Applies flexible date parsing across a Pandas Series."""
    try:
        parsed = pd.to_datetime(series, utc=True, errors="coerce")
    except Exception:
        # Fallback creation: start with NaN and try to fill (ensure dtype is UTC)
        parsed = pd.Series([pd.NaT] * len(series), index=series.index, dtype='datetime64[ns, UTC]')
        
    mask = parsed.isna()
    if mask.any():
        parsed_fallback = series[mask].apply(parse_dt_flexible_scalar)
        
        # Explicitly convert fallback series to UTC datetime to avoid FutureWarning
        parsed_fallback = pd.to_datetime(parsed_fallback, utc=True, errors='coerce')

        parsed.loc[mask] = parsed_fallback
    return parsed

def to_ist_string(ts):
    """Converts UTC timestamp to IST string format."""
    try:
        t = parse_dt_flexible_scalar(ts)
        if pd.isna(t):
            return "N/A"
        t_ist = t.tz_convert(IST_TZ)
        return t_ist.strftime("%Y-%m-%d %H:%M:%S ") + IST_LABEL
    except Exception:
        return str(ts)

# New: Function to convert DataFrame to CSV for download
def convert_df_to_csv(df):
    """Converts a DataFrame to CSV format."""
    df_copy = df.copy()
    
    if "DateTime" in df_copy.columns:
        df_copy["DateTime"] = df_copy["DateTime"].apply(lambda x: to_ist_string(x) if pd.notna(x) else x)

    return df_copy.to_csv(index=False).encode('utf-8')

@st.cache_data(ttl=20)
def load_data():
    """
    Loads and preprocesses data from the log CSV file.
    """
    if not os.path.exists(LOG_FILE) or os.stat(LOG_FILE).st_size == 0:
        return pd.DataFrame()
    try:
        with FileLock(LOCK_FILE, timeout=5):
            df = pd.read_csv(LOG_FILE, keep_default_na=True)
    except Exception:
        try:
            df = pd.read_csv(LOG_FILE, keep_default_na=True)
        except Exception:
            return pd.DataFrame()

    df.columns = df.columns.str.strip()
    if "DateTime" in df.columns: df["DateTime"] = parse_dt_flexible_series(df["DateTime"])
    for c in df.select_dtypes(include=["object"]).columns: df[c] = df[c].astype(str).str.strip().str.replace(r"^nan$", "", regex=True)
    
    # --- Clean up Old/Deprecated Columns ---
    df = df.drop(columns=["HTTP Time (ms)", "Domain Days Left", "Domain Expiry Date"], errors='ignore')

    # List of all numeric columns, including the new phase timings
    numeric_cols = [
        "Ping (ms)", 
        "Connection Time (ms)", 
        "TCP Connect (ms)", "TLS Handshake (ms)",
        "DNS Time (ms)", "HTTP TTFB (ms)", "HTTP FirstChunk (ms)", 
        "HTTP Total (ms)", "Content Size (KB)", "SSL Days Left", 
        "Redirects"
    ]

    for col in numeric_cols:
        if col in df.columns:
            # Map failure strings to None before converting to numeric
            # We explicitly include "Partial Fail" and "N/A" here, but the backend is now
            # configured to log None or "" for failed numeric values, simplifying this step.
            df[col] = df[col].replace([
                "N/A", "Failed", "Error", "WHOIS Failed", "Restricted", 
                "Failed (No Response)", "Library Missing", "No IP/Skipped", "Partial Fail"
            ], None)
            df[col] = pd.to_numeric(df[col], errors="coerce")
    
    # --- CALCULATE CONNECTION TIME (DNS + TCP) - TLS OMITTED ---
    if "DNS Time (ms)" in df.columns and "TCP Connect (ms)" in df.columns:
        dns_filled = df["DNS Time (ms)"].fillna(0)
        tcp_filled = df["TCP Connect (ms)"].fillna(0)
        df["Connection Time (ms)"] = dns_filled + tcp_filled
        df.loc[(df["DNS Time (ms)"].isna()) & (df["TCP Connect (ms)"].isna()), "Connection Time (ms)"] = pd.NA
    else:
        df["Connection Time (ms)"] = pd.NA
    
    # --- END CALCULATE CONNECTION TIME (TLS OMITTED) ---

    # NEW: Normalize status column
    if "status_norm" not in df.columns:
        # Fallback for old logs: compute status_norm from old Status
        df["status_norm"] = df["Status"].astype(str).str.strip().str.lower().apply(
            lambda s: 'up_slow' if 'slow' in s else ('down_http' if 'down' in s else ('up' if 'up' in s else 'unknown'))
        )
    
    if "Website Name" not in df.columns:
        if "Website" in df.columns: df = df.rename(columns={"Website": "Website Name"})
        elif "URL" in df.columns: df["Website Name"] = df["URL"].astype(str)
        else: df["Website Name"] = df.index.astype(str)
        
    if "SSL Expiry Date" in df.columns: df["SSL Expiry Date Parsed"] = parse_dt_flexible_series(df["SSL Expiry Date"])
    else: df["SSL Expiry Date Parsed"] = pd.NaT

    return df

def load_sites_yaml(path=CONFIG_FILE):
    """Loads site configuration from the YAML file."""
    try:
        with open(path, "r", encoding="utf-8") as f:
            cfg = yaml.safe_load(f) or {}
            # Ensure we always return a list, even if sites is missing or None
            return cfg.get("sites", []) or [] 
    except Exception:
        return []

def load_site_state(path=SITE_STATE_FILE):
    """Loads persistent site state for alerting logic."""
    if not os.path.exists(path):
        return {}
    
    try:
        with FileLock(SITE_STATE_LOCK, timeout=5):
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            logging.debug("Cannot read site state file; returning empty.")
            return {}

# NEW: Function to save maintenance state
def save_maintenance_state(site_name, is_muted, muted_until=None):
    """Updates the site_state.json with maintenance mute status."""
    global site_state
    
    try:
        sstate = load_site_state()
        sstate.setdefault(site_name, {})
        
        if is_muted and muted_until:
            sstate[site_name]["muted_until"] = muted_until.isoformat()
            sstate[site_name]["history"] = sstate[site_name].get("history", [])
            sstate[site_name]["history"].insert(0, {
                "time": datetime.now(timezone.utc).isoformat(),
                "status": "muted",
                "reason": f"Muted manually until {muted_until.strftime('%Y-%m-%d %H:%M')}",
                "log_type": "manual_mute"
            })
        else:
            sstate[site_name]["muted_until"] = None
            sstate[site_name]["history"] = sstate[site_name].get("history", [])
            sstate[site_name]["history"].insert(0, {
                "time": datetime.now(timezone.utc).isoformat(),
                "status": sstate[site_name].get("last_status", "unknown"),
                "reason": "Mute lifted manually",
                "log_type": "manual_unmute"
            })
        
        # Call the backend's save function (if available) or implement logic here
        # Since we cannot call a backend function directly, we'll manually implement 
        # the save logic here, mirroring the backend's FileLock/rename for safety.
        temp_file = SITE_STATE_FILE + ".tmp"
        
        with open(temp_file, "w", encoding="utf-8") as f:
            json.dump(sstate, f, indent=2, default=str)
        
        with FileLock(SITE_STATE_LOCK, timeout=10):
            if os.path.exists(SITE_STATE_FILE):
                try: os.remove(SITE_STATE_FILE)
                except Exception: pass 
            os.rename(temp_file, SITE_STATE_FILE)
            
        st.cache_data.clear()
        st.rerun()

    except Exception as e:
        st.error(f"Error saving maintenance state: {e}")
        logging.error(f"Error saving maintenance state: {e}")

def status_color(status_norm):
    """Returns a color hex code based on canonical site status (Green/Red/Orange)."""
    try:
        if isinstance(status_norm, str):
            s = status_norm.strip().lower()
            if s.startswith("up"):
                if s == "up_slow":
                    return "#ffc107"  # Amber/Yellow
                return "#198754"  # Green
            
            if s.startswith("down"):
                return "#dc3545"  # Red
            
            if s in ("unknown", "n/a"):
                return "#6c757d"  # Gray
            
            # Catchall for down_dns, down_keyword, etc.
            if "down_" in s: 
                 return "#dc3545" # Red
                
    except Exception:
        pass
    return "#6c757d"  # Gray

def safe_float_or_none(x):
    """Converts numeric values to float, returns None if non-numeric/failure string."""
    try:
        val = pd.to_numeric(x, errors='coerce')
        return float(val) if pd.notna(val) else None
    except Exception:
        return None

def format_numeric_columns(df_obj, cols):
    """
    Formates numeric columns in a DataFrame, leaving failure strings as-is.
    """
    for col in cols:
        if col in df_obj.columns:
            def _fmt(x):
                # Try to handle strings first to retain error messaging
                sx = str(x).strip()
                if sx in ["Failed (No Response)", "Library Missing", "No IP/Skipped", "Error", "Failed", "Partial Fail"]:
                    return "Ping Error" if col == "Ping (ms)" else "Error"
                
                # If it's not a known error string, try to format as a number
                try:
                    val = float(x)
                    if pd.notna(val):
                        return f"{val:.2f}"
                except (ValueError, TypeError):
                    pass
                
                return sx
                
            # NOTE: We skip applying _fmt on 'status_norm' which should be a clean string
            df_obj[col] = df_obj[col].apply(_fmt)
    return df_obj

# --- NEW: Downtime Duration Formatting ---
def format_timedelta(td):
    """Formats a timedelta object into a readable string (Hh Mm Ss)."""
    if pd.isna(td):
        return "N/A"
    
    total_seconds = int(td.total_seconds())
    if total_seconds <= 0:
        return "0m 0s"
        
    hours, remainder = divmod(total_seconds, 3600)
    minutes, seconds = divmod(remainder, 60)
    
    parts = []
    if hours > 0:
        parts.append(f"{hours}h")
    if minutes > 0 or (hours == 0 and seconds > 0): 
        parts.append(f"{minutes}m")
    if seconds > 0 and hours == 0 and minutes == 0: 
        parts.append(f"{seconds}s")
        
    return " ".join(parts) if parts else "0s"

# NEW: Function to compute SLA (Uptime Percentage for a given window)
def calculate_sla(df_site_filtered, window_days, target_sla=DEFAULT_SLA_TARGET):
    """Calculates Uptime % for a specific site over a given window."""
    
    if df_site_filtered.empty:
        return 100.0, timedelta(0)

    # Down includes 'down', 'error', 'fail'. We use the canonical status_norm here.
    df_site_filtered['is_downtime'] = df_site_filtered['status_norm'].str.startswith("down", na=False)
    
    total_checks = len(df_site_filtered)
    failure_checks = df_site_filtered['is_downtime'].sum()
    success_checks = total_checks - failure_checks
    
    if total_checks == 0:
        return 100.0, timedelta(0)
    
    # --- Uptime Percentage Calculation ---
    uptime_pct = (success_checks / total_checks) * 100
    
    # --- Downtime Duration Approximation ---
    downtime_td = timedelta(0)
    in_downtime = False
    downtime_start = None
    
    # Find the bounds of the filtered period
    start_ts = df_site_filtered['DateTime'].min()
    end_ts = df_site_filtered['DateTime'].max()

    for i in range(len(df_site_filtered)):
        current_time = df_site_filtered['DateTime'].iloc[i]
        is_down = df_site_filtered['is_downtime'].iloc[i]

        if is_down and not in_downtime:
            in_downtime = True
            downtime_start = current_time
            
        elif not is_down and in_downtime:
            # We approximate the duration as the time elapsed from downtime_start to the first UP check
            duration = current_time - downtime_start
            downtime_td += duration
            in_downtime = False
            downtime_start = None

    # If the period ends while the site is still down
    if in_downtime and downtime_start:
        duration = end_ts - downtime_start 
        downtime_td += duration

    return uptime_pct, downtime_td


# --- NEW: Historical Uptime Analysis Core ---
@st.cache_data(ttl=60*5) # Cache for 5 minutes
def analyze_historical_uptime(df_full, start_date, end_date):
    """
    Analyzes historical data for uptime percentage, downtime duration, 
    and prepares data for a timeline, based on a date range.
    """
    if df_full.empty or 'DateTime' not in df_full.columns or df_full['DateTime'].isna().all():
        return pd.DataFrame(), pd.DataFrame(), pd.DataFrame()

    # Convert date objects to timezone-aware timestamps (UTC)
    start_ts = pd.Timestamp(start_date, tz='UTC')
    end_ts = pd.Timestamp(end_date, tz='UTC') + timedelta(hours=23, minutes=59, seconds=59)

    df_filtered = df_full[(df_full['DateTime'] >= start_ts) & (df_full['DateTime'] <= end_ts)].copy()
    
    if df_filtered.empty:
        return pd.DataFrame(), pd.DataFrame(), pd.DataFrame()
    
    df_filtered = df_filtered.sort_values(by=['Website Name', 'DateTime'])
    
    downtime_summary = []
    
    for name, group in df_filtered.groupby('Website Name'):
        
        uptime_pct, downtime_td = calculate_sla(group, window_days=(end_date - start_date).days)
        
        total_checks = len(group)
        failure_checks = group['status_norm'].str.startswith("down", na=False).sum()


        downtime_summary.append({
            'Website Name': name,
            'Uptime Percentage': uptime_pct,
            'Total Checks': total_checks,
            'Failure Checks': failure_checks,
            'Downtime Duration': downtime_td,
            'Downtime String': format_timedelta(downtime_td)
        })
    
    df_downtime_summary = pd.DataFrame(downtime_summary).sort_values('Downtime Duration', ascending=False).reset_index(drop=True)
    
    # --- 2. Timeline Preparation (Simplified Status Tracking for ECharts) ---
    df_timeline = df_filtered.copy()
    
    def classify_status(status_norm):
        if status_norm == 'up':
            return 'Up (Fast)'
        elif status_norm == 'up_slow':
            return 'Up (Slow)'
        elif status_norm.startswith('down') or status_norm == 'unknown':
            return 'Down/Error'
        else:
            return 'Other'

    df_timeline['Classified Status'] = df_timeline['status_norm'].apply(classify_status)
    
    # Count status per site per check interval (for simplicity in bar chart timeline)
    # Using 'H' (Hourly) frequency for the timeline visualization
    df_timeline_counts = df_timeline.groupby([
        pd.Grouper(key='DateTime', freq='h'), 
        'Website Name', 
        'Classified Status'
    ]).size().reset_index(name='Count')
    
    return df_downtime_summary, df_timeline_counts, df_filtered # Return the filtered log for detailed timeline

# --- Hourly Status Report Generator (Kept the same) ---
def create_hourly_status_report(df_filtered_log, start_date, end_date):
    """
    Creates a pivot table showing the site status for the last check of every hour 
    within the given date range.
    """
    if df_filtered_log.empty:
        return pd.DataFrame()
        
    df_hourly = df_filtered_log.set_index('DateTime').copy()
    
    def get_last_status(group):
        result_series = group.resample('h')['Status'].last().fillna('N/A')
        return result_series.reset_index(name='Status')

    df_resampled = df_hourly.groupby('Website Name', group_keys=False).apply(get_last_status).reset_index(drop=True)

    df_pivot = df_resampled.pivot(index='DateTime', columns='Website Name', values='Status').fillna('No Check')
    
    start_ts = pd.Timestamp(start_date, tz=IST_TZ).tz_convert('UTC').floor('h')
    end_ts = pd.Timestamp(end_date, tz=IST_TZ).tz_convert('UTC').ceil('h') - timedelta(hours=1)
    
    df_pivot = df_pivot.loc[start_ts:end_ts]
    
    df_pivot.index = df_pivot.index.tz_convert(IST_TZ).strftime('%Y-%m-%d %H:%M') + ' ' + IST_LABEL
    df_pivot.index.name = "Hour of Check (IST)"
    
    return df_pivot


# --- Chatbot Logic Core (Updated to use status_norm and new fields) ---
def analyze_downtime(site_name, df_latest, threshold_ms, alert_days):
    """Analyzes a specific site's status and generates a robot response."""
    if site_name not in df_latest['Website Name'].values:
        return f"Namaste Sir! Data for **{site_name}** not found in the latest snapshot."
    
    site_data = df_latest[df_latest['Website Name'] == site_name].iloc[0]
    
    status = site_data.get('Status', 'Unknown').strip()
    status_norm = site_data.get('status_norm', 'unknown').strip() # NEW
    alert_reason = site_data.get('alert_reason', 'N/A').strip() # NEW
    
    ttfb = safe_float_or_none(site_data.get('HTTP TTFB (ms)'))
    connection_time = safe_float_or_none(site_data.get('Connection Time (ms)')) 
    dns = safe_float_or_none(site_data.get('DNS Time (ms)'))
    tcp = safe_float_or_none(site_data.get('TCP Connect (ms)'))
    tls = safe_float_or_none(site_data.get('TLS Handshake (ms)'))
    ssl_days = safe_float_or_none(site_data.get('SSL Days Left'))
    notes = site_data.get('Notes')
    keyword_status = site_data.get('Keyword Check', 'N/A')
    http_status_code = site_data.get('http_status_code') # NEW
    
    response = [f"Namaste Sir! Analyzing **{site_name}**..."]

    if status_norm == "up":
        response.append(f"STATUS: **UP (FAST)** 🟢 (TTFB: {ttfb:.2f} ms)")
        response.append(f"DIAGNOSIS: **Nominal Performance.** No issues detected in the last check.")
        
    elif status_norm == "up_slow":
        response.append(f"STATUS: **UP (SLOW)** 🟡 ({status})")
        response.append(f"DIAGNOSIS: TTFB ({ttfb:.2f} ms) is above the critical threshold of {threshold_ms} ms. This means the **server is generating the page slowly**. ACTION: Check database queries and caching layers!")
        
    elif status_norm.startswith("down"):
        response.append(f"STATUS: **DOWN** 🔴 ({status})")
        response.append(f"CANONICAL REASON: **{alert_reason.upper()}**")
        
        if alert_reason.startswith('http_'):
            response.append(f"DIAGNOSIS: Server returned HTTP Status **{http_status_code}**. This is an application-level error. ACTION: Check server application logs for **{http_status_code}** related issues.")
        elif alert_reason == 'dns_timeout':
            response.append("DIAGNOSIS: **DNS Resolution Failed.** The site address is unreachable. ACTION: Check DNS configuration or the DNS server used.")
        elif alert_reason == 'content_keyword_missing':
            response.append("DIAGNOSIS: **Critical Keyword Missing.** The page loaded successfully (HTTP OK) but the core content is missing. ACTION: Investigate the page generation pipeline or database connection.")
        elif '403' in status:
            response.append("DIAGNOSIS: **Forbidden Access**. The server is blocking the monitor's request. ACTION: Check the **GeoServer's IP whitelist or authentication rules**.")
        else:
            response.append("DIAGNOSIS: General network error or timeout. ACTION: Investigate **network path failure** or check if the **web server application is frozen**.")

    else:
        response.append(f"STATUS: **{status}**")
        response.append("DIAGNOSIS: Status is ambiguous. Investigate immediately. Namaste!")

    response.append("---")
    
    # Connection Time analysis (Now focusing on DNS/TCP/TLS if Conn. is slow)
    total_network_setup = (connection_time if connection_time is not None else 0) + (tls if tls is not None else 0)

    if total_network_setup > 500: 
        cause = []
        if dns is not None and dns > 100: 
            cause.append(f"DNS ({dns:.2f} ms)")
        if tcp is not None and tcp > 200: 
            cause.append(f"TCP ({tcp:.2f} ms)")
        if tls is not None and tls > 300: 
            cause.append(f"TLS Handshake ({tls:.2f} ms)")
        
        if cause:
            cause_str = ", ".join(cause)
            response.append(f"**NETWORK WARNING:** Total Network Setup is **{total_network_setup:.2f} ms**. Slowdown due to: **{cause_str}**. **ACTION:** Investigate **network path latency and server TLS configuration**.")
        elif total_network_setup > 500:
            response.append(f"**NETWORK WARNING:** Total Network Setup is **{total_network_setup:.2f} ms**. This is slow, suggesting general network latency.")

    
    # Keyword Check added back as informational
    if keyword_status != 'N/A' and keyword_status != 'Skipped':
        if keyword_status == 'Fail' and status_norm != 'down_keyword':
            response.append("❗ **CONTENT FAILURE WARNING (PASSIVE):** The expected keyword was **NOT found**. Content may be broken despite the HTTP OK status.")
        else:
            response.append(f"CONTENT CHECK: Keyword check returned **{keyword_status}**.")
    
    # Detailed performance check (TTFB is server processing time)
    if ttfb is not None and ttfb > 1000:
        response.append(f"**PERFORMANCE NOTE:** TTFB is over 1 second ({ttfb:.2f} ms). Optimization should target **server-side caching and database efficiency**.")

    # SSL check
    if ssl_days is not None and ssl_days < alert_days:
        response.append(f"**⚠️ URGENT SSL ALERT:** Certificate expires in just **{int(ssl_days)} days**! Renew immediately.")
    
    if notes:
        response.append(f"**NOTES:** {notes}")
    
    return "\n\n".join(response)

# --- Chart Utility Function (Updated with probe info) ---
def create_line_chart_options(metric_name, data_points, color, site_names, y_name="Time (ms)", threshold=None):
    """Generates stable ECharts options for a single metric line graph with high contrast styling."""
    formatter = "{{b}} <br/> {}: {{c}} {}".format(metric_name, y_name.split(' ')[0])
    
    data_text_color = st.session_state.get("data_text_color_css", "#222222") 

    markline_data = []
    if threshold is not None:
        markline_data.append({"yAxis": threshold, "name": "Alert Threshold"})

    return {
        "tooltip": {
            "trigger": "axis", 
            "formatter": formatter,
            "backgroundColor": "#000000", 
            "borderColor": color,
            "borderWidth": 1,
            "textStyle": {"color": "#FFFFFF"}
        },
        "title": {
            "text": f"Probe: {PROBE_NODE} ({PROBE_REGION})", 
            "subtext": "Latest Snapshot",
            "left": "center",
            "textStyle": {"color": data_text_color, "fontSize": 12},
            "subtextStyle": {"color": data_text_color, "fontSize": 10}
        },
        "xAxis": {"type": "category", "data": site_names, "axisLabel": {"rotate": 35, "interval": 0, "margin": 10, "color": data_text_color, "fontSize": 10}}, 
        "yAxis": {"type": "value", "name": y_name, "nameTextStyle": {"color": data_text_color}, "axisLabel": {"color": data_text_color}}, 
        "series": [ {
            "name": metric_name, 
            "type": "line", 
            "data": data_points, 
            "smooth": True,
            "lineStyle": {"color": color, "width": 3},
            "symbol": "circle",
            "symbolSize": 8,
            "showSymbol": True,
            "areaStyle": {"opacity": 0.1, "color": color}, 
            "markLine": {
                "silent": True,
                "lineStyle": {"type": "dashed", "color": "#FF8C42"},
                "data": markline_data
            }
        } ],
        "grid": {"bottom": "30%", "top": "20%", "containLabel": True, "left": "5%", "right": "5%"}, 
        "dataZoom": [{"type": 'slider', "xAxisIndex": 0, "filterMode": 'none', "backgroundColor": "#222222", "dataBackground": {"areaStyle": {"color": "#AAA"}}, "fillerColor": "rgba(0, 123, 255, 0.4)"}],
        "backgroundColor": "transparent"
    }

# --- Historical Uptime Bar Chart Options (Kept the same for utility functions) ---
def create_uptime_bar_options(df_uptime):
    """Generates ECharts options for the historical Uptime Bar Chart."""
    data_text_color = st.session_state.get("data_text_color_css", "#222222")
    
    df_uptime = df_uptime.sort_values('Uptime Percentage', ascending=True)
    site_names = df_uptime['Website Name'].tolist()
    uptime_data = df_uptime['Uptime Percentage'].apply(lambda x: round(x, 2)).tolist()
    
    colors = []
    for val in uptime_data:
        if val >= 99.0:
            colors.append('#198754') # Green
        elif val >= 95.0:
            colors.append('#ffc107') # Amber
        else:
            colors.append('#dc3545') # Red

    return {
        "tooltip": {"trigger": "axis", "axisPointer": {"type": "shadow"}},
        "grid": {"left": '3%', "right": '4%', "bottom": '3%', "containLabel": True},
        "xAxis": {"type": "value", "min": 0, "max": 100, "name": "Uptime (%)", "nameTextStyle": {"color": data_text_color}, "axisLabel": {"formatter": "{value} %", "color": data_text_color}},
        "yAxis": {"type": "category", "data": site_names, "axisLabel": {"color": data_text_color}},
        "series": [
            {
                "name": "Uptime %",
                "type": "bar",
                "data": [
                    {"value": val, "itemStyle": {"color": color}} 
                    for val, color in zip(uptime_data, colors)
                ],
                "label": {"show": True, "position": "right", "formatter": "{c}%", "color": data_text_color, "fontWeight": "bold"},
            }
        ],
        "backgroundColor": "transparent"
    }

# --- Historical Timeline Chart Options (Kept the same for utility functions) ---
def create_timeline_chart_options(df_timeline_counts, start_date, end_date):
    """Generates ECharts options for the historical Status Timeline."""
    
    data_text_color = st.session_state.get("data_text_color_css", "#222222")

    site_names = df_timeline_counts['Website Name'].unique().tolist()
    
    time_span = (end_date - start_date).days

    if time_span <= 1:
        freq = 'h' 
        date_format = '%H:%M'
    elif time_span <= 31:
        freq = 'D'
        date_format = '%Y-%m-%d'
    else:
        freq = 'M'
        date_format = '%Y-%m'

    timestamps = sorted(df_timeline_counts['DateTime'].dt.strftime(date_format).unique().tolist())
    
    status_map = {
        'Up (Fast)': {'color': '#198754', 'order': 3},
        'Up (Slow)': {'color': '#ffc107', 'order': 2},
        'Down/Error': {'color': '#dc3545', 'order': 1},
        'Other': {'color': '#6c757d', 'order': 0},
    }
    
    series = []
    
    for status_class, settings in sorted(status_map.items(), key=lambda item: item[1]['order'], reverse=True):
        df_pivot = df_timeline_counts[df_timeline_counts['Classified Status'] == status_class].pivot_table(
            index='DateTime', columns='Website Name', values='Count', fill_value=0
        )
        
        df_agg = df_pivot.resample(freq).sum()
        df_agg.index = df_agg.index.strftime(date_format)

        data = []
        for time_str in timestamps:
            for site_idx, site_name in enumerate(site_names):
                count = df_agg.loc[time_str, site_name] if time_str in df_agg.index and site_name in df_agg.columns else 0
                if count > 0:
                    data.append([time_str, site_name, count]) 

        series.append({
            "name": status_class,
            "type": "scatter", 
            "coordinateSystem": "cartesian2d",
            "symbolSize": 10, 
            "itemStyle": {"color": settings['color'], "opacity": 0.8},
            "data": data,
        })
    
    return {
        "tooltip": {
            "formatter": lambda params: f"Site: {params.value[1]}<br/>Time: {params.value[0]}<br/>Checks ({params.seriesName}): {params.value[2]}"
        },
        "legend": {"data": list(status_map.keys()), "textStyle": {"color": data_text_color}},
        "xAxis": {"type": "category", "data": timestamps, "axisLabel": {"color": data_text_color, "rotate": 35}},
        "yAxis": {"type": "category", "data": site_names, "name": "Site Name", "nameTextStyle": {"color": data_text_color}, "axisLabel": {"color": data_text_color}},
        "series": series,
        "backgroundColor": "transparent",
        "grid": {"bottom": "15%", "top": "10%", "containLabel": True}
    }

# --- HTML Table Renderer (MODIFIED - Site Detail button logic fixed) ---
def render_table_with_badges(df_table, title="", scrollable=False, is_hourly_report=False, is_snapshot=False):
    if df_table.empty:
        st.info("No data to show.")
        return

    # Add custom CSS classes (kept the same)
    st.markdown("""
        <style>
        /* --- Detail Button Blinking/3D Effect (New CSS) --- */
        @keyframes pulse-eye {
            0% { box-shadow: 0 0 0 rgba(0, 123, 255, 0.4); transform: scale(1); }
            50% { box-shadow: 0 0 8px var(--accent-muted), 0 0 16px rgba(0, 123, 255, 0.6); transform: scale(1.05); }
            100% { box-shadow: 0 0 0 rgba(0, 123, 255, 0.4); transform: scale(1); }
        }
        
        div.stButton button[kind="primary"] {
            /* Target all primary buttons for a base 3D lift */
            box-shadow: 3px 3px 5px rgba(0, 0, 0, 0.3), inset -2px -2px 5px rgba(255, 255, 255, 0.6);
            transition: all 0.1s;
        }

        /* Specific styles for the detail button: Circular shape, size, color, and blink */
        div.stButton button[key^="details_trigger_"] {
             /* Shape and Size */
             border-radius: 50%; /* Make it circular */
             width: 35px; /* Fixed width */
             height: 35px; /* Fixed height */
             min-height: 35px;
             padding: 0;
             line-height: 0;
             /* Color and Blink */
             background-color: var(--accent) !important; /* Use accent color as background */
             color: #FFFF00 !important; /* Yellow eye emoji */
             font-weight: bold;
             animation: pulse-eye 1.5s infinite; /* Apply the pulsating animation for "blinking" effect */
             box-shadow: 0 4px 6px rgba(0, 0, 0, 0.1); /* Initial 3D lift */
        }
        
        /* Original table/status CSS */
        .status-up-cell { background-color: #198754; color: white; }
        .status-slow-cell { background-color: #ffc107; color: black; }
        .status-down-cell { background-color: #dc3545; color: white; }
        .status-nocheck-cell { background-color: #6c757d; color: white; }
        .hourly-cell { 
            text-align: center !important; 
            padding: 4px 6px !important; 
            font-size: 11px; 
            font-weight: bold;
            min-width: 80px; 
        }
        .site-link { color: var(--accent); cursor: pointer; text-decoration: underline; font-weight: bold; }
        </style>
    """, unsafe_allow_html=True)

    # Function to determine cell style and content for hourly report (kept the same)
    def get_hourly_cell_html(status):
        s = str(status).strip().lower()
        content = ""
        cell_class = "hourly-cell"
        
        if s.startswith("up") and "slow" not in s:
            content = "UP"
            cell_class += " status-up-cell"
        elif "slow" in s:
            content = "SLOW"
            cell_class += " status-slow-cell"
        elif s.startswith("down") or "error" in s or "fail" in s:
            content = "DOWN"
            cell_class += " status-down-cell"
        elif "no check" in s or "n/a" in s:
            content = "N/A"
            cell_class += " status-nocheck-cell"
        else:
            content = "ERR"
            cell_class += " status-nocheck-cell"
            
        return f"<td class='{cell_class}'>{content}</td>"

    # If it's the Hourly Report, we process it differently
    if is_hourly_report:
        header_html = f"<thead><tr><th class='hourly-cell' style='min-width:140px !important;'>{df_table.index.name}</th>"
        for c in df_table.columns:
            header_html += f"<th class='hourly-cell'>{c}</th>"
        header_html += "</tr></thead>"
        
        rows_html = []
        for index, row in df_table.iterrows():
            row_html = f"<tr><td class='table-cell-compact' style='font-weight:bold; min-width:140px !important;'>{index}</td>"
            for status in row:
                row_html += get_hourly_cell_html(status)
            row_html += "</tr>"
            rows_html.append(row_html)

        table_html = f"<table class='stDataFrame'><tbody>{header_html}{''.join(rows_html)}</tbody></table>"
        
    else:
        # Default rendering for snapshot, detailed log, and downtime summary
        
        # Mapping for column display names in tables (for brevity)
        column_display_map = {
            "Site Name": "Site Name", "Status": "Detail Status", "status_norm": "Status", # Display canonical status
            "Sensitive": "Sens.", "Confirmed Down": "Down", "Suspect": "Suspect", 
            "Ping (ms)": "Ping (ms)", "Connection Time (ms)": "Conn. (ms)",
            "DNS Time (ms)": "DNS (ms)", "TCP Connect (ms)": "TCP (ms)", 
            "HTTP TTFB (ms)": "TTFB (ms)", "TLS Handshake (ms)": "TLS (ms)",
            "SSL Days Left": "SSL Days", "SSL Expiry Date": "SSL Expiry", 
            "Keyword Check": "Keyword", "Alert Sent": "Alert", "DateTime": "Time (IST)",
            "Uptime Percentage": "Uptime (%)", "Downtime String": "Downtime Duration",
            "Total Checks": "Total Checks", "Failure Checks": "Failed Checks",
            "probe_node": "Probe Node" # NEW
        }
        
        header_html = "<thead><tr>"
        # Since we are placing the buttons *below* the table, the 'Details' column is removed from the HTML table
        # to ensure the table spans the full 95% of its container.
             
        for c in df_table.columns:
            display_name = column_display_map.get(c, c) 
            align = "center" if c in ["Sensitive", "Confirmed Down", "Suspect", "status_norm", "SSL Days", "Keyword Check", "Alert Sent", "Uptime Percentage", "Total Checks", "Failure Checks"] else "left"
            header_html += f"<th style='text-align:{align}; padding: 10px 12px;'>{display_name}</th>"
        header_html += "</tr></thead>"

        rows_html = []
        for index, r in df_table.iterrows():
            row_html = "<tr>"
            
            # NO button placeholder column added here.
            
            for c in df_table.columns:
                val = r[c]
                cell_content = ""
                cell_style_class = ""
                align = "left" 
                
                if c == "Site Name":
                    align = "left"
                    cell_content = str(val) 
                        
                elif c == "Sensitive":
                    cell_content = "<span class='badge badge-sens'>SENSITIVE</span>" if bool(val) else ""
                    align = "center"
                elif c == "Confirmed Down":
                    cell_content = "<span class='badge badge-confirm'>DOWN</span>" if bool(val) else ""
                    align = "center"
                elif c == "Suspect":
                    cell_content = "<span class='badge badge-suspect'>SUSPECT</span>" if bool(val) else ""
                    align = "center"
                elif c == "Alert Sent":
                    cell_content = "<span class='badge badge-alert'>ALERTED</span>" if bool(val) else ""
                    align = "center"
                elif c == "status_norm": # Canonical status column
                    s = str(val).strip()
                    color_hex = status_color(s)
                    arrow = f" <span style='color: {color_hex};'>●</span>"
                    status_tip = f"Canonical Status: {s.upper()}"
                        
                    cell_content = f"<b title='{status_tip}'>{s.upper()}</b>{arrow}"
                    align = "center"
                elif c == "Keyword Check":
                    s = str(val).strip().lower()
                    if s == 'pass':
                        cell_content = "✅ Pass"
                    elif s == 'fail':
                        cell_content = "❌ Fail"
                    elif s == 'error':
                        cell_content = "⚠️ Error"
                    else:
                        cell_content = s
                    align = "center"
                    
                elif c == "Uptime Percentage":
                    align = "center"
                    val_float = safe_float_or_none(val)
                    if val_float is None or pd.isna(val_float):
                        cell_content = "N/A"
                    elif val_float >= 99.0:
                        cell_content = f"<span class='ssl-ok'>{val_float:.2f}%</span>"
                    elif val_float >= 95.0:
                        cell_content = f"<span class='ssl-warn'>{val_float:.2f}%</span>"
                    else:
                        cell_content = f"<span class='ssl-fail'>{val_float:.2f}%</span>"
                        
                elif c == "Downtime String":
                    align = "center"
                    cell_content = str(val)
                
                elif c == "SSL Days Left":
                    align = "center"
                    days_left = safe_float_or_none(r.get("SSL Days Left"))
                    if days_left is None or pd.isna(days_left):
                        cell_content = "N/A"
                    elif days_left <= 1:
                        cell_style_class = "blinking-cell"
                        cell_content = f"🔴 {int(days_left)} DAY LEFT"
                    elif days_left <= st.session_state.get("SSL_ALERT_DAYS", 30):
                        cell_content = f"<span class='ssl-warn'>⚠️ {int(days_left)} DAYS</span>"
                    else:
                        cell_content = f"<span class='ssl-ok'>✅ {int(days_left)} DAYS</span>"
                    cell_content = cell_content 

                elif c == "SSL Expiry Date":
                    try:
                        dt = parse_dt_flexible_scalar(val)
                        cell_content = dt.strftime("%Y-%m-%d") if pd.notna(dt) else str(val)
                    except Exception:
                        cell_content = str(val)
                    align = "center"
                
                elif c == "DateTime":
                    try:
                        cell_content = to_ist_string(val)
                    except Exception:
                        cell_content = str(val)
                elif c in ["Connection Time (ms)", "TLS Handshake (ms)", "Ping (ms)"]:
                    ms_val = safe_float_or_none(val)
                    cell_content = f"{ms_val:.2f}ms" if ms_val is not None else str(val)
                elif c == "Status": # Detailed status (keep the full string)
                     align = "left"
                     cell_content = str(val)
                else:
                    cell_content = str(val) 
                
                row_html += f"<td style='text-align:{align};' class='table-cell table-cell-compact {cell_style_class}'>{cell_content}</td>"
            row_html += "</tr>"
            rows_html.append(row_html)

        table_html = f"<table class='stDataFrame'><tbody>{header_html}{''.join(rows_html)}</tbody></table>"

    if title:
        st.markdown(f"### {title}")
        
    if scrollable or is_hourly_report:
        st.markdown(f"<div class='scrollable-table-container'>{table_html}</div>", unsafe_allow_html=True)
    else:
        st.markdown(table_html, unsafe_allow_html=True)


# --- NEW: Site Details Modal / Flyout Implementation ---
def render_site_details_modal(site_name, site_config, site_state_data, df_historical, df_latest_row):
    
    st.markdown(f"## {site_name} - Operational Details")
    st.markdown("---")

    # --- 1. Site Metadata and Runbook ---
    meta_col1, meta_col2 = st.columns(2)
    
    # NEW FIELDS FROM YAML
    owner = site_config.get("owner", "N/A")
    contact = site_config.get("owner_contact", "N/A")
    email = site_config.get("owner_email", "N/A")
    runbook_url = site_config.get("runbook_url")
    sla_target = site_config.get("sla_target", DEFAULT_SLA_TARGET)
    sla_window_days = site_config.get("sla_window_days", SLA_WINDOW_DAYS_DEFAULT)
    
    with meta_col1:
        st.subheader("Owner & Runbook")
        st.markdown(f"**Owner:** {owner}")
        st.markdown(f"**Contact:** {contact}")
        st.markdown(f"**Email:** {email}")
        
        if runbook_url:
            st.link_button("View Remediation Runbook 📘", runbook_url, type="primary")
        else:
            st.info("No runbook URL configured for this site.")

    with meta_col2:
        st.subheader("Latest Status & SLA")
        st.markdown(f"**URL:** `{site_config.get('url', 'N/A')}`")
        st.markdown(f"**Latest Status:** **{df_latest_row['status_norm'].iloc[0].upper()}** ({df_latest_row['Status'].iloc[0]})")
        
        # SLA Calculation for the configured window
        df_site_hist = df_historical[df_historical['Website Name'] == site_name].copy()
        
        # Calculate SLA over the configured window (e.g., 90 days)
        window_end = date.today()
        window_start = window_end - timedelta(days=sla_window_days)
        
        df_sla_period = df_site_hist[(df_site_hist['DateTime'] >= pd.Timestamp(window_start, tz='UTC')) & 
                                     (df_site_hist['DateTime'] <= pd.Timestamp(window_end, tz='UTC') + timedelta(hours=23, minutes=59, seconds=59))].copy()
        
        uptime_pct, downtime_td = calculate_sla(df_sla_period, sla_window_days, sla_target)
        
        # Color the SLA badge
        if uptime_pct >= sla_target:
            sla_color = "green"
        elif uptime_pct >= (sla_target - 0.5): # Warning band
            sla_color = "orange"
        else:
            sla_color = "red"
            
        st.markdown(f"**SLA Target ({sla_window_days} Days):** `{sla_target:.2f}%`")
        st.markdown(f"**Current Uptime ({sla_window_days} Days):** <span style='color:{sla_color}; font-weight:bold;'>{uptime_pct:.4f}%</span>", unsafe_allow_html=True)
        st.markdown(f"**Downtime (Total):** `{format_timedelta(downtime_td)}`")
    
    st.markdown("---")

    # --- 2. Maintenance & Action Controls ---
    st.subheader("Maintenance & Alert Controls")
    
    mute_col, check_col, escalate_col = st.columns(3)
    
    # Mute/Maintenance Toggle
    is_muted = bool(site_state_data.get("muted_until"))
    muted_until = site_state_data.get("muted_until")
    
    with mute_col:
        st.markdown("#### Alert Mute")
        if is_muted:
            st.warning(f"🚨 Muted until: {to_ist_string(muted_until)}", icon="🔇")
            if st.button("Un-Mute Alerts Now", key="unmute_alert_btn", type="secondary", use_container_width=True):
                save_maintenance_state(site_name, is_muted=False)
        else:
            st.success("Alerts Active", icon="🔔")
            mute_duration = st.selectbox("Mute Duration", options=["1 Hour", "4 Hours", "8 Hours", "24 Hours"], key=f"mute_select_{site_name}")
            # FIX: Changed type="warning" to type="secondary"
            if st.button("Mute Alerts for Maintenance", key="mute_alert_btn", type="secondary", use_container_width=True):
                duration_map = {"1 Hour": 1, "4 Hours": 4, "8 Hours": 8, "24 Hours": 24}
                dt_now = datetime.now(timezone.utc)
                mute_until_dt = dt_now + timedelta(hours=duration_map.get(mute_duration, 1))
                save_maintenance_state(site_name, is_muted=True, muted_until=mute_until_dt)
                
    # One-click Re-check
    with check_col:
        st.markdown("#### On-Demand Check")
        st.info("Triggers a full check of ALL sites.")
        if st.button("Re-Run Site Check", key="recheck_site_btn", type="primary", use_container_width=True):
            # This simulates a per-site check, but currently runs a full check
            run_monitor_instant_check_site(site_name)
    
    # Escalation (Manual placeholder/display)
    with escalate_col:
        st.markdown("#### Escalation")
        esc_level = site_state_data.get("escalation_level", 0)
        # Note: The policy field in site_config is now a list, but we grab the first level for display simplicity
        policy = site_config.get("escalation_policy", [{"level": 0, "channel": "N/A", "target": "N/A"}])
        policy_display = f"Level {policy[0].get('level')}: {policy[0].get('channel').upper()}" if policy and isinstance(policy, list) and policy[0] else "N/A"
        st.info(f"Current Level: **{esc_level}**")
        st.markdown(f"**Policy:** `{policy_display}`")
        st.button(f"Manually Escalate to Level {esc_level + 1} ⬆️", key="manual_escalate_btn", disabled=(esc_level >= 3), use_container_width=True)


    st.markdown("---")

    # --- 3. History and Alerts ---
    
    hist_col, alert_col = st.columns(2)
    
    with hist_col:
        st.subheader("Recent Status History")
        history = site_state_data.get("history", [])
        if history:
            history_df = pd.DataFrame(history)
            history_df['time'] = history_df['time'].apply(to_ist_string)
            history_df = history_df.rename(columns={"time": "Time (IST)", "status": "Status", "reason": "Reason", "log_type": "Event Type"})
            st.dataframe(history_df[['Time (IST)', 'Status', 'Reason', 'Event Type']], height=300, hide_index=True)
        else:
            st.info("No recent history events found.")

    with alert_col:
        st.subheader("Recent Alerts Sent")
        last_alerts = site_state_data.get("last_alerts", [])
        if last_alerts:
            alerts_df = pd.DataFrame(last_alerts)
            alerts_df['time'] = alerts_df['time'].apply(to_ist_string)
            alerts_df = alerts_df.rename(columns={"time": "Time (IST)", "level": "Level", "channel": "Channel", "message": "Message"})
            st.dataframe(alerts_df[['Time (IST)', 'Level', 'Channel', 'Message']], height=300, hide_index=True)
        else:
            st.info("No recent alerts sent.")
            
    # NEW: Incident Download placeholder (B. Incident download)
    st.markdown("---")
    st.subheader("Incident Reporting")
    st.download_button(
        label=f"⬇️ Generate Incident Report (PDF/HTML)",
        data="Placeholder Incident Report Content",
        file_name=f'{site_name}_incident_report_{datetime.now().strftime("%Y%m%d")}.html',
        mime='text/html',
        key='download_incident_report_button'
    )
    st.caption("This button is a placeholder for generating a comprehensive PDF/HTML report for the site's recent downtime.")


# ==========================================================
# UI: LAYOUT AND RENDERING
# ==========================================================
st.set_page_config(page_title="ORSAC Monitor", layout="wide", initial_sidebar_state="auto")

# --- Session State Initialization ---
if 'event_log_page' not in st.session_state:
    st.session_state.event_log_page = 0
if 'data_text_color_css' not in st.session_state:
    st.session_state.data_text_color_css = "#222222" 
if 'chat_history' not in st.session_state:
    st.session_state.chat_history = [] 
if 'hist_start_date' not in st.session_state:
    st.session_state.hist_start_date = date.today() - timedelta(days=7)
if 'hist_end_date' not in st.session_state:
    st.session_state.hist_end_date = date.today()
if 'show_site_details_modal' not in st.session_state: # NEW MODAL STATE
    st.session_state.show_site_details_modal = False
if 'selected_site_name' not in st.session_state:
    st.session_state.selected_site_name = None

st.session_state.SSL_ALERT_DAYS = SSL_ALERT_DAYS

# Initializing default keys for sidebar controls 
if 's_accent' not in st.session_state: st.session_state.s_accent = "Blue" 
if 's_data_color' not in st.session_state: st.session_state.s_data_color = "Black"
if 's_compact' not in st.session_state: st.session_state.s_compact = False
if 's_watch' not in st.session_state: st.session_state.s_watch = False
if 's_watch_interval' not in st.session_state: st.session_state.s_watch_interval = "10 seconds"
if 's_headline_color' not in st.session_state: st.session_state.s_headline_color = "Black"
if 's_headline_bg' not in st.session_state: st.session_state.s_headline_bg = "None"


# Sidebar controls
with st.sidebar:
    st.image("logo.png", width='stretch')
    
    st.markdown(
        """
        <style>
        /* Target logo container and force light background */
        section[data-testid="stSidebar"] img {
            background-color: #F7F8FA !important;
            border-radius: 4px;
        }
        </style>
        """,
        unsafe_allow_html=True
    )
    
    st.markdown("---")
    
    # === DEVELOPER SIGNATURE (Styled with 3D effect) ===
    st.markdown(
        """
        <div style="text-align: center; font-size: 14px; color: var(--text-primary); padding: 10px 0; 
                     border-radius: 8px;">
            <strong style="color: #444;">Developed by:</strong><br>
            <span class="dev-signature" style="font-family: monospace; font-size: 16px; font-weight: 800;">
                ChinmayachittaranjanBrik
            </span><br>
            <em style="color: #666; font-size: 12px;">(Jr. Cloud Architect)</em>
        </div>
        """,
        unsafe_allow_html=True
    )

    st.markdown("---")
    st.markdown("## Appearance")
    
    accent = st.selectbox("Accent Color", options=["Blue", "Cyan", "Magenta", "Lime", "Yellow"], index=0, key='s_accent')
    
    DATA_COLOR_MAP = {
        "Black": "#222222", "Gray": "#444444", "Blue": "#007BFF"
    }
    
    data_color_choice = st.selectbox("Data Text Color", options=list(DATA_COLOR_MAP.keys()), index=0, key='s_data_color')
    data_text_color = DATA_COLOR_MAP.get(data_color_choice, "#222222")
    st.session_state.data_text_color_css = data_text_color
    
    compact = st.checkbox("Compact mode (denser layout)", value=False, key='s_compact')
    
    st.markdown("---")
    st.markdown("### Headline styling")
    headline_color_choice = st.selectbox("Headline color", options=["Black", "Blue", "Gray"], index=0, key='s_headline_color')
    headline_bg_choice = st.selectbox("Headline background (pill)", options=["None", "Subtle White", "Subtle Blue"], index=0, key='s_headline_bg')
    st.caption("Headlines will be bold and solid color. Background pill helps them stand out.")
    st.markdown("---")


# Accent map / headline styling (Read from session state)
ACENT_MAP = {
    "Blue": {"neon": "#007BFF", "muted": "#0056b3"},
    "Cyan": {"neon": "#17A2B8", "muted": "#008899"},
    "Magenta": {"neon": "#DC3545", "muted": "#BB2C37"},
    "Lime": {"neon": "#28A745", "muted": "#198754"},
    "Yellow": {"neon": "#FFC107", "muted": "#D39E00"}
}
accent_neon = ACENT_MAP.get(st.session_state.s_accent, ACENT_MAP["Blue"])["neon"]
accent_muted = ACENT_MAP.get(st.session_state.s_accent, ACENT_MAP["Blue"])["muted"]

HEADLINE_COLOR_MAP = {
    "Black": "#222222", "Blue": "#007BFF", "Gray": "#444444"
}
headline_color = HEADLINE_COLOR_MAP.get(st.session_state.s_headline_color, "#222222")

headline_bg_choice = st.session_state.s_headline_bg
if headline_bg_choice == "None":
    headline_bg = "transparent"
    headline_bg_padding = "0"
    headline_bg_radius = "0"
elif headline_bg_choice == "Subtle White":
    headline_bg = "rgba(255,255,255,0.8)"
    headline_bg_padding = "6px 10px"
    headline_bg_radius = "6px"
else:  # Subtle Blue
    headline_bg = "rgba(0, 123, 255, 0.1)"
    headline_bg_padding = "6px 10px"
    headline_bg_radius = "6px"

# ------------------------------
# 0. CUSTOM CSS (VISUAL SHELL) - FINAL 3D/DYNAMIC VERSION (KPI sizing and table scroll fix)
# ------------------------------
# FIX: Left-aligning the f-string content to avoid SyntaxError due to indentation
css = f"""
<style>
@import url('https://fonts.googleapis.com/css2?family=Inter:wght@300;400;600;800&display=swap');

:root {{
    /* Professional White Theme Colors */
    --bg: #F0F2F6; /* Light gray background for contrast */
    --panel: #F7F8FA; /* Card/Content background, slightly lighter */
    --text-primary: #222222;
    --text-secondary: #6c757d;
    
    /* Status Colors (Bootstrap style) */
    --status-up: #198754; 
    --status-warn: #ffc107; 
    --status-down: #dc3545; 
    --sidebar-bg: #E9ECEF; 

    /* Accent Colors */
    --accent: {accent_neon};
    --accent-muted: {accent_muted};
    --headline-color: {headline_color};
    --headline-bg: {headline_bg};
    --headline-bg-padding: {headline_bg_padding};
    --headline-bg-radius: {headline_bg_radius};
    --data-text-color: {data_text_color}; /* Controlled by user select */
    --signature-color: #222222; 
}}

body {{
    background: var(--bg); 
    color: var(--text-primary) !important; 
    font-family: 'Inter', system-ui, -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial;
}}

/* === MAIN BLOCK CONTAINER: Deeply Raised Effect === */
.stApp .block-container {{
    background: var(--bg); 
    border-radius: 18px;
    padding: 30px;
    border: 2px solid var(--accent-muted); /* CRITICAL: Stronger boundary */
    /* Layered Neumorphic-style Shadow for 3D depth */
    box-shadow: 
        0 10px 30px rgba(0, 0, 0, 0.25), 
        -5px -5px 15px rgba(255, 255, 255, 0.9), 
        inset 1px 1px 3px rgba(0, 0, 0, 0.05);
}}

/* Sidebar Styling Overrides */
section[data-testid="stSidebar"] {{
    background-color: var(--sidebar-bg) !important;
    color: var(--text-primary) !important; 
}}
section[data-testid="stSidebar"] .stMarkdown h3,
section[data-testid="stSidebar"] .stMarkdown h2,
section[data-testid="stSidebar"] label,
section[data-testid="stSidebar"] p {{
    color: var(--text-primary) !important;
}}

/* Header Background (Main Window Toolbar) */
.st-emotion-cache-1r6j0o9 {{ 
    background-color: var(--bg); 
}}

/* Signature 3D Text Shadow */
.dev-signature span {{
    color: var(--signature-color) !important;
    text-shadow: 
        2px 2px 0px rgba(0,0,0,0.2), 
        -1px -1px 0px rgba(255,255,255,0.8); 
}}


/* Main title and subheaders - Embossed Look */
.futuristic-title {{
    font-size: 32px; 
    font-weight: 800;
    text-shadow: 1px 1px 1px rgba(255,255,255,0.9), -1px -1px 1px rgba(0,0,0,0.3); 
    color: var(--headline-color);
    display:inline-block;
    padding: var(--headline-bg-padding);
    border-radius: var(--headline-bg-radius);
    background: var(--headline-bg);
}}
.futuristic-sub, h2, h3, h4, .stMarkdown h2, .stMarkdown h3 {{
    color: var(--headline-color) !important;
    font-weight: 700;
    padding: var(--headline-bg-padding);
    border-radius: var(--headline-bg-radius);
    background: var(--headline-bg);
}}

/* === KPI Card Styling - Pronounced 3D Lift and DYNAMIC HOVER === */
.kpi-card {{
    background: var(--panel); 
    padding: 15px;
    border-radius: 10px;
    text-align: center;
    border: 1px solid #c9c9c9;
    /* ADDED: Fixed height to prevent collapse due to varying content, ensuring even size */
    height: 100px; 
    display: flex; /* Enable flexbox for better vertical alignment */
    flex-direction: column;
    justify-content: center;
    /* Strong Neumorphic Lift */
    box-shadow: 
        4px 4px 10px rgba(0, 0, 0, 0.15), 
        -4px -4px 10px rgba(255, 255, 255, 0.8),
        inset 0 0 0 rgba(0,0,0,0); 
    transition: all 0.2s ease-in-out;
}}

.kpi-card:hover {{
    transform: translateY(-5px); /* Aggressive lift */
    border: 1px solid var(--accent); /* Boundary glow */
    box-shadow: 
        8px 8px 15px rgba(0, 0, 0, 0.3), /* Deeper hover shadow */
        -8px -8px 15px rgba(255, 255, 255, 0.9);
}}

.kpi-card-up {{ border-left: 5px solid var(--status-up); }}
.kpi-card-slow {{ border-left: 5px solid var(--status-warn); }}
.kpi-card-down {{ border-left: 5px solid var(--status-down); }}
.kpi-card-total {{ border-left: 5px solid var(--accent); }}

.kpi-value {{
    font-size: 30px; 
    font-weight: 800;
    color: var(--text-primary) !important;
    line-height: 1.1; /* Tighter line spacing for numbers */
}}
.kpi-label {{
    font-size: 14px;
    font-weight: 600;
}}


/* === DYNAMIC DATA CONTAINER STYLING (Tables, Charts, Chat) === */
.stDataFrame, .chart-container,
div[data-testid="stVerticalBlock"] > div[data-testid="stHorizontalBlock"] > div[data-testid="stVerticalBlock"] > div[data-testid="stVerticalBlock"],
/* Target the div that wraps the stDataFrame for non-scrollable tables */
div[data-testid="stHorizontalBlock"] > div[data-testid="stVerticalBlock"] > div[data-testid="stVerticalBlock"]:first-child:not(.scrollable-table-container)
{{
    border-radius: 10px;
    background: var(--panel); 
    border: 2px solid var(--accent-muted); /* CRITICAL: Strong boundary */
    box-shadow: 0 4px 12px rgba(0, 0, 0, 0.15); /* Lifted appearance */
    transition: all 0.2s ease-in-out;
}}

/* Dynamic Hover for Data Containers */
.stDataFrame:hover, .chart-container:hover,
div[data-testid="stVerticalBlock"] > div[data-testid="stHorizontalBlock"] > div[data-testid="stVerticalBlock"] > div[data-testid="stVerticalBlock"]:hover {{
    transform: translateY(-3px); /* Pronounced lift */
    border: 2px solid var(--accent); /* Boundary glow */
    box-shadow: 0 10px 20px rgba(0, 0, 0, 0.3); /* Stronger hover shadow */
}}


/* === BUTTON ACTIVE STATE (PUSHING THE BOUNDARIES) === */
div.stButton > button {{
    transition: all 0.1s ease-out; /* Smooth transition for press */
}}

div.stButton > button:active {{
    /* Aggressive Inset Shadow when button is pressed - Looks like a physical press */
    box-shadow: inset 4px 4px 10px rgba(0, 0, 0, 0.5), 
                inset -4px -4px 10px rgba(255, 255, 255, 0.5) !important;
    transform: translateY(3px); /* Simulate a deep physical press */
}}

/* === ORSA-AI SPECIFIC STYLING === */
.ai-bot-visual {{
    font-size: 60px;
    font-weight: 800;
    line-height: 1;
    text-align: center;
    /* Neon Glow Effect */
    text-shadow: 
        0 0 10px var(--accent), 
        0 0 20px var(--accent-muted), 
        0 0 30px var(--accent);
    color: var(--accent);
}}
.ai-status-text {{
    font-size: 11px; 
    color: var(--status-up); 
    text-align: center;
    font-weight: bold;
    letter-spacing: 1px;
}}

/* === Scrollable Table Container (For Detailed Log & Hourly Report) === */
.scrollable-table-container {{
    overflow-x: auto; /* Enable horizontal scrolling */
    border-radius: 10px;
    background: var(--panel); 
    border: 2px solid var(--accent-muted); 
    box-shadow: 0 4px 12px rgba(0, 0, 0, 0.15); 
    transition: all 0.2s ease-in-out;
}}
.scrollable-table-container:hover {{
    transform: translateY(-3px); 
    border: 2px solid var(--accent); 
    box-shadow: 0 10px 20px rgba(0, 0, 0, 0.3); 
}}
.scrollable-table-container table {{
    width: fit-content; 
    min-width: 100%; 
}}

/* --- Detail Button Blinking/3D Effect (New CSS) --- */
@keyframes pulse-eye {{
    0% {{ box-shadow: 0 0 0 rgba(0, 123, 255, 0.4); transform: scale(1); }}
    50% {{ box-shadow: 0 0 8px var(--accent-muted), 0 0 16px rgba(0, 123, 255, 0.6); transform: scale(1.05); }}
    100% {{ box-shadow: 0 0 0 rgba(0, 123, 255, 0.4); transform: scale(1); }}
}}

/* Target the Streamlit primary buttons that act as the detail trigger */
div.stButton button[key^="details_trigger_"] {{
     /* Shape and Size */
     border-radius: 50%; /* Make it circular */
     width: 35px; /* Fixed width */
     height: 35px; /* Fixed height */
     min-height: 35px;
     padding: 0;
     line-height: 0;
     /* Color and Blink */
     background-color: var(--accent) !important; /* Use accent color as background */
     color: #FFFF00 !important; /* Yellow eye emoji */
     font-weight: bold;
     animation: pulse-eye 1.5s infinite; /* Apply the pulsating animation for "blinking" effect */
     box-shadow: 0 4px 6px rgba(0, 0, 0, 0.1); /* Initial 3D lift */
}}

/* NEW: Style for the link in the table to open modal */
.site-link {{ color: var(--accent); cursor: pointer; text-decoration: underline; font-weight: bold; }}

</style>
"""

st.markdown(css, unsafe_allow_html=True)

# Autorefresh: low-pressure UI refresh (60s) and optional watch refresh
st_autorefresh(interval=60 * 1000, key="refresh_ui_hidden")

# --- Load Data (Needs to be here for sidebar bot and main content) ---
df = load_data()
sites_yaml = load_sites_yaml()
sites_map = {s.get("name"): s for s in sites_yaml if isinstance(s, dict) and s.get("name")}
site_state = load_site_state()

# CRITICAL CHECK for missing CSV file
if df.empty:
    st.error("❌ **MONITOR OFFLINE / LOG FILE MISSING** ❌")
    st.markdown("""
        <p>The <code>website_monitor_log.csv</code> file could not be read or is empty.</p>
        <p><strong>This means the monitor process is NOT running correctly.</strong></p>
        <p><strong>FINAL STEP ACTION:</strong> You must launch the monitor backend manually.</p>
        
        <ol>
            <li>Close this Streamlit window.</li>
            <li>Open a new PowerShell/Command Prompt window.</li>
            <li>Navigate to your script folder.</li>
            <li>Run the monitor script in its continuous loop:</li>
        </ol>
        <div style="background-color: #222; color: #FFF; padding: 10px; border-radius: 5px; font-family: monospace;">
            python monitor_backend.py
        </div>
        <p>Once you see the log output <strong>'Entering interval monitor loop'</strong>, the monitor is running stably. Then, restart this Streamlit UI.</p>
    """, unsafe_allow_html=True)
    st.stop()


# Prepare latest data snapshot (used by KPIs and Chatbot)
if "DateTime" in df.columns and df["DateTime"].notna().any():
    # Use status_norm for filtering unique rows if available, fallback to Status
    df_latest = df.sort_values("DateTime", ascending=False).drop_duplicates(subset=["Website Name"], keep="first").reset_index(drop=True)
else:
    df_latest = df.drop_duplicates(subset=["Website Name"], keep="last").reset_index(drop=True)

now_utc = pd.Timestamp.now(tz="UTC")
df_latest["status_norm"] = df_latest["status_norm"].astype(str).str.strip().str.lower()

# Calculate dynamic metrics
total_sites = len(df_latest)
up_count = int(df_latest["status_norm"].str.contains("^up$", na=False).sum()) 
slow_count = int(df_latest["status_norm"].str.contains("up_slow", na=False).sum())
down_count = int(df_latest["status_norm"].str.contains("down_", na=False).sum()) + int(df_latest["status_norm"].str.contains("down$", na=False).sum())

monitor_interval_str = f"{MONITOR_INTERVAL//60} min"

# Calculate display time
if "DateTime" in df.columns and df["DateTime"].notna().any():
    last_monitored = df["DateTime"].max()
    last_monitored_str = to_ist_string(last_monitored)
else:
    last_monitored_str = "N/A"

# Compute Expiry Days (Ensure calculations are done on the numeric version of the data)
if "SSL Expiry Date Parsed" in df_latest.columns:
    mask_ssl = df_latest["SSL Expiry Date Parsed"].notna()
    if mask_ssl.any():
        ssl_dates_series = df_latest.loc[mask_ssl, "SSL Expiry Date Parsed"].copy().astype('datetime64[ns, UTC]')
        time_left = ssl_dates_series.sub(now_utc)
        df_latest.loc[mask_ssl, "SSL Days Left"] = time_left.dt.days


# Enrich latest snapshot with sensitive/site_state flags
def _get_state(name, key, default=None):
    try:
        return site_state.get(name, {}).get(key, default)
    except Exception:
        return default

df_latest["Sensitive"] = df_latest["Website Name"].apply(lambda n: bool((sites_map.get(n) or {}).get("sensitive", False)))
df_latest["Alert Sent"] = df_latest["Website Name"].apply(lambda n: bool(_get_state(n, "alert_sent", False)))
df_latest["Consecutive Failures"] = df_latest["Website Name"].apply(lambda n: int(_get_state(n, "consecutive_failures", 0) or 0))
df_latest["Down Since"] = df_latest["Website Name"].apply(lambda n: _get_state(n, "down_since", None))
df_latest["Confirmed Down"] = df_latest["Alert Sent"]
df_latest["Suspect"] = df_latest["Consecutive Failures"].apply(lambda x: x > 0 and x < 3)

# Get site names for chart x-axis
site_names = df_latest["Website Name"].astype(str).tolist()

# --- SLA KPI Calculation (90 Day Window) ---
sla_window_days = 90
sla_target = DEFAULT_SLA_TARGET
df_90_day = df[(df['DateTime'] >= now_utc - timedelta(days=sla_window_days))].copy()

# Calculate the overall uptime for the last 90 days across ALL sites
overall_uptime_pct, _ = calculate_sla(df_90_day, sla_window_days)

if overall_uptime_pct >= sla_target:
    sla_kpi_color = "var(--status-up)"
    sla_kpi_class = "kpi-card-up"
elif overall_uptime_pct >= (sla_target - 0.5):
    sla_kpi_color = "var(--status-warn)"
    sla_kpi_class = "kpi-card-slow"
else:
    sla_kpi_color = "var(--status-down)"
    sla_kpi_class = "kpi-card-down"

# ==================================================================================================
# HEADER ROW & ACTION BAR
# ==================================================================================================
header_col, button_col = st.columns([0.65, 0.35])

with header_col:
    # Title and Subtitle with Custom Styling
    st.markdown(f"<div class='futuristic-title'>ORSAC Website Monitoring Dashboard 🚀</div>", unsafe_allow_html=True)
    st.markdown(f"<div class='futuristic-sub'>Last Check: {last_monitored_str} | Interval: {monitor_interval_str} | Probe: {PROBE_NODE} ({PROBE_REGION})</div>", unsafe_allow_html=True)

with button_col:
    st.markdown("<div style='height:28px;'></div>", unsafe_allow_html=True) 
    if st.button("RUN INSTANT CHECK (ALL)", key="instant_check_button", help="Triggers a one-time monitoring run now.", type="secondary", use_container_width=True):
        st.cache_data.clear()
        run_monitor_instant_check() 

st.markdown("---")

# ==========================================================
# 1. KEY PERFORMANCE INDICATORS (KPI)
# ==========================================================
st.markdown("<h2 class='futuristic-sub'>SYSTEM HEALTH OVERVIEW</h2>", unsafe_allow_html=True)

kpi_cols = st.columns(5) # 4 standard + 1 SLA KPI

# KPI 1: Total Sites
with kpi_cols[0]:
    st.markdown(f"""
        <div class='kpi-card kpi-card-total'>
            <div class='kpi-value'>{total_sites}</div>
            <div class='kpi-label'>Total Sites</div>
        </div>
    """, unsafe_allow_html=True)

# KPI 2: Up Sites (Green)
with kpi_cols[1]:
    st.markdown(f"""
        <div class='kpi-card kpi-card-up'>
            <div class='kpi-value' style='color: var(--status-up) !important;'>{up_count}</div>
            <div class='kpi-label'>UP & Fast</div>
        </div>
    """, unsafe_allow_html=True)

# KPI 3: Slow Sites (Yellow)
with kpi_cols[2]:
    st.markdown(f"""
        <div class='kpi-card kpi-card-slow'>
            <div class='kpi-value' style='color: var(--status-warn) !important;'>{slow_count}</div>
            <div class='kpi-label'>UP (Slow)</div>
        </div>
    """, unsafe_allow_html=True)

# KPI 4: Down Sites (Red)
with kpi_cols[3]:
    st.markdown(f"""
        <div class='kpi-card kpi-card-down'>
            <div class='kpi-value' style='color: var(--status-down) !important;'>{down_count}</div>
            <div class='kpi-label'>DOWN / Error</div>
        </div>
    """, unsafe_allow_html=True)

# KPI 5: SLA KPI (NEW)
with kpi_cols[4]:
    st.markdown(f"""
        <div class='kpi-card {sla_kpi_class}'>
            <div class='kpi-value' style='color: {sla_kpi_color} !important;'>{overall_uptime_pct:.2f}%</div>
            <div class='kpi-label'>Overall 90-Day SLA</div>
        </div>
    """, unsafe_allow_html=True)


st.markdown("<div style='height:20px;'></div>", unsafe_allow_html=True)

# ==========================================================
# 1.5 CHATBOT WINDOW 
# ==========================================================
st.markdown("<h2 class='futuristic-sub'>DIAGNOSTIC AI: ORSA-AI</h2>", unsafe_allow_html=True)

chat_row_container = st.container()

with chat_row_container:
    chat_visual_col, chat_history_col = st.columns([1, 5]) 

    with chat_visual_col:
        st.markdown(f"""
            <div style='text-align: center; padding: 15px 0;'>
                <div class='ai-bot-visual'>🧠</div> 
                <h3 style='text-align: center; margin-top:-10px; margin-bottom: 5px; font-weight: bold;'>ORSA-AI</h3>
                <p class='ai-status-text'>STATUS: ONLINE</p>
            </div>
        """, unsafe_allow_html=True)

    with chat_history_col:
        with st.container(height=280, border=True):
            if not st.session_state.chat_history:
                st.session_state.chat_history.append({"role": "assistant", "content": "Hello! I am ORSA-AI. I monitor your systems. Ask me about a site, like: **'Why is Odisha Map Server down?'**"})
            
            for message in st.session_state.chat_history:
                with st.chat_message(message["role"]):
                    st.markdown(message["content"])
            
            site_names_list = df['Website Name'].unique().tolist()
            
            prompt = st.chat_input("Ask me about a site...", key="chat_input_main")
            
            if prompt:
                if df.empty:
                    st.session_state.chat_history.append({"role": "assistant", "content": "SYSTEM OFFLINE: Data is not loaded yet. Please wait for the first monitoring run."})
                    st.rerun() 
                
                st.session_state.chat_history.append({"role": "user", "content": prompt})
                
                df_latest = load_data().sort_values("DateTime", ascending=False).drop_duplicates(subset=["Website Name"], keep="first").reset_index(drop=True)
                
                site_match = next((name for name in site_names_list if name.lower() in prompt.lower()), None)
                
                if site_match:
                    response = analyze_downtime(
                        site_match, 
                        df_latest, 
                        RESPONSE_TIME_THRESHOLD, 
                        SSL_ALERT_DAYS
                    )
                elif "thank" in prompt.lower() or "bye" in prompt.lower():
                    response = "You're welcome! I am here 24/7 if you need further analysis. Namaste Sir! (Jumping off now)"
                elif "sites" in prompt.lower() or "list" in prompt.lower():
                    response = "Namaste Sir! I am currently monitoring these sites: **" + ", ".join(site_names_list) + "**"
                else:
                    response = "BEEP! I did not recognize the site name. Try: **" + site_names_list[0] + "** or **" + site_names_list[-1] + "**."

                st.session_state.chat_history.append({"role": "assistant", "content": response})
                st.rerun() 


st.markdown("---")

# --- MODAL IMPLEMENTATION ---
if st.session_state.show_site_details_modal and st.session_state.selected_site_name:
    site_name = st.session_state.selected_site_name
    site_config = sites_map.get(site_name, {})
    site_state_data = site_state.get(site_name, {})
    # FIX: Use 'Site Name' if 'Website Name' is unavailable in the snapshot data (though it shouldn't be in this code block)
    df_latest_row = df_latest[df_latest['Website Name'] == site_name].copy() 
    
    with st.expander(f"Site Details & Maintenance: {site_name}", expanded=True):
        render_site_details_modal(site_name, site_config, site_state_data, df, df_latest_row)
        if st.button("Close Details", key="close_modal_btn", type="secondary"):
            st.session_state.show_site_details_modal = False
            st.session_state.selected_site_name = None
            st.rerun()
# --- END MODAL IMPLEMENTATION ---

# ==========================================================
# 2. LATEST MONITORING SNAPSHOT (Compact Table with Badges)
# ==========================================================
st.markdown("<h2 class='futuristic-sub'>LATEST MONITORING SNAPSHOT (Compact)</h2>", unsafe_allow_html=True)

# Download button for the snapshot data
snapshot_csv = convert_df_to_csv(df_latest)
st.download_button(
    label="⬇️ Download Snapshot Data (CSV)",
    data=snapshot_csv,
    file_name=f'orsac_snapshot_{datetime.now().strftime("%Y%m%d_%H%M%S")}.csv',
    mime='text/csv',
    key='download_snapshot_button'
)

# Define the highly compact columns for the latest status 
snapshot_cols = [c for c in [
    "Website Name", "status_norm", "Status", "Sensitive", "Alert Sent", "Suspect", 
    "Ping (ms)", "DNS Time (ms)", "SSL Days Left", "SSL Expiry Date", "Keyword Check", "probe_node" # NEW probe_node
] if c in df_latest.columns]

# Prepare the data frame
df_snapshot = df_latest[snapshot_cols].copy()

def format_ssl_days(x):
    val = safe_float_or_none(x)
    if val is not None and not pd.isna(val):
        return str(int(val))
    return str(x).strip()

if "SSL Days Left" in df_snapshot.columns:
    df_snapshot["SSL Days Left"] = df_snapshot["SSL Days Left"].apply(format_ssl_days)
    
# Format ms values (Ping/DNS)
df_snapshot = format_numeric_columns(df_snapshot, ["Ping (ms)", "DNS Time (ms)"])

# Rename columns for clarity in the snapshot view
df_snapshot = df_snapshot.rename(columns={
    "Website Name": "Site Name",
    "Ping (ms)": "Ping (ms)",
    "DNS Time (ms)": "DNS (ms)",
    "SSL Days Left": "SSL Days",
    "SSL Expiry Date": "SSL Expiry",
    "status_norm": "Status", # Use canonical status as primary display
    "Status": "Detail Status", # Keep original status as secondary display
    "probe_node": "Probe"
})

# --- MODIFIED: RENDER TABLE FIRST, THEN BUTTONS BELOW ---

# 1. Render the HTML table (full width, no placeholder column needed)
render_table_with_badges(df_snapshot, title="", scrollable=False, is_snapshot=False) # is_snapshot=False removes the placeholder column

st.markdown("### Site Details (Click Eye Icon Below)")

# 2. Render buttons in a horizontal container (aligned left)
# This forces the buttons to appear in a row underneath the table.
button_row_container = st.container()

with button_row_container:
    cols = st.columns(len(df_snapshot) + 1) # Create a column for each site plus one spacer/header
    
    # Optional: Add a subtle header for the button row
    with cols[0]:
        st.markdown("<div style='height: 35px; text-align: left; font-weight: bold; padding-top: 5px;'>Action:</div>", unsafe_allow_html=True)
    
    # Iterate through each row of the snapshot data and place the button
    for index, r in df_snapshot.iterrows():
        site_name_for_button = r['Site Name']
        
        with cols[index + 1]:
            # Use a tiny placeholder text (Site Name Initial) to label the button column
            st.markdown(f"<div style='text-align: center; font-size: 10px; font-weight: bold;'>{site_name_for_button.split()[0][0].upper()}</div>", unsafe_allow_html=True)
            
            # Render the Streamlit button, forcing it to primary to take the blinking CSS
            if st.button("👁️", key=f"details_trigger_{site_name_for_button}", help=f"View details for {site_name_for_button}", use_container_width=True, type="primary"):
                st.session_state.show_site_details_modal = True
                st.session_state.selected_site_name = site_name_for_button
                st.rerun()

# --- MODIFIED END ---

st.markdown("---")


# ==========================================================
# 3. DETAILED EVENT LOG (Paginated Table)
# ==========================================================
st.markdown("<h2 class='futuristic-sub'>DETAILED EVENT LOG</h2>", unsafe_allow_html=True) 

df_log = df.sort_values("DateTime", ascending=False).copy()
TOTAL_LOG_ROWS = len(df_log)
LOG_PAGE_SIZE = 20 
MAX_PAGES = math.ceil(TOTAL_LOG_ROWS / LOG_PAGE_SIZE)
current_page = st.session_state.event_log_page

start_idx = current_page * LOG_PAGE_SIZE
end_idx = start_idx + LOG_PAGE_SIZE
end_idx = min(end_idx, TOTAL_LOG_ROWS)

# Add download button for the full log here
download_log_col, _ = st.columns([0.25, 0.75])
with download_log_col:
    st.download_button(
        label=f"⬇️ Download Full Log ({TOTAL_LOG_ROWS} rows)",
        data=convert_df_to_csv(df_log),
        file_name=f'orsac_monitor_log_{datetime.now().strftime("%Y%m%d_%H%M%S")}.csv',
        mime='text/csv',
        key='download_full_log'
    )
st.markdown(f"<p style='font-size: 14px; margin-top: 10px; color: var(--text-secondary);'>Showing entries {start_idx + 1} to {end_idx} of {TOTAL_LOG_ROWS}</p>", unsafe_allow_html=True)


last_n = df_log.iloc[start_idx:end_idx].copy()

# New list of all performance metrics for formatting
perf_metrics_cols = [
    "Ping (ms)", "Connection Time (ms)", "TCP Connect (ms)", "TLS Handshake (ms)", 
    "DNS Time (ms)", "HTTP TTFB (ms)", "HTTP FirstChunk (ms)", 
    "HTTP Total (ms)", "Content Size (KB)", "Redirects"
]

# Format numeric columns (leaving 'Failed' as strings)
last_n = format_numeric_columns(last_n, perf_metrics_cols)

# Only process "SSL Days Left" here
for col in ["SSL Days Left"]:
    if col in last_n.columns:
        last_n[col] = last_n[col].apply(lambda x: str(int(safe_float_or_none(x))) if pd.notna(safe_float_or_none(x)) else str(x).strip())

# Enrich last_n with site-level flags
last_n["Website Name"] = last_n["Website Name"].astype(str)
last_n["Sensitive"] = last_n["Website Name"].apply(lambda n: bool((sites_map.get(n) or {}).get("sensitive", False)))
last_n["Alert Sent"] = last_n["Website Name"].apply(lambda n: bool(_get_state(n, "alert_sent", False)))
last_n["Consecutive Failures"] = last_n["Website Name"].apply(lambda n: int(_get_state(n, "consecutive_failures", 0) or 0))
last_n["Down Since"] = last_n["Website Name"].apply(lambda n: _get_state(n, "down_since", None))
last_n["Confirmed Down"] = last_n["Alert Sent"]
last_n["Suspect"] = last_n["Consecutive Failures"].apply(lambda x: x > 0 and x < 3)

# Choose display columns (monitoring relevant, plus badges) 
display_cols = [c for c in [
    "DateTime", "Website Name", "URL", "run_id", "probe_node", "status_norm", "Status", "http_status_code", # NEW LOG FIELDS
    "Ping (ms)", "Connection Time (ms)", "DNS Time (ms)", "TCP Connect (ms)", "TLS Handshake (ms)",
    "HTTP TTFB (ms)", "HTTP FirstChunk (ms)", "HTTP Total (ms)",
    "Keyword Check", "SSL Days Left", "Notes"
] if c in last_n.columns]

last_n = last_n[display_cols].copy()

# Rename columns for log table clarity
last_n = last_n.rename(columns={
    "run_id": "Run ID",
    "probe_node": "Probe Node",
    "status_norm": "Status (Canon)",
    "Status": "Status (Detail)",
    "http_status_code": "HTTP Code",
})


# Render as HTML table with badges - SET SCROLLABLE=TRUE
render_table_with_badges(last_n, title="", scrollable=True) 

# Pagination Controls
if MAX_PAGES > 1:
    page_number = st.slider(
        'Page:',
        min_value=1,
        max_value=MAX_PAGES,
        value=current_page + 1,
        step=1,
        key="log_page_slider",
        help=f"Select page to view ({LOG_PAGE_SIZE} rows per page)"
    )
    if page_number != current_page + 1:
        st.session_state.event_log_page = page_number - 1
        st.rerun()

st.markdown("---")


# ==========================================================
# 4. PERFORMANCE CHARTS (Metrics Separated and Stacked Vertically)
# ==========================================================
st.markdown("<h2 class='futuristic-sub'>PERFORMANCE TIMES (ms) — LATEST SNAPSHOT</h2>", unsafe_allow_html=True)

site_names = df_latest["Website Name"].astype(str).tolist()

def get_series_data(metric_name, color):
    data_points = []
    for _, row in df_latest.iterrows():
        value = safe_float_or_none(row.get(metric_name))
        data_points.append(value)
    return data_points

# --- Ping Time (Mandatory Ping Check) ---
ping_data = get_series_data("Ping (ms)", "#007BFF")
st.markdown("<div class='chart-container'>", unsafe_allow_html=True)
st.caption("Ping Time (ms) per Site (ICMP Check)")
ping_options = create_line_chart_options("Ping (ms)", ping_data, "#007BFF", site_names, y_name="Time (ms)")
st_echarts(options=sanitize_for_json(ping_options), height="300px")
st.markdown("</div>", unsafe_allow_html=True)

# --- Connection Time (DNS + TCP only) ---
if "Connection Time (ms)" in df_latest.columns:
    conn_data = get_series_data("Connection Time (ms)", "#28A745") 
    st.markdown("<div class='chart-container'>", unsafe_allow_html=True)
    st.caption("Connection Time (DNS + TCP Connect) (ms)")
    conn_options = create_line_chart_options("Connection Time (ms)", conn_data, "#28A745", site_names, y_name="Time (ms)")
    st_echarts(options=sanitize_for_json(conn_options), height="300px")
    st.markdown("</div>", unsafe_allow_html=True)

# --- DNS Time ---
dns_data = get_series_data("DNS Time (ms)", "#17A2B8")
st.markdown("<div class='chart-container'>", unsafe_allow_html=True)
st.caption("DNS Resolution Time (ms)")
dns_options = create_line_chart_options("DNS Time (ms)", dns_data, "#17A2B8", site_names, y_name="Time (ms)")
st_echarts(options=sanitize_for_json(dns_options), height="300px")
st.markdown("</div>", unsafe_allow_html=True)

# --- TCP Connect Time ---
if "TCP Connect (ms)" in df_latest.columns:
    tcp_data = get_series_data("TCP Connect (ms)", "#28A745")
    st.markdown("<div class='chart-container'>", unsafe_allow_html=True)
    st.caption("TCP Connect Latency (ms)")
    tcp_options = create_line_chart_options("TCP Connect (ms)", tcp_data, "#28A745", site_names, y_name="Time (ms)")
    st_echarts(options=sanitize_for_json(tcp_options), height="300px")
    st.markdown("</div>", unsafe_allow_html=True)

# --- TLS Handshake Time (NEW) ---
if "TLS Handshake (ms)" in df_latest.columns:
    tls_data = get_series_data("TLS Handshake (ms)", "#6C757D")
    st.markdown("<div class='chart-container'>", unsafe_allow_html=True)
    st.caption("TLS Handshake Time (ms)")
    tls_options = create_line_chart_options("TLS Handshake (ms)", tls_data, "#6C757D", site_names, y_name="Time (ms)")
    st_echarts(options=sanitize_for_json(tls_options), height="300px")
    st.markdown("</div>", unsafe_allow_html=True)

# --- HTTP TTFB Time (NEW - Replaces general HTTP Time) ---
if "HTTP TTFB (ms)" in df_latest.columns:
    ttfb_data = get_series_data("HTTP TTFB (ms)", "#007BFF")
    st.markdown("<div class='chart-container'>", unsafe_allow_html=True)
    st.caption(f"HTTP TTFB (Time To First Byte) (ms) (Threshold: {RESPONSE_TIME_THRESHOLD}ms)")
    ttfb_options = create_line_chart_options("HTTP TTFB (ms)", ttfb_data, "#007BFF", site_names, y_name="Time (ms)", threshold=RESPONSE_TIME_THRESHOLD)
    st_echarts(options=sanitize_for_json(ttfb_options), height="300px")
    st.markdown("</div>", unsafe_allow_html=True)


st.markdown("---")

# ==========================================================
# 5. EXPIRY CHARTS (Line Charts Separated)
# ==========================================================
st.markdown("<h2 class='futuristic-sub'>CERTIFICATE EXPIRY STATUS</h2>", unsafe_allow_html=True)

# --- SSL Expiry Chart ---
ssl_data = get_series_data("SSL Days Left", "#DC3545")
st.caption(f"SSL Days Left per Site (Warning Threshold: {SSL_ALERT_DAYS} days)")
ssl_options = create_line_chart_options("SSL Days Left", ssl_data, "#DC3545", site_names, y_name="Days Left", threshold=SSL_ALERT_DAYS)
st_echarts(options=sanitize_for_json(ssl_options), height="300px")

st.markdown("---")
st.caption("Status Colors: Green (🟢) = Up, Amber (🟡) = Slow/Warning, Red (🔴) = Down/Error. Chart lines show individual site metrics clearly.")