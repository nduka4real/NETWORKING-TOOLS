"""Fast, validated network diagnostics and conservative OS fingerprinting."""
import ipaddress, re, subprocess
CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

def valid_target(value):
    value=(value or "").strip()
    if not value or len(value)>253 or value.startswith("-"): return False
    try: ipaddress.ip_address(value); return True
    except ValueError:
        return bool(re.fullmatch(r"(?=.{1,253}$)(?:[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)(?:\.(?:[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?))*",value))

def run_trace(target, max_hops=24, timeout_ms=700):
    p=subprocess.run(["tracert.exe","-d","-h",str(max_hops),"-w",str(timeout_ms),target],capture_output=True,text=True,encoding="utf-8",errors="replace",timeout=max(20,max_hops*timeout_ms/1000+8),creationflags=CREATE_NO_WINDOW)
    return p.returncode,(p.stdout+p.stderr).strip()

def run_nslookup(target, dns_server=None):
    args=["nslookup.exe",target]
    if dns_server:
        if not valid_target(dns_server): raise ValueError("DNS server must be a valid IP address or hostname")
        args.append(dns_server)
    p=subprocess.run(args,capture_output=True,text=True,encoding="utf-8",errors="replace",timeout=12,creationflags=CREATE_NO_WINDOW)
    return p.returncode,(p.stdout+p.stderr).strip()

def fingerprint_os(ip):
    """Best-effort label only; TTL is a clue, not authoritative OS detection."""
    try:
        p=subprocess.run(["ping.exe","-n","1","-w","350",ip],capture_output=True,text=True,encoding="utf-8",errors="replace",timeout=1.5,creationflags=CREATE_NO_WINDOW)
        m=re.search(r"TTL[=|:](\d+)",p.stdout+p.stderr,re.I)
        if not m: return "Unknown"
        ttl=int(m.group(1))
        if ttl<=64: return "Linux/Unix (TTL hint)"
        if ttl<=128: return "Windows (TTL hint)"
        return "Network appliance (TTL hint)"
    except Exception: return "Unknown"
