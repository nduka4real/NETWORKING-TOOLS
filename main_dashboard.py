import ctypes, json, os, platform, queue, subprocess, sys, threading, time
from datetime import datetime, timedelta
from pathlib import Path
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, simpledialog
import re
import math
import ipaddress
import html as html_lib
import shlex
import socket
import urllib.request
import urllib.error

try:
    import websocket  # websocket-client; used for Google/M-Lab NDT7 speed testing
except ImportError:
    websocket = None
from concurrent.futures import ThreadPoolExecutor, as_completed

from remote_access import run_ssh, open_rdp
from network_tools import run_trace, run_nslookup, fingerprint_os

TITLE = "NDUKS TECH Network Doctor v5.1"

# -------------------------------------------------------------------------
# COMMAND DATABASE
# -------------------------------------------------------------------------
from command_catalog import COMMAND_DB


def is_admin():
    try:
        return os.name == "nt" and bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False

def command(args, timeout=20):
    if isinstance(args, str):
        args = shlex.split(args, posix=(os.name != "nt"))
    if not args:
        raise ValueError("No command was supplied")
    p = subprocess.run(list(args), shell=False, capture_output=True, text=True,
        timeout=timeout, encoding="utf-8", errors="replace",
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    return p.returncode, ((p.stdout or "") + (p.stderr or "")).strip()

def powershell_run(script, timeout=20):
    exe = "powershell.exe" if os.name == "nt" else "powershell"
    proc = subprocess.Popen(
        [exe, "-NoLogo", "-NoProfile", "-NonInteractive",
         "-ExecutionPolicy", "Bypass", "-Command", script],
        shell=False, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, encoding="utf-8", errors="replace",
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
        return proc.returncode, ((stdout or "") + (stderr or "")).strip()
    except subprocess.TimeoutExpired:
        subprocess.run(
            ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
            capture_output=True, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)
        )
        try:
            stdout, stderr = proc.communicate(timeout=5)
        except Exception:
            stdout, stderr = "", ""
        raise RuntimeError(f"PowerShell command timed out after {timeout} seconds. The process tree was terminated.")

def powershell_json(script):
    code, output = powershell_run(script, 20)
    if code:
        raise RuntimeError(output or "PowerShell query failed")
    if not output.strip():
        return {}
    try:
        return json.loads(output)
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"PowerShell returned invalid JSON: {output[:500]}") from exc

from network_tools import valid_target


def fmt_bytes(n):
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if abs(n) < 1024.0:
            return f"{n:.1f} {unit}"
        n /= 1024.0
    return f"{n:.1f} PB"

def send_wol(mac, broadcast="255.255.255.255", port=9):
    mac_clean = re.sub(r"[^0-9a-fA-F]", "", mac)
    if len(mac_clean) != 12:
        raise ValueError(f"Invalid MAC: {mac}")
    mac_bytes = bytes.fromhex(mac_clean)
    packet = b"\xff" * 6 + mac_bytes * 16
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    try:
        s.sendto(packet, (broadcast, port))
        if port == 9: s.sendto(packet, (broadcast, 7))
    finally:
        s.close()

def scan_ports(ip, ports, timeout=0.4, workers=60):
    def probe(port):
        try:
            with socket.create_connection((ip, port), timeout=timeout):
                return (port, True)
        except Exception:
            return (port, False)
    results = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for res in pool.map(probe, ports):
            results.append(res)
    return results

COMMON_PORTS = [21, 22, 23, 25, 53, 80, 110, 135, 139, 143, 443, 445,
                587, 993, 995, 1433, 3306, 3389, 5432, 5900, 8080, 8443, 9100]

def geolocate_ips(ips):
    ips = [ip for ip in ips if ip and not ipaddress.ip_address(ip).is_private and not ipaddress.ip_address(ip).is_loopback]
    if not ips: return {}
    payload = json.dumps([{"query": ip} for ip in ips]).encode()
    req = urllib.request.Request("http://ip-api.com/batch?fields=status,country,city,lat,lon,query",
                                 data=payload, method="POST", headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=5) as r:
            data = json.loads(r.read().decode())
        return {item["query"]: item for item in data if item.get("status") == "success"}
    except Exception:
        return {}

class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(TITLE); self.geometry("1360x900"); self.minsize(1150, 780)
        self.configure(bg="#edf2f7")
        self.events = queue.Queue(); self.busy = False; self.monitoring = False
        self.snapshot = {}; self.previous = {}; self.adapters = []
        self.adapter = tk.StringVar(); self.dns = tk.StringVar(value="Cloudflare")
        self.status = tk.StringVar(value="Starting...")

        self.graph_data = []
        self.graph_target = tk.StringVar(value="1.1.1.1")
        self.monitoring_target = tk.StringVar(value="8.8.8.8")
        self.packet_loss = 0.0
        self.download_speed = 0.0
        self.upload_speed = 0.0
        self.speed_testing = False
        self.is_running = True

        self.throughput_data = {"in": [], "out": []}
        self.throughput_monitoring = False
        self.throughput_prev = None
        self._tp_session_in = 0
        self._tp_session_out = 0

        self.watchdog_running = False
        self.watchdog_interval = 300
        self.watchdog_log_path = Path.home() / "NDUKS-watchdog.csv"
        self.watchdog_failures = 0

        self._ui(); self.after(150, self._poll)
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.log("NDUKS TECH Network Doctor v5.1 started.")
        self.status.set("Administrator mode" if is_admin() else "Standard mode — repairs need Administrator")
        self.status_label.configure(fg="#15803d" if is_admin() else "#a16207")
        self.refresh()

    def on_close(self):
        self.stop_all()
        self.destroy()

    def stop_all(self):
        self.is_running = False
        self.monitoring = False
        self.throughput_monitoring = False
        self.watchdog_running = False
        self.speed_testing = False
        self.busy = False
        self.status.set("Stop requested — background tasks are winding down")
        self.log("STOP ALL requested. Cooperative background tasks are stopping; active OS calls finish at their timeout.", "warn")
        self.metrics["download"].set("—")
        self.metrics["upload"].set("—")
        self.loss_lbl.config(text="Loss: —", fg="#a16207")
        self.wd_state_lbl.config(text="Stopped", fg="#b91c1c")
        self.topo_status.config(text="Scan stop requested.")

    def _ui(self):
        h=tk.Frame(self,bg="#102a43",height=86); h.pack(fill="x"); h.pack_propagate(False)
        tk.Label(h,text="NDUKS TECH",bg="#102a43",fg="#7dd3fc",font=("Segoe UI",10,"bold")).pack(anchor="w",padx=20,pady=(9,0))
        tk.Label(h,text="Network Doctor  |  Version 5.1",bg="#102a43",fg="white",font=("Segoe UI",20,"bold")).pack(anchor="w",padx=20)
        tk.Label(h,text="Diagnose • Monitor • Repair • Map • Wi-Fi • Watchdog • SysAdmin",bg="#102a43",fg="#cbd5e1").place(relx=1,x=-145,y=48,anchor="e")
        self.stop_button = tk.Button(h, text="🛑 STOP ALL", command=self.stop_all, bg="#b91c1c", fg="white",
                                     activebackground="#7f1d1d", activeforeground="white",
                                     font=("Segoe UI",10,"bold"), relief="flat", padx=14, pady=7)
        self.stop_button.place(relx=1, x=-18, y=43, anchor="e")

        st=ttk.Style(self)
        try: st.theme_use("clam")
        except tk.TclError: pass
        st.configure("TFrame",background="#edf2f7"); st.configure("Card.TFrame",background="white")
        st.configure("Card.TLabel",background="white",font=("Segoe UI",10,"bold"))
        st.configure("TButton",font=("Segoe UI",9),padding=7)
        st.configure("Treeview",font=("Segoe UI",9),rowheight=24)

        root=ttk.Frame(self,padding=14); root.pack(fill="both",expand=True)
        self.notebook = ttk.Notebook(root); self.notebook.pack(fill="both", expand=True)

        self.tab_dashboard = ttk.Frame(self.notebook, style="Card.TFrame", padding=10)
        self.tab_monitor   = ttk.Frame(self.notebook, style="Card.TFrame", padding=10)
        self.tab_topology  = ttk.Frame(self.notebook, style="Card.TFrame", padding=10)
        self.tab_wifi      = ttk.Frame(self.notebook, style="Card.TFrame", padding=10)
        self.tab_sysadmin  = ttk.Frame(self.notebook, style="Card.TFrame", padding=10)
        self.tab_watchdog  = ttk.Frame(self.notebook, style="Card.TFrame", padding=10)

        for tab, name in [(self.tab_dashboard, "  Dashboard  "),
                          (self.tab_monitor,   "  Monitor  "),
                          (self.tab_topology,  "  Network Topology  "),
                          (self.tab_wifi,      "  Wi-Fi  "),
                          (self.tab_sysadmin,  "  SysAdmin Tools  "),
                          (self.tab_watchdog,  "  Watchdog  ")]:
            self.notebook.add(tab, text=name)

        self._build_dashboard()
        self._build_monitor()
        self._build_topology()
        self._build_wifi()
        self._build_sysadmin()
        self._build_watchdog()

        foot=tk.Frame(self,bg="#e2e8f0"); foot.pack(fill="x")
        tk.Label(foot,text="Caution: adapter changes, DHCP release, DNS changes and stack resets can interrupt connectivity.",bg="#e2e8f0",fg="#475569",font=("Segoe UI",8)).pack(anchor="w",padx=15,pady=5)

    def _build_dashboard(self):
        bar=ttk.Frame(self.tab_dashboard,style="Card.TFrame",padding=10); bar.pack(fill="x",pady=(0,9))
        self.status_label=tk.Label(bar,textvariable=self.status,bg="white",fg="#334155",font=("Segoe UI",10,"bold"))
        self.status_label.pack(side="left")
        
        ttk.Button(bar,text="Speed Test",command=self.run_speed_test).pack(side="right", padx=(0,5))
        ttk.Button(bar,text="Refresh dashboard",command=self.resume_and_refresh).pack(side="right")
        ttk.Button(bar,text="Trace / NSLookup",command=lambda:self.notebook.select(self.tab_sysadmin)).pack(side="right",padx=(0,5))
        ttk.Button(bar,text="Remote Access / Commands",command=lambda:self.notebook.select(self.tab_sysadmin)).pack(side="right",padx=(0,5))

        metrics=ttk.Frame(self.tab_dashboard); metrics.pack(fill="x",pady=(0,9)); self.metrics={}
        for key,label in [("adapter","ACTIVE ADAPTER"),("ip","IPV4 ADDRESS"),("gateway","GATEWAY"),
                          ("internet","INTERNET"),("latency","LATENCY"),
                          ("download","DOWNLOAD"),("upload","UPLOAD")]:
            c=ttk.Frame(metrics,style="Card.TFrame",padding=10); c.pack(side="left",fill="both",expand=True,padx=(0,6))
            ttk.Label(c,text=label,style="Card.TLabel").pack(anchor="w")
            v=tk.StringVar(value="Checking..." if key not in ("download","upload") else "—")
            self.metrics[key]=v
            color = "#0e7490" if key in ("download","upload") else "#075985"
            tk.Label(c,textvariable=v,bg="white",fg=color,font=("Segoe UI",11,"bold"),wraplength=160).pack(anchor="w",pady=(7,0))

        strip=ttk.Frame(self.tab_dashboard); strip.pack(fill="x", pady=(0,9))
        self.strip_vars = {}
        for key,label in [("vpn","VPN / PROXY"),("ipv6","IPV6"),("firewall","FIREWALL")]:
            c=ttk.Frame(strip,style="Card.TFrame",padding=8); c.pack(side="left",fill="both",expand=True,padx=(0,6))
            ttk.Label(c,text=label,style="Card.TLabel").pack(anchor="w")
            v=tk.StringVar(value="—")
            self.strip_vars[key]=v
            tk.Label(c,textvariable=v,bg="white",fg="#334155",font=("Segoe UI",10,"bold"),wraplength=340).pack(anchor="w",pady=(4,0))

        ips_frame = ttk.Frame(self.tab_dashboard, style="Card.TFrame", padding=10)
        ips_frame.pack(fill="x", pady=(0,9))
        ttk.Label(ips_frame, text="ALL SYSTEM IPs (Physical & Virtual NICs)", style="Card.TLabel").pack(anchor="w")
        
        self.ips_tree = ttk.Treeview(ips_frame, columns=("name", "ip", "status"), show="headings", height=4)
        for col,title,width in [("name","ADAPTER DESCRIPTION", 350),("ip","IP ADDRESS", 200),("status","STATUS", 100)]:
            self.ips_tree.heading(col,text=title); self.ips_tree.column(col,width=width)
        self.ips_tree.pack(fill="x", pady=(5,0))

        body=ttk.Frame(self.tab_dashboard); body.pack(fill="both",expand=True)

        left_outer = ttk.Frame(body, style="Card.TFrame", padding=10)
        left_outer.pack(side="left", fill="y", padx=(0,9))
        canvas = tk.Canvas(left_outer, bg="white", highlightthickness=0, width=260)
        scroll = ttk.Scrollbar(left_outer, orient="vertical", command=canvas.yview)
        left = ttk.Frame(canvas, style="Card.TFrame")
        left.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=left, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        def _wheel(event):
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
            return "break"
        canvas.bind("<MouseWheel>", _wheel)
        left.bind("<MouseWheel>", _wheel)

        right=ttk.Frame(body,style="Card.TFrame",padding=10); right.pack(side="left",fill="both",expand=True)

        ttk.Label(left,text="DIAGNOSTICS & REPAIR",style="Card.TLabel").pack(anchor="w",pady=(0,5))
        for label,fn in [
            ("Run smart diagnosis",self.diagnose),("Compare before / after",self.compare),
            ("Flush DNS",lambda:self.repair("Flush DNS","ipconfig /flushdns")),
            ("Reset Winsock",lambda:self.repair("Reset Winsock","netsh winsock reset",True)),
            ("Reset TCP/IP",lambda:self.repair("Reset TCP/IP","netsh int ip reset",True)),
            ("Release / renew IP",self.release_renew),
            ("Clear ARP cache",lambda:self.repair("Clear ARP cache","arp -d *"))
        ]: ttk.Button(left,text=label,command=fn,width=27).pack(fill="x",pady=2)

        ttk.Separator(left).pack(fill="x",pady=6)
        ttk.Label(left,text="NETWORK ADAPTER",style="Card.TLabel").pack(anchor="w")
        self.adapter_box=ttk.Combobox(left,textvariable=self.adapter,state="readonly",width=25)
        self.adapter_box.pack(fill="x",pady=4)
        ttk.Button(left,text="Refresh adapters",command=self.load_adapters).pack(fill="x",pady=2)
        ttk.Button(left,text="Adapter details",command=self.show_adapter_details).pack(fill="x",pady=2)
        ttk.Button(left,text="Disable selected adapter",command=lambda:self.adapter_change(False)).pack(fill="x",pady=2)
        ttk.Button(left,text="Enable selected adapter",command=lambda:self.adapter_change(True)).pack(fill="x",pady=2)

        ttk.Separator(left).pack(fill="x",pady=6)
        ttk.Label(left,text="DNS PROVIDER",style="Card.TLabel").pack(anchor="w")
        self.dns_box=ttk.Combobox(left,textvariable=self.dns,state="readonly",width=25,
            values=["Cloudflare","Google","Quad9","Automatic (DHCP)"])
        self.dns_box.pack(fill="x",pady=4)
        ttk.Button(left,text="Apply DNS to selected adapter",command=self.apply_dns).pack(fill="x",pady=2)

        ttk.Separator(left).pack(fill="x",pady=6)
        ttk.Label(left,text="SYSTEM NETWORK FILES",style="Card.TLabel").pack(anchor="w")
        ttk.Button(left,text="View hosts file",command=self.view_hosts_file).pack(fill="x",pady=2)
        ttk.Button(left,text="View system proxy",command=self.view_system_proxy).pack(fill="x",pady=2)
        ttk.Button(left,text="TCP connections",command=self.view_tcp_connections).pack(fill="x",pady=2)

        ttk.Separator(left).pack(fill="x",pady=6)
        ttk.Button(left,text="Export HTML Report",command=self.export_report).pack(fill="x",pady=2)

        ttk.Label(right,text="DIAGNOSTIC FINDINGS",style="Card.TLabel").pack(anchor="w")
        f_frame = ttk.Frame(right); f_frame.pack(fill="x", pady=(7,10))
        self.findings=ttk.Treeview(f_frame,columns=("status","finding","advice"),show="headings",height=6)
        for col,title,width in [("status","STATUS",80),("finding","FINDING",210),("advice","RECOMMENDATION",430)]:
            self.findings.heading(col,text=title); self.findings.column(col,width=width)
        f_scroll = ttk.Scrollbar(f_frame, orient="vertical", command=self.findings.yview)
        self.findings.configure(yscrollcommand=f_scroll.set)
        self.findings.pack(side="left", fill="x", expand=True)
        f_scroll.pack(side="right", fill="y")
        self.findings.tag_configure("bad",foreground="#b91c1c"); self.findings.tag_configure("warn",foreground="#a16207"); self.findings.tag_configure("good",foreground="#15803d")

        ttk.Label(right,text="ACTIVITY LOG",style="Card.TLabel").pack(anchor="w")
        self.logbox=tk.Text(right,bg="#0b1728",fg="#dbeafe",insertbackground="white",font=("Consolas",9),relief="flat",padx=9,pady=8)
        self.logbox.pack(fill="both",expand=True,pady=(6,0))
        self.logbox.tag_configure("good",foreground="#86efac"); self.logbox.tag_configure("warn",foreground="#fcd34d"); self.logbox.tag_configure("bad",foreground="#fca5a5")
        self._bind_copy_menu(self.logbox)

    def _build_monitor(self):
        mon_frame = ttk.Frame(self.tab_monitor, style="Card.TFrame"); mon_frame.pack(fill="x", pady=(0,10))
        ttk.Label(mon_frame, text="LIVE NETWORK MONITOR (Latency & Packet Loss)", style="Card.TLabel").pack(anchor="w")
        ctrl_frame = ttk.Frame(mon_frame); ctrl_frame.pack(fill="x", pady=4)
        ttk.Label(ctrl_frame, text="Target IP/Host:").pack(side="left")
        ttk.Entry(ctrl_frame, textvariable=self.graph_target, width=15).pack(side="left", padx=5)
        ttk.Button(ctrl_frame, text="Start Monitor", command=self.start_monitor).pack(side="left", padx=5)
        ttk.Button(ctrl_frame, text="Stop Monitor", command=self.stop_monitor).pack(side="left")
        self.loss_lbl = tk.Label(ctrl_frame, text="Loss: 0.0%", fg="#15803d", font=("Segoe UI", 9, "bold"))
        self.loss_lbl.pack(side="left", padx=15)

        graph_container = ttk.Frame(mon_frame); graph_container.pack(fill="x", pady=5)
        self.graph_canvas = tk.Canvas(graph_container, bg="#0b1728", height=150, highlightthickness=0)
        h_scroll = ttk.Scrollbar(graph_container, orient="horizontal", command=self.graph_canvas.xview)
        self.graph_canvas.configure(xscrollcommand=h_scroll.set)
        self.graph_canvas.pack(fill="x", expand=True)
        h_scroll.pack(fill="x")
        self.graph_canvas.bind("<ButtonPress-1>", lambda e: self.graph_canvas.scan_mark(e.x, e.y))
        self.graph_canvas.bind("<B1-Motion>", lambda e: self.graph_canvas.scan_dragto(e.x, e.y, gain=1))

        tp_frame = ttk.Frame(self.tab_monitor, style="Card.TFrame"); tp_frame.pack(fill="x", pady=(0,10))
        ttk.Label(tp_frame, text="THROUGHPUT MONITOR (bytes/second, active adapter)", style="Card.TLabel").pack(anchor="w")
        tp_ctrl = ttk.Frame(tp_frame); tp_ctrl.pack(fill="x", pady=4)
        ttk.Button(tp_ctrl, text="Start Throughput", command=self.start_throughput).pack(side="left")
        ttk.Button(tp_ctrl, text="Stop Throughput",  command=self.stop_throughput).pack(side="left", padx=6)
        self.tp_in_lbl  = tk.Label(tp_ctrl, text="IN:  0 B/s",  fg="#38bdf8", font=("Consolas", 9, "bold"))
        self.tp_in_lbl.pack(side="left", padx=10)
        self.tp_out_lbl = tk.Label(tp_ctrl, text="OUT: 0 B/s", fg="#f59e0b", font=("Consolas", 9, "bold"))
        self.tp_out_lbl.pack(side="left", padx=10)
        self.tp_total_lbl = tk.Label(tp_ctrl, text="Session: 0 B in / 0 B out", fg="#94a3b8", font=("Consolas", 9))
        self.tp_total_lbl.pack(side="left", padx=10)

        tp_container = ttk.Frame(tp_frame); tp_container.pack(fill="x", pady=5)
        self.tp_canvas = tk.Canvas(tp_container, bg="#0b1728", height=150, highlightthickness=0)
        self.tp_canvas.pack(fill="x", expand=True)

        ping_frame = ttk.Frame(self.tab_monitor, style="Card.TFrame"); ping_frame.pack(fill="x", pady=(0,10))
        ttk.Label(ping_frame, text="SYSTEM PINGER", style="Card.TLabel").pack(anchor="w")
        p_ctrl = ttk.Frame(ping_frame); p_ctrl.pack(fill="x", pady=4)
        ttk.Label(p_ctrl, text="IP/Hostname:").pack(side="left")
        ttk.Entry(p_ctrl, textvariable=self.monitoring_target, width=20).pack(side="left", padx=5)
        ttk.Button(p_ctrl, text="Ping Target", command=self.ping_system).pack(side="left")
        self.ping_result_lbl = tk.Label(p_ctrl, text="Status: Idle", fg="#475569", font=("Segoe UI", 9, "bold"))
        self.ping_result_lbl.pack(side="left", padx=15)

    def _build_topology(self):
        topo_ctrl = ttk.Frame(self.tab_topology); topo_ctrl.pack(fill="x", pady=(0,10))
        ttk.Button(topo_ctrl, text="Scan Network (All NICs)", command=self.scan_network).pack(side="left")
        self.topo_status = tk.Label(topo_ctrl, text="Ready to scan.", bg="white", fg="#475569", font=("Segoe UI", 10, "bold"))
        self.topo_status.pack(side="left", padx=15)

        canvas_frame = ttk.Frame(self.tab_topology); canvas_frame.pack(fill="both", expand=True)
        self.topo_canvas = tk.Canvas(canvas_frame, bg="#0b1728", highlightthickness=0)
        v_scroll = ttk.Scrollbar(canvas_frame, orient="vertical", command=self.topo_canvas.yview)
        h_scroll = ttk.Scrollbar(canvas_frame, orient="horizontal", command=self.topo_canvas.xview)
        self.topo_canvas.configure(yscrollcommand=v_scroll.set, xscrollcommand=h_scroll.set)
        self.topo_canvas.grid(row=0, column=0, sticky="nsew")
        v_scroll.grid(row=0, column=1, sticky="ns")
        h_scroll.grid(row=1, column=0, sticky="ew")
        canvas_frame.grid_rowconfigure(0, weight=1); canvas_frame.grid_columnconfigure(0, weight=1)
        self.topo_canvas.bind("<ButtonPress-1>", lambda e: self.topo_canvas.scan_mark(e.x, e.y))
        self.topo_canvas.bind("<B1-Motion>", lambda e: self.topo_canvas.scan_dragto(e.x, e.y, gain=1))

        dev_frame = ttk.Frame(self.tab_topology, style="Card.TFrame", padding=10)
        dev_frame.pack(fill="x", pady=(10,0))
        ttk.Label(dev_frame, text="DISCOVERED DEVICES  (right-click a row for actions)", style="Card.TLabel").pack(anchor="w")

        dev_tree_frame = ttk.Frame(dev_frame); dev_tree_frame.pack(fill="x", pady=5)
        self.dev_tree = ttk.Treeview(dev_tree_frame, columns=("type", "ip", "mac", "name", "os"), show="headings", height=6)
        for col, text, width in [("type", "DEVICE TYPE", 110), ("ip", "IP ADDRESS", 135), ("mac", "MAC ADDRESS", 160), ("name", "HOSTNAME", 210), ("os", "DETECTED OS (BEST EFFORT)", 210)]:
            self.dev_tree.heading(col, text=text); self.dev_tree.column(col, width=width)
        dev_scroll = ttk.Scrollbar(dev_tree_frame, orient="vertical", command=self.dev_tree.yview)
        self.dev_tree.configure(yscrollcommand=dev_scroll.set)
        self.dev_tree.pack(side="left", fill="x", expand=True)
        dev_scroll.pack(side="right", fill="y")
        self._bind_device_menu()

    def _bind_device_menu(self):
        m = tk.Menu(self, tearoff=0)
        m.add_command(label="Wake-on-LAN", command=lambda: self.dev_action("wol"))
        m.add_command(label="Port scan (common)", command=lambda: self.dev_action("portscan"))
        m.add_command(label="Port scan (custom…)", command=lambda: self.dev_action("portscan_custom"))
        m.add_separator()
        m.add_command(label="Ping", command=lambda: self.dev_action("ping"))
        m.add_command(label="Traceroute", command=lambda: self.dev_action("traceroute"))
        self._device_menu = m
        def popup(event):
            row = self.dev_tree.identify_row(event.y)
            if row:
                self.dev_tree.selection_set(row)
                m.tk_popup(event.x_root, event.y_root)
        self.dev_tree.bind("<Button-3>", popup)

    def dev_action(self, action):
        sel = self.dev_tree.selection()
        if not sel: return
        vals = self.dev_tree.item(sel[0], "values")
        ip, mac = vals[1], vals[2]
        if action == "wol":
            if mac in ("N/A", "Unknown", ""):
                mac = simpledialog.askstring("Wake-on-LAN", f"MAC not known for {ip}. Enter MAC:")
            if not mac: return
            try:
                send_wol(mac)
                self.log(f"WoL magic packet sent to {mac} ({ip}).", "good")
                messagebox.showinfo("Wake-on-LAN", f"Magic packet sent to {mac}.\nDevice must have WoL enabled.")
            except Exception as e:
                self.log(f"WoL failed: {e}", "bad"); messagebox.showerror("Wake-on-LAN", str(e))
        elif action in ("portscan", "portscan_custom"):
            ports = COMMON_PORTS
            if action == "portscan_custom":
                raw = simpledialog.askstring("Port scan", "Ports (comma-separated or range like 1-1024):", initialvalue="1-1024")
                if not raw: return
                ports = []
                for part in raw.split(","):
                    part = part.strip()
                    if "-" in part:
                        try:
                            a, b = part.split("-", 1); ports.extend(range(int(a), int(b) + 1))
                        except ValueError: pass
                    elif part.isdigit(): ports.append(int(part))
                if not ports: return
                if len(ports) > 4096:
                    messagebox.showwarning("Too many ports", "Limit is 4096 ports per scan."); return
            self.scan_host_ports(ip, ports)
        elif action == "ping":
            self.monitoring_target.set(ip); self.ping_system()
        elif action == "traceroute":
            self.tool_target.set(ip); self.notebook.select(self.tab_sysadmin); self.run_traceroute()

    def scan_host_ports(self, ip, ports):
        self.log(f"Scanning {ip} — {len(ports)} ports...")
        def worker():
            res = scan_ports(ip, ports)
            open_ports = [p for p, ok in res if ok]
            self.events.put(("log", "portscan", f"Port scan {ip}: {open_ports or 'no open ports found'}",
                             "good" if open_ports else "warn"))
        threading.Thread(target=worker, daemon=True).start()

    def _build_wifi(self):
        ctrl = ttk.Frame(self.tab_wifi); ctrl.pack(fill="x", pady=(0,10))
        ttk.Button(ctrl, text="Refresh Wi-Fi", command=self.load_wifi).pack(side="left")
        self.wifi_status = tk.Label(ctrl, text="Not scanned yet.", bg="white", fg="#475569", font=("Segoe UI", 10, "bold"))
        self.wifi_status.pack(side="left", padx=15)
        self.wifi_warning = tk.Label(ctrl, text="", bg="white", fg="#b91c1c", font=("Segoe UI", 9, "bold"))
        self.wifi_warning.pack(side="left", padx=10)

        cur = ttk.Frame(self.tab_wifi, style="Card.TFrame", padding=10); cur.pack(fill="x", pady=(0,10))
        ttk.Label(cur, text="CURRENT CONNECTION", style="Card.TLabel").pack(anchor="w")
        self.wifi_current = tk.Label(cur, text="—", bg="white", fg="#075985",
                                     font=("Consolas", 10), justify="left", anchor="w")
        self.wifi_current.pack(fill="x", pady=(4,0))

        near = ttk.Frame(self.tab_wifi, style="Card.TFrame", padding=10); near.pack(fill="both", expand=True, pady=(0,10))
        ttk.Label(near, text="NEARBY ACCESS POINTS", style="Card.TLabel").pack(anchor="w")
        cols = ("ssid","bssid","signal","channel","band","auth")
        self.wifi_tree = ttk.Treeview(near, columns=cols, show="headings", height=6)
        for col,title,width in [("ssid","SSID",220),("bssid","BSSID",170),("signal","SIGNAL",90),
                                 ("channel","CHANNEL",80),("band","BAND",80),("auth","AUTH",140)]:
            self.wifi_tree.heading(col,text=title); self.wifi_tree.column(col,width=width)
        self.wifi_tree.pack(fill="both", expand=True)

        chart = ttk.Frame(self.tab_wifi, style="Card.TFrame", padding=10); chart.pack(fill="x", pady=(0,10))
        ttk.Label(chart, text="CHANNEL OVERLAP (count of APs per channel)", style="Card.TLabel").pack(anchor="w")
        self.wifi_canvas = tk.Canvas(chart, bg="#0b1728", height=180, highlightthickness=0)
        self.wifi_canvas.pack(fill="x", expand=True, pady=(6,0))

    def load_wifi(self):
        self.wifi_status.config(text="Scanning Wi-Fi...", fg="#a16207")
        self.wifi_warning.config(text="")
        def worker():
            try:
                _, cur_out = command(["netsh","wlan","show","interfaces"], 15)
                _, net_out = command(["netsh","wlan","show","networks","mode=bssid"], 25)
                self.events.put(("wifi_data", "wifi", (cur_out, net_out)))
            except Exception as e:
                self.events.put(("log", "wifi", f"Wi-Fi scan failed: {e}", "bad"))
        threading.Thread(target=worker, daemon=True).start()

    def _show_wifi(self, payload):
        cur_out, net_out = payload
        self.wifi_status.config(text="Scan complete.", fg="#15803d")

        cur_lines = []
        for ln in cur_out.splitlines():
            if any(k in ln for k in ("Name", "SSID", "Signal", "Channel", "Receive rate", "Transmit rate", "State")):
                cur_lines.append(ln.strip())
        self.wifi_current.config(text="\n".join(cur_lines) if cur_lines else "No active Wi-Fi interface.")

        self.wifi_tree.delete(*self.wifi_tree.get_children())
        ssid = None; bssid = None; signal = ""; channel = ""; band = ""; auth = ""
        aps = []
        for raw in net_out.splitlines():
            line = raw.strip()
            m = re.match(r"SSID\s+\d+\s*:\s*(.*)", line)
            if m: 
                ssid = m.group(1).strip()
                if ssid == "": ssid = "<Hidden Network>"
                continue
            m = re.match(r"Authentication\s*:\s*(.*)", line)
            if m: auth = m.group(1).strip(); continue
            m = re.match(r"BSSID\s+\d+\s*:\s*([0-9a-fA-F:]{17})", line)
            if m:
                if bssid:
                    aps.append({"ssid":ssid,"bssid":bssid,"signal":signal,"channel":channel,"auth":auth})
                bssid = m.group(1); signal=""; channel=""; band=""; continue
            m = re.match(r"Signal\s*:\s*(.*)", line)
            if m: signal = m.group(1).strip(); continue
            m = re.match(r"Channel\s*:\s*(.*)", line)
            if m: channel = m.group(1).strip(); continue
            m = re.match(r"Band\s*:\s*(.*)", line)
            if m: band = m.group(1).strip(); continue
        if bssid:
            aps.append({"ssid":ssid,"bssid":bssid,"signal":signal,"channel":channel,"auth":auth})

        if not aps:
            self.wifi_warning.config(text="⚠ No nearby networks found. Enable Windows Location Services to allow Wi-Fi scanning.")

        counts = {}
        for ap in aps:
            self.wifi_tree.insert("", "end", values=(ap["ssid"], ap["bssid"], ap["signal"],
                                                     ap["channel"], ap["band"], ap["auth"]))
            try:
                ch = int(re.sub(r"\D", "", ap["channel"]))
                counts[ch] = counts.get(ch, 0) + 1
            except Exception:
                pass
        self._draw_wifi_channels(counts)

    def _draw_wifi_channels(self, counts):
        c = self.wifi_canvas
        c.delete("all")
        width  = max(c.winfo_width(),  600)
        height = max(c.winfo_height(), 180)
        pad_l, pad_b, pad_t = 40, 30, 20
        
        if not counts:
            c.create_text(width/2, height/2, text="No access points found to plot.\n(Enable Location Services in Windows settings to fix this)", fill="#94a3b8", font=("Segoe UI", 10), justify="center")
            return
            
        max_ch = max(counts.keys())
        bar_w = max(12, (width - pad_l - 20) / max(max_ch, 14))
        max_count = max(counts.values())
        
        for ch, cnt in sorted(counts.items()):
            x = pad_l + (ch - 1) * bar_w
            h = (cnt / max_count) * (height - pad_b - pad_t)
            y = height - pad_b - h
            c.create_rectangle(x, y, x + bar_w - 2, height - pad_b, fill="#38bdf8", outline="")
            c.create_text(x + bar_w/2, height - pad_b + 10, text=str(ch), fill="#cbd5e1", font=("Consolas", 8))
            c.create_text(x + bar_w/2, y - 6, text=str(cnt), fill="#e0f2fe", font=("Consolas", 8))
            
        c.create_text(8, pad_t/2, text="APs", fill="#94a3b8", font=("Consolas", 8), anchor="w")

    def _build_sysadmin(self):
        # Use a canvas for the left panel to ensure scrolling if content is too long
        left_outer = ttk.Frame(self.tab_sysadmin, style="Card.TFrame", padding=10)
        left_outer.pack(side="left", fill="y", padx=(0,10)); left_outer.pack_propagate(False)
        left_outer.configure(width=420)

        canvas = tk.Canvas(left_outer, bg="white", highlightthickness=0)
        scroll = ttk.Scrollbar(left_outer, orient="vertical", command=canvas.yview)
        left = ttk.Frame(canvas, style="Card.TFrame")
        left.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0, 0), window=left, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        def _wheel(event):
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
            return "break"
        canvas.bind("<MouseWheel>", _wheel)
        left.bind("<MouseWheel>", _wheel)

        ttk.Label(left, text="SYSADMIN COMMAND REFERENCE", style="Card.TLabel").pack(anchor="w", pady=(0,10))
        
        # Remote Target Details
        ttk.Label(left, text="Remote Target (SSH) - Leave IP blank for Local:", style="Card.TLabel").pack(anchor="w", pady=(10, 2))
        remote_frame = ttk.Frame(left); remote_frame.pack(fill="x", pady=2)
        
        self.ssh_ip = tk.StringVar()
        self.ssh_user = tk.StringVar()
        self.ssh_pass = tk.StringVar()
        self.use_sudo = tk.BooleanVar(value=False)
        
        ttk.Label(remote_frame, text="IP:").pack(side="left")
        ttk.Entry(remote_frame, textvariable=self.ssh_ip, width=15).pack(side="left", padx=(0,5))
        ttk.Label(remote_frame, text="User:").pack(side="left")
        ttk.Entry(remote_frame, textvariable=self.ssh_user, width=10).pack(side="left", padx=(0,5))
        
        pass_frame = ttk.Frame(left); pass_frame.pack(fill="x", pady=2)
        ttk.Label(pass_frame, text="Pass:").pack(side="left")
        ttk.Entry(pass_frame, textvariable=self.ssh_pass, width=20, show="*").pack(side="left", padx=(0,5))
        ttk.Checkbutton(pass_frame, text="Use Sudo (Linux)", variable=self.use_sudo).pack(side="left")
        remote_actions = ttk.Frame(left); remote_actions.pack(fill="x", pady=(4,2))
        ttk.Button(remote_actions, text="Open Remote Desktop (RDP)", command=self.open_remote_desktop).pack(side="left", fill="x", expand=True, padx=(0,3))
        ttk.Button(remote_actions, text="Test SSH", command=self.test_ssh_connection).pack(side="left", fill="x", expand=True, padx=(3,0))

        ttk.Separator(left).pack(fill="x", pady=10)

        ttk.Label(left, text="Select Platform:").pack(anchor="w")
        self.platform_var = tk.StringVar(value="Windows 10/11 (CMD/PS)")
        self.platform_box = ttk.Combobox(left, textvariable=self.platform_var, state="readonly", values=list(COMMAND_DB.keys()))
        self.platform_box.pack(fill="x", pady=4)
        self.platform_box.bind("<<ComboboxSelected>>", self._update_command_list)

        ttk.Label(left, text="Select Command:").pack(anchor="w", pady=(10,0))
        cmd_frame = ttk.Frame(left); cmd_frame.pack(fill="both", expand=True, pady=4)
        self.cmd_listbox = tk.Listbox(cmd_frame, bg="white", font=("Consolas", 9), selectmode="single", height=10)
        self.cmd_listbox.pack(side="left", fill="both", expand=True)
        cmd_scroll = ttk.Scrollbar(cmd_frame, orient="vertical", command=self.cmd_listbox.yview)
        self.cmd_listbox.configure(yscrollcommand=cmd_scroll.set)
        cmd_scroll.pack(side="right", fill="y")
        
        self.cmd_desc_lbl = tk.Label(left, text="", bg="white", fg="#475569", font=("Segoe UI", 9), wraplength=380, justify="left")
        self.cmd_desc_lbl.pack(fill="x", pady=5)
        self.cmd_listbox.bind("<<ListboxSelect>>", self._on_command_select)

        ttk.Button(left, text="Run Selected Command", command=self.run_sysadmin_command).pack(fill="x", pady=5)
        
        ttk.Label(left, text="Target IP / Domain (Optional):").pack(anchor="w")
        self.tool_target = tk.StringVar(value="google.com")
        ttk.Entry(left, textvariable=self.tool_target).pack(fill="x", pady=4)
        quick_diag = ttk.Frame(left); quick_diag.pack(fill="x", pady=(2,5))
        ttk.Button(quick_diag, text="Trace Route", command=self.run_traceroute).pack(side="left", fill="x", expand=True, padx=(0,3))
        ttk.Button(quick_diag, text="NSLookup", command=self.run_nslookup).pack(side="left", fill="x", expand=True, padx=(3,0))

        ttk.Separator(left).pack(fill="x", pady=10)
        ttk.Button(left, text="Save output to file…", command=self.save_tool_output).pack(fill="x", pady=2)
        ttk.Button(left, text="Copy output",          command=self.copy_tool_output).pack(fill="x", pady=2)
        ttk.Button(left, text="Clear Output",         command=lambda: self.tool_output.delete("1.0","end")).pack(fill="x", pady=2)

        right = ttk.Frame(self.tab_sysadmin, style="Card.TFrame", padding=10)
        right.pack(side="left", fill="both", expand=True)
        ttk.Label(right, text="COMMAND OUTPUT", style="Card.TLabel").pack(anchor="w")
        self.tool_output = tk.Text(right, bg="#0b1728", fg="#dbeafe", insertbackground="white", font=("Consolas", 10), relief="flat", padx=10, pady=10)
        self.tool_output.pack(fill="both", expand=True, pady=(5,0))
        t_scroll = ttk.Scrollbar(right, orient="vertical", command=self.tool_output.yview)
        self.tool_output.configure(yscrollcommand=t_scroll.set)
        t_scroll.pack(side="right", fill="y")
        self._bind_copy_menu(self.tool_output)
        
        self._update_command_list()

    def _update_command_list(self, event=None):
        platform = self.platform_var.get()
        commands = COMMAND_DB.get(platform, [])
        self.cmd_listbox.delete(0, tk.END)
        for cmd, desc in commands:
            self.cmd_listbox.insert(tk.END, cmd)
        self.cmd_desc_lbl.config(text="Select a command to see description.")

    def _on_command_select(self, event):
        sel = self.cmd_listbox.curselection()
        if not sel: return
        idx = sel[0]
        platform = self.platform_var.get()
        commands = COMMAND_DB.get(platform, [])
        if idx < len(commands):
            cmd, desc = commands[idx]
            self.cmd_desc_lbl.config(text=desc)

    def open_remote_desktop(self):
        host = self.ssh_ip.get().strip()
        if not host or not valid_target(host):
            messagebox.showwarning("Remote Desktop", "Enter a valid Windows Server IP address or hostname first.")
            return
        try:
            open_rdp(host)
            self.log(f"Launching Remote Desktop to {host}. Authenticate in the Windows Remote Desktop client.", "good")
        except Exception as exc:
            messagebox.showerror("Remote Desktop", f"Could not start mstsc.exe: {exc}")

    def test_ssh_connection(self):
        host=self.ssh_ip.get().strip(); user=self.ssh_user.get().strip(); password=self.ssh_pass.get()
        if not host or not valid_target(host) or not user:
            messagebox.showwarning("SSH", "Enter a valid target and username."); return
        platform_name=self.platform_var.get()
        def work():
            code,out,err=run_ssh(host,user,password,"$PSVersionTable.PSVersion.ToString()" if platform_name.startswith(("Windows", "Hyper-V")) else "uname -a",platform_name,False,30)
            self.events.put(("tool_output","ssh_test",(out or err or f"SSH connected (exit {code}).")))
            return f"SSH test completed (exit {code})."
        self.tool_output.delete("1.0","end")
        self.async_run(f"Test SSH to {host}",work)

    def run_sysadmin_command(self):
        sel=self.cmd_listbox.curselection()
        if not sel:
            messagebox.showinfo("No Selection","Please select a command from the list."); return
        platform_name=self.platform_var.get(); commands=COMMAND_DB.get(platform_name,[]); idx=sel[0]
        if idx>=len(commands): return
        cmd_text=commands[idx][0]
        # Full-screen terminal programs cannot be rendered correctly in the output pane.
        if cmd_text.strip() == "esxtop" or cmd_text.strip().startswith("ncdu "):
            self.tool_output.delete("1.0","end")
            self.tool_output.insert("end", "This command is interactive and requires a real SSH terminal.\n")
            self.tool_output.insert("end", f"Run it from an SSH terminal: {cmd_text}\n")
            self.tool_output.insert("end", "The Network Doctor output pane is designed for non-interactive diagnostic commands.\n")
            return
        target=self.tool_target.get().strip()
        if target:
            cmd_text=cmd_text.replace("google.com",target).replace("192.168.1.1",target).replace("domain.local",target)
        remote_ip=self.ssh_ip.get().strip(); username=self.ssh_user.get().strip(); password=self.ssh_pass.get(); use_sudo=self.use_sudo.get()
        self.tool_output.delete("1.0","end")
        self.log_tool(f"--- Running: {cmd_text} ---")
        def work():
            if remote_ip:
                if not valid_target(remote_ip): raise RuntimeError("Enter a valid remote IP address or hostname.")
                if not username: raise RuntimeError("Enter the remote username.")
                code,out,err=run_ssh(remote_ip,username,password,cmd_text,platform_name,use_sudo,90)
                combined=out + (("\nSTDERR:\n"+err) if err else "")
                self.events.put(("tool_output","remote",combined or f"Command completed (exit {code})."))
                return f"Remote command completed (exit {code})."
            if platform_name.startswith(("Windows", "Hyper-V")):
                ps_cmd = cmd_text.startswith(("Get-","Test-","Resolve-","Clear-","Set-","Restart-","Enable-","Disable-","Register-","Unregister-","Measure-","New-","Remove-","Start-","Stop-","Format-","Select-","Where-","Sort-","Group-","Compare-","Export-","Import-","ConvertTo-","dcdiag","nltest","gpupdate","gpresult","repadmin"))
                code,out = powershell_run(cmd_text,35) if ps_cmd else command(cmd_text,35)
            else:
                raise RuntimeError("Linux, VMware and Proxmox commands require a remote SSH target. Enter the server IP and credentials above.")
            self.events.put(("tool_output","tools",out or f"Command completed (exit {code})."))
            return f"Command completed (exit {code})."
        self.async_run(f"Running {cmd_text}",work)

    def _build_watchdog(self):
        top = ttk.Frame(self.tab_watchdog, style="Card.TFrame", padding=10); top.pack(fill="x", pady=(0,10))
        ttk.Label(top, text="AUTOMATIC HEALTH CHECKS", style="Card.TLabel").pack(anchor="w")

        ctrl = ttk.Frame(top); ctrl.pack(fill="x", pady=6)
        ttk.Label(ctrl, text="Interval (seconds):").pack(side="left")
        self.wd_interval_var = tk.StringVar(value=str(self.watchdog_interval))
        ttk.Entry(ctrl, textvariable=self.wd_interval_var, width=8).pack(side="left", padx=6)
        ttk.Button(ctrl, text="Start watchdog", command=self.start_watchdog).pack(side="left", padx=(10,4))
        ttk.Button(ctrl, text="Stop watchdog",  command=self.stop_watchdog).pack(side="left")
        self.wd_state_lbl = tk.Label(ctrl, text="Stopped", fg="#b91c1c", font=("Segoe UI", 10, "bold"))
        self.wd_state_lbl.pack(side="left", padx=15)

        log_path_frame = ttk.Frame(top); log_path_frame.pack(fill="x", pady=4)
        ttk.Label(log_path_frame, text="Log file:").pack(side="left")
        self.wd_log_var = tk.StringVar(value=str(self.watchdog_log_path))
        ttk.Entry(log_path_frame, textvariable=self.wd_log_var, width=70).pack(side="left", padx=6, fill="x", expand=True)
        ttk.Button(log_path_frame, text="Browse…", command=self.choose_watchdog_log).pack(side="left")

        result_frame = ttk.Frame(self.tab_watchdog, style="Card.TFrame", padding=10); result_frame.pack(fill="both", expand=True)
        ttk.Label(result_frame, text="WATCHDOG LOG", style="Card.TLabel").pack(anchor="w")
        self.wd_output = tk.Text(result_frame, bg="#0b1728", fg="#dbeafe", insertbackground="white",
                                 font=("Consolas", 9), relief="flat", padx=9, pady=8)
        self.wd_output.pack(fill="both", expand=True, pady=(6,0))
        self._bind_copy_menu(self.wd_output)

    def choose_watchdog_log(self):
        p = filedialog.asksaveasfilename(title="Watchdog log file", defaultextension=".csv",
                                         initialfile="NDUKS-watchdog.csv",
                                         filetypes=[("CSV","*.csv"),("All files","*.*")])
        if p:
            self.watchdog_log_path = Path(p); self.wd_log_var.set(p)

    def start_watchdog(self):
        self.is_running = True
        if self.watchdog_running: return
        try:
            interval = int(self.wd_interval_var.get())
            if interval < 30: raise ValueError("Interval must be at least 30 seconds.")
        except ValueError as e:
            messagebox.showwarning("Invalid interval", str(e)); return
        self.watchdog_interval = interval
        self.watchdog_running = True
        self.wd_state_lbl.config(text=f"Running (every {interval}s)", fg="#15803d")
        self.log(f"Watchdog started, interval {interval}s, log {self.watchdog_log_path}")
        if not self.watchdog_log_path.exists():
            try:
                self.watchdog_log_path.write_text("timestamp,adapter,ip,gateway,internet,dns_ok,latency_ms,verdict\n", encoding="utf-8")
            except Exception as e:
                self.log(f"Cannot write watchdog log: {e}", "bad")
        threading.Thread(target=self._watchdog_loop, daemon=True).start()

    def stop_watchdog(self):
        self.watchdog_running = False
        self.wd_state_lbl.config(text="Stopped", fg="#b91c1c")
        self.log("Watchdog stopped.")

    def _watchdog_loop(self):
        while self.watchdog_running and self.is_running:
            try:
                s = self.get_snapshot()
                verdict = "OK"
                if not s.get("Internet"): verdict = "NO-INTERNET"
                elif not s.get("DNSWorks"): verdict = "DNS-FAIL"
                elif s.get("LatencyMs") is None: verdict = "NO-LATENCY"
                elif s.get("LatencyMs") and s["LatencyMs"] > 300: verdict = "HIGH-LATENCY"
                line = f'{datetime.now().isoformat(timespec="seconds")},{s.get("Adapter","")},{s.get("IPv4","")},{s.get("Gateway","")},{s.get("Internet")},{s.get("DNSWorks")},{s.get("LatencyMs")},{verdict}'
                try:
                    with self.watchdog_log_path.open("a", encoding="utf-8") as f:
                        f.write(line + "\n")
                except Exception as e:
                    self.events.put(("log", "watchdog", f"Cannot append to log: {e}", "warn"))
                self.events.put(("watchdog_tick", "wd", (line, verdict)))
                if verdict != "OK": self.watchdog_failures += 1
                else: self.watchdog_failures = 0
            except Exception as e:
                self.events.put(("watchdog_tick", "wd", (f"error: {e}", "ERROR")))
            for _ in range(self.watchdog_interval):
                if not self.watchdog_running or not self.is_running: return
                time.sleep(1)

    def _watchdog_tick(self, payload):
        line, verdict = payload
        ts = datetime.now().strftime("%H:%M:%S")
        tag = "good" if verdict == "OK" else ("bad" if verdict in ("NO-INTERNET","DNS-FAIL","ERROR") else "warn")
        self.wd_output.insert("end", f"[{ts}] {verdict}  {line}\n", tag)
        self.wd_output.see("end")
        if verdict not in ("OK",):
            self.log(f"Watchdog alert: {verdict}", "bad" if verdict in ("NO-INTERNET","DNS-FAIL","ERROR") else "warn")
            if self.watchdog_failures >= 2:
                messagebox.showwarning("Network alert", f"Watchdog detected a problem: {verdict}\n\nSee Watchdog tab and log file:\n{self.watchdog_log_path}")

    def log(self,msg,tag=None):
        self.logbox.insert("end",f"[{datetime.now():%H:%M:%S}] {msg}\n",tag or ())
        self.logbox.see("end")

    def log_tool(self, msg):
        self.tool_output.insert("end", f"{msg}\n")
        self.tool_output.see("end")

    def add_finding(self,status,finding,advice):
        tag={"ISSUE":"bad","CHECK":"warn","OK":"good"}.get(status,"")
        self.findings.insert("", "end",values=(status,finding,advice),tags=(tag,))

    def async_run(self,label,fn):
        if self.busy:
            messagebox.showinfo("Busy","Please wait for the current operation to finish."); return
        self.busy=True; self.status.set(f"Working: {label}"); self.log(f"START: {label}")
        def worker():
            try: self.events.put(("done",label,fn()))
            except Exception as e: self.events.put(("error",label,str(e)))
        threading.Thread(target=worker,daemon=True).start()

    def _poll(self):
        try:
            for _ in range(120):
                event = self.events.get_nowait()
                kind = event[0]
                if kind == "done":
                    _, label, payload = event
                    self.log(f"Completed: {label}", "good"); self.status.set("Ready"); self.busy = False
                elif kind == "error":
                    _, label, payload = event
                    self.log(f"{label}: {payload}", "bad"); self.status.set("Operation failed"); self.busy = False
                    messagebox.showerror(label, payload)
                elif kind == "snapshot":     self._show_snapshot(event[2])
                elif kind == "finding":      self.add_finding(*event[2])
                elif kind == "report":       self._save_report(event[2])
                elif kind == "graph_update": self._draw_graph(event[2])
                elif kind == "tp_update":    self._draw_throughput(event[2])
                elif kind == "ping_result":  self._show_ping_result(event[2])
                elif kind == "topo_update":  self._show_topology(event[2])
                elif kind == "wifi_data":    self._show_wifi(event[2])
                elif kind == "watchdog_tick":self._watchdog_tick(event[2])
                elif kind == "log":          self.log(event[2], event[3] if len(event) > 3 else None)
                elif kind == "tool_output":  self.log_tool(event[2])
                elif kind == "adapters":     self._set_adapters(event[2])
                elif kind == "clear_findings": self.findings.delete(*self.findings.get_children())
                elif kind == "speed_result": self._show_speed_result(event[2])
        except queue.Empty: pass
        self.after(150, self._poll)

    def _bind_copy_menu(self, widget):
        m = tk.Menu(self, tearoff=0)
        m.add_command(label="Copy selection", command=lambda: self._copy_sel(widget))
        m.add_command(label="Copy all",       command=lambda: self._copy_all(widget))
        m.add_separator()
        m.add_command(label="Select all",     command=lambda: (widget.tag_add("sel","1.0","end") or "break"))
        def popup(e): m.tk_popup(e.x_root, e.y_root)
        widget.bind("<Button-3>", popup)

    def _copy_sel(self, w):
        try: txt = w.get("sel.first", "sel.last")
        except tk.TclError: return
        self.clipboard_clear(); self.clipboard_append(txt)

    def _copy_all(self, w):
        txt = w.get("1.0", "end"); self.clipboard_clear(); self.clipboard_append(txt)

    def copy_tool_output(self):
        self.clipboard_clear(); self.clipboard_append(self.tool_output.get("1.0","end"))

    def save_tool_output(self):
        p = filedialog.asksaveasfilename(defaultextension=".txt", initialfile=f"NDUKS-tools-{datetime.now():%Y%m%d-%H%M%S}.txt")
        if not p: return
        Path(p).write_text(self.tool_output.get("1.0","end"), encoding="utf-8")
        self.log(f"Saved tool output to {p}", "good")

    def run_speed_test(self):
        if self.speed_testing: return
        if not messagebox.askyesno("Speed Test", "Run an internet speed test using Google Search's Measurement Lab (M-Lab) NDT test?\n\nThe test transfers data for about 20 seconds. M-Lab publishes test measurements, including your public IP address, in its open dataset. It does not collect your browsing history."): return
        self.speed_testing = True
        self.metrics["download"].set("Testing..."); self.metrics["upload"].set("Testing...")
        self.log("Starting internet speed test...")
        def worker():
            try:
                # _measure_speeds() returns (download, upload, upload_error).
                # Preserve all three values: dropping the third value caused
                # "too many values to unpack (expected 2, got 3)".
                measurement = self._measure_speeds()
                self.events.put(("speed_result", "speed", measurement))
            except Exception as e:
                self.events.put(("speed_result", "speed", ("error", str(e))))
        threading.Thread(target=worker, daemon=True).start()

    def _measure_speeds(self):
        """Run the same M-Lab NDT7 measurement technology used by Google Search.

        M-Lab requires discovery through its Locate v2 API and WebSocket subprotocol.
        Its public dataset includes measurement metadata (including the public IP),
        so run_speed_test obtains user consent before this function is called.
        """
        if websocket is None:
            raise RuntimeError(
                "The Google/M-Lab speed-test component is not installed.\n"
                "Run: py -3 -m pip install websocket-client"
            )

        locate_req = urllib.request.Request(
            "https://locate.measurementlab.net/v2/nearest/ndt/ndt7",
            headers={
                "User-Agent": "NDUKS-Network-Doctor/5.1",
                "Accept": "application/json",
                "Cache-Control": "no-cache",
            },
        )
        try:
            with urllib.request.urlopen(locate_req, timeout=15) as response:
                if response.status != 200:
                    raise RuntimeError(f"M-Lab server discovery returned HTTP {response.status}.")
                locate_data = json.loads(response.read().decode("utf-8"))
        except Exception as exc:
            raise RuntimeError(f"Google/M-Lab server discovery failed: {exc}") from exc

        servers = locate_data.get("results") or locate_data.get("result") or []
        if not servers:
            raise RuntimeError(
                "M-Lab did not return an available NDT7 test server. "
                "Try again in a minute or open https://speed.measurementlab.net."
            )
        server = servers[0]
        urls = server.get("urls") or {}
        down_url = next((v for k, v in urls.items() if "download" in k.lower()), None)
        up_url = next((v for k, v in urls.items() if "upload" in k.lower()), None)
        if not down_url or not up_url:
            raise RuntimeError("M-Lab discovery response did not contain both NDT7 test URLs.")

        protocol = "net.measurementlab.ndt.v7"
        user_agent = "NDUKS-Network-Doctor/5.1 (NDT7 client)"

        def run_download(url):
            ws = None
            received = 0
            app_bytes = 0
            app_elapsed = 0
            started = time.perf_counter()
            try:
                ws = websocket.create_connection(
                    url, timeout=12, subprotocols=[protocol],
                    header=[f"User-Agent: {user_agent}"],
                    enable_multithread=True, max_size=16 * 1024 * 1024,
                )
                deadline = time.perf_counter() + 13.5
                while time.perf_counter() < deadline:
                    try:
                        frame = ws.recv()
                    except websocket.WebSocketTimeoutException:
                        continue
                    except websocket.WebSocketConnectionClosedException:
                        break
                    if isinstance(frame, bytes):
                        received += len(frame)
                    elif isinstance(frame, str):
                        try:
                            msg = json.loads(frame)
                            info = msg.get("AppInfo") or {}
                            app_bytes = max(app_bytes, int(info.get("NumBytes") or 0))
                            app_elapsed = max(app_elapsed, int(info.get("ElapsedTime") or 0))
                        except (ValueError, TypeError, AttributeError):
                            pass
                elapsed = max(time.perf_counter() - started, 0.001)
            finally:
                if ws is not None:
                    try: ws.close()
                    except Exception: pass
            amount = app_bytes if app_bytes > 0 else received
            if amount <= 0:
                raise RuntimeError("M-Lab download test transferred no data.")
            if app_bytes > 0 and app_elapsed > 0:
                elapsed = app_elapsed / 1_000_000
            return round((amount * 8) / max(elapsed, 0.001) / 1_000_000, 2)

        def run_upload(url):
            ws = None
            sent = 0
            started = time.perf_counter()
            payload = os.urandom(16 * 1024)
            stop_reader = threading.Event()
            server_bytes = [0]
            reader_errors = []
            try:
                ws = websocket.create_connection(
                    url, timeout=12, subprotocols=[protocol],
                    header=[f"User-Agent: {user_agent}"],
                    enable_multithread=True, max_size=16 * 1024 * 1024,
                )
                ws.settimeout(1.0)

                def drain_server_messages():
                    while not stop_reader.is_set():
                        try:
                            incoming = ws.recv()
                            if isinstance(incoming, str):
                                try:
                                    msg = json.loads(incoming)
                                    info = msg.get("AppInfo") or {}
                                    if info.get("NumBytes"):
                                        server_bytes[0] = max(server_bytes[0], int(info["NumBytes"]))
                                except (ValueError, TypeError, AttributeError):
                                    pass
                        except websocket.WebSocketTimeoutException:
                            continue
                        except websocket.WebSocketConnectionClosedException:
                            break
                        except Exception as exc:
                            reader_errors.append(str(exc))
                            break

                reader = threading.Thread(target=drain_server_messages, daemon=True)
                reader.start()
                deadline = started + 13.0
                while time.perf_counter() < deadline and reader.is_alive():
                    try:
                        ws.send(payload, opcode=websocket.ABNF.OPCODE_BINARY)
                        sent += len(payload)
                    except websocket.WebSocketConnectionClosedException:
                        break
                elapsed = max(time.perf_counter() - started, 0.001)
                stop_reader.set()
                try: ws.close()
                except Exception: pass
                reader.join(timeout=1.5)
            finally:
                if ws is not None:
                    try: ws.close()
                    except Exception: pass
            sent = max(sent, server_bytes[0])
            if sent <= 0:
                detail = f" Details: {reader_errors[0]}" if reader_errors else ""
                raise RuntimeError("M-Lab upload test transferred no data." + detail)
            return round((sent * 8) / max(elapsed, 0.001) / 1_000_000, 2)

        try:
            dl = run_download(down_url)
        except Exception as exc:
            raise RuntimeError(f"Google/M-Lab download test failed: {exc}") from exc
        try:
            ul = run_upload(up_url)
        except Exception as exc:
            return dl, None, f"Google/M-Lab upload test failed: {exc}"
        return dl, ul, None

    def _show_speed_result(self, result):
        self.speed_testing = False
        if len(result) == 3:
            dl, ul, upload_error = result
            self.download_speed = dl
            self.metrics["download"].set(f"{dl:.2f} Mbps")
            if ul is None:
                self.upload_speed = 0.0
                self.metrics["upload"].set("Failed")
                self.log(f"Download test complete — {dl:.2f} Mbps", "good")
                self.log(f"Upload test error: {upload_error}", "bad")
                messagebox.showwarning(
                    "Partial Speed Test",
                    f"Download: {dl:.2f} Mbps\\nUpload: Failed\\n\\n{upload_error}"
                )
                return
            self.upload_speed = ul
            self.metrics["upload"].set(f"{ul:.2f} Mbps")
            self.log(
                f"Speed test complete — Down: {dl:.2f} Mbps, Up: {ul:.2f} Mbps",
                "good"
            )
            return

        if result[0] == "error":
            self.metrics["download"].set("Failed")
            self.metrics["upload"].set("Failed")
            self.log(f"Speed test error: {result[1]}", "bad")
            messagebox.showerror("Speed Test Failed", result[1])
            return

        dl, ul = result
        self.download_speed = dl
        self.upload_speed = ul
        self.metrics["download"].set(f"{dl:.2f} Mbps")
        self.metrics["upload"].set(f"{ul:.2f} Mbps")
        self.log(
            f"Speed test complete — Down: {dl:.2f} Mbps, Up: {ul:.2f} Mbps",
            "good"
        )

    def run_traceroute(self):
        target=self.tool_target.get().strip()
        if not valid_target(target):
            messagebox.showwarning("Trace Route","Enter a valid IP address or domain name."); return
        self.tool_output.delete("1.0","end")
        def work():
            code,out=run_trace(target)
            self.events.put(("tool_output","trace",out or f"Trace route completed (exit {code})."))
            return f"Trace route completed (exit {code})." 
        self.async_run(f"Trace route to {target}",work)

    def run_nslookup(self):
        target=self.tool_target.get().strip()
        if not valid_target(target):
            messagebox.showwarning("NSLookup","Enter a valid IP address or domain name."); return
        self.tool_output.delete("1.0","end")
        def work():
            code,out=run_nslookup(target)
            self.events.put(("tool_output","nslookup",out or f"NSLookup completed (exit {code})."))
            return f"NSLookup completed (exit {code})."
        self.async_run(f"NSLookup {target}",work)

    def run_traceroute_geo(self):
        target = self.tool_target.get().strip()
        if not valid_target(target): return
        self.tool_output.delete("1.0","end"); self.log_tool(f"--- Traceroute to {target} (with geolocation) ---")
        def work():
            code, out = command(["tracert.exe","-d","-h","25","-w","1000",target], 40)
            hops = []
            for line in out.splitlines():
                m = re.match(r"\s*(\d+)\s+(?:(<\d+)\s*ms\s+)?(?:(\d+)\s*ms\s+)?(?:(\d+)\s*ms\s+)?([0-9.]+)", line)
                if m: hops.append(m.group(5))
            geo = geolocate_ips(hops)
            lines = [out, "", "--- Geolocation ---"]
            for ip in hops:
                g = geo.get(ip)
                if g: lines.append(f"{ip}  ->  {g.get('city','?')}, {g.get('country','?')}  ({g.get('lat')},{g.get('lon')})")
                else: lines.append(f"{ip}  ->  private / no data")
            return code, "\n".join(lines)
        self.async_run(f"Traceroute+geo to {target}", work)

    def benchmark_dns(self):
        resolvers = {"System": None, "Cloudflare": "1.1.1.1", "Google": "8.8.8.8", "Quad9": "9.9.9.9", "OpenDNS": "208.67.222.222"}
        test_hosts = ["example.com", "microsoft.com", "cloudflare.com"]
        self.tool_output.delete("1.0","end"); self.log_tool("--- DNS Benchmark ---")
        
        def work():
            results = {}
            
            # Helper function to test one resolver
            def test_resolver(name, server):
                samples = []; errors = 0
                for host in test_hosts:
                    t0 = time.perf_counter()
                    try:
                        code, out = powershell_run(f"Resolve-DnsName -Name {host} " + (f"-Server {server} " if server else "") + "-ErrorAction Stop | Out-Null", 3)
                        if code: 
                            errors += 1
                            continue
                        samples.append((time.perf_counter() - t0) * 1000)
                    except Exception: 
                        errors += 1
                avg = sum(samples) / len(samples) if samples else None
                return name, {"avg_ms": avg, "samples": len(samples), "errors": errors}

            # Run all tests in parallel to prevent one slow server from blocking others
            with ThreadPoolExecutor(max_workers=5) as pool:
                futures = [pool.submit(test_resolver, name, server) for name, server in resolvers.items()]
                for future in as_completed(futures):
                    name, res = future.result()
                    results[name] = res

            lines = [f"{'Resolver':<12} {'Avg ms':>8} {'Samples':>8} {'Errors':>8}"]
            ranked = sorted(results.items(), key=lambda kv: kv[1]["avg_ms"] if kv[1]["avg_ms"] is not None else 1e9)
            for name, r in ranked:
                avg_s = f'{r["avg_ms"]:.1f}' if r["avg_ms"] is not None else "FAIL"
                lines.append(f'{name:<12} {avg_s:>8} {r["samples"]:>8} {r["errors"]:>8}')
            lines.append(f"\nFastest: {ranked[0][0]}")
            return 0, "\n".join(lines)
            
        self.async_run("DNS benchmark", work)

    def check_dhcp(self):
        def run():
            code, output = command(["ipconfig.exe","/all"], 15)
            keys = ("DHCP Enabled", "DHCP Server", "Lease Obtained", "Lease Expires")
            details = [line.strip() for line in output.splitlines() if any(k.lower() in line.lower() for k in keys)]
            return code, "\n".join(details) if details else "No DHCP lease details found."
        self._tool_job("DHCP lease information", run)

    def check_event_logs(self):
        script = r"""
        $since = (Get-Date).AddHours(-24)
        Get-WinEvent -FilterHashtable @{LogName='System'; StartTime=$since; Level=1,2,3} -ErrorAction SilentlyContinue |
          Where-Object { $_.ProviderName -match 'Net|Tcp|Dhcp|Dns|NDIS|WLAN' } |
          Select-Object -First 15 TimeCreated,ProviderName,LevelDisplayName,Message |
          Format-List | Out-String
        """
        def run(): return powershell_run(script, 20)
        self._tool_job("Windows network event log scan", run)

    def ipv6_diagnostics(self):
        script = r"""
        $cfg = Get-NetIPConfiguration | Where-Object {$_.NetAdapter.Status -eq 'Up'}
        $out = "Interfaces:`n"
        foreach ($c in $cfg) {
          $out += ("- " + $c.InterfaceAlias + " [" + $c.NetAdapter.Status + "]`n")
          foreach ($a in $c.IPv6Address) { $out += ("    " + $a.IPAddress + "/" + $a.PrefixLength + "`n") }
        }
        $out
        """
        self._tool_job("IPv6 diagnostics", lambda: powershell_run(script, 15))

    def firewall_status(self):
        script = "Get-NetFirewallProfile | Select-Object Name,Enabled,DefaultInboundAction,DefaultOutboundAction | Format-Table -AutoSize | Out-String"
        self._tool_job("Firewall status", lambda: powershell_run(script, 15))

    def view_hosts_file(self):
        path = Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "drivers" / "etc" / "hosts"
        try: content = path.read_text(encoding="utf-8", errors="replace")
        except Exception as e: messagebox.showerror("hosts file", f"Cannot read {path}: {e}"); return
        active = [ln for ln in content.splitlines() if ln.strip() and not ln.strip().startswith("#")]
        win = tk.Toplevel(self); win.title("Hosts file viewer"); win.geometry("820x600")
        tk.Label(win, text=f"{path}\n{len(active)} active entries", fg="#334155", font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=10, pady=(10,0))
        txt = tk.Text(win, bg="#0b1728", fg="#dbeafe", font=("Consolas", 10), wrap="none")
        txt.pack(fill="both", expand=True, padx=10, pady=10); txt.insert("1.0", content)

    def view_system_proxy(self):
        def worker():
            try:
                out_lines = []
                _, w = powershell_run("netsh winhttp show proxy", 10)
                out_lines.append("=== WinHTTP proxy ===\n" + w)
                _, ps = powershell_run("Get-ItemProperty 'HKCU:\\Software\\Microsoft\\Windows\\CurrentVersion\\Internet Settings' | Select-Object ProxyEnable,ProxyServer,AutoConfigURL | Format-List | Out-String", 10)
                out_lines.append("\n=== User IE / WinINET proxy ===\n" + ps)
                self.events.put(("tool_output", "proxy", "\n".join(out_lines)))
            except Exception as e: self.events.put(("log","proxy", f"Proxy query failed: {e}", "bad"))
        threading.Thread(target=worker, daemon=True).start()

    def view_tcp_connections(self):
        self.tool_output.delete("1.0","end"); self.log_tool("--- TCP connections ---")
        script = "Get-NetTCPConnection -ErrorAction SilentlyContinue | Sort-Object State | Select-Object LocalAddress,LocalPort,RemoteAddress,RemotePort,State,@{n='Process';e={(Get-Process -Id $_.OwningProcess -ErrorAction SilentlyContinue).ProcessName}} | Format-Table -AutoSize | Out-String -Width 200"
        def work(): return powershell_run(script, 20)
        self._tool_job("TCP connections", work)

    def show_adapter_details(self):
        name = self.adapter.get()
        if not name: return
        escaped = name.replace("'", "''")
        script = f"""
        $a = Get-NetAdapter -Name '{escaped}' -ErrorAction Stop
        $ip = Get-NetIPConfiguration -InterfaceAlias '{escaped}' -ErrorAction SilentlyContinue
        [pscustomobject]@{{ Name=$a.Name; Description=$a.InterfaceDescription; Status=$a.Status; MacAddress=$a.MacAddress; LinkSpeed=$a.LinkSpeed; MtuSize=$a.MtuSize; DriverVersion=$a.DriverVersion; DriverDate=$a.DriverDate; IPv4=(($ip.IPv4Address.IPAddress) -join ', '); IPv6=(($ip.IPv6Address.IPAddress) -join ', '); Gateway=(($ip.IPv4DefaultGateway.NextHop) -join ', '); DNS=(($ip.DNSServer.ServerAddresses) -join ', ') }} | ConvertTo-Json -Compress
        """
        def work():
            data = powershell_json(script)
            return "\n".join([f"{k}: {v}" for k, v in data.items()])
        self.tool_output.delete("1.0","end"); self.log_tool(f"--- Adapter details: {name} ---")
        def wrapped():
            text = work(); self.events.put(("tool_output","adapter", text)); return "adapter details ready"
        self.async_run("Adapter details", wrapped)

    def export_report(self):
        self.log_tool("Generating HTML Report... Please wait.")
        def work():
            s = self.get_snapshot()
            _, ip = command(["ipconfig.exe","/all"])
            _, adapters = powershell_run("Get-NetAdapter | Format-Table -AutoSize | Out-String")
            _, fw = powershell_run("Get-NetFirewallProfile | Select-Object Name,Enabled | Format-Table -AutoSize | Out-String")
            safe_snapshot = html_lib.escape(json.dumps(s, indent=2, ensure_ascii=False))
            safe_adapters = html_lib.escape(adapters); safe_ip = html_lib.escape(ip); safe_fw = html_lib.escape(fw)
            safe_computer = html_lib.escape(platform.node()); safe_os = html_lib.escape(platform.platform())
            safe_dl = html_lib.escape(self.metrics["download"].get()); safe_ul = html_lib.escape(self.metrics["upload"].get())
            safe_vpn = html_lib.escape(self.strip_vars["vpn"].get()); safe_ipv6 = html_lib.escape(self.strip_vars["ipv6"].get())
            safe_firewall = html_lib.escape(self.strip_vars["firewall"].get())
            html = f"""<!doctype html><html lang="en"><head><title>NDUKS TECH Network Report v5.1</title><style>body {{ font-family: 'Segoe UI', Arial, sans-serif; background-color: #f4f7f6; padding: 20px; }} .container {{ max-width: 900px; margin: auto; background: white; padding: 30px; border-radius: 10px; box-shadow: 0 4px 8px rgba(0,0,0,0.1); }} h1 {{ color: #102a43; border-bottom: 2px solid #7dd3fc; padding-bottom: 10px; }} h2 {{ color: #334155; margin-top: 30px; border-bottom: 1px solid #e2e8f0; padding-bottom: 5px; }} .meta {{ color: #64748b; font-size: 0.9em; margin-bottom: 20px; }} pre {{ background: #0b1728; color: #dbeafe; padding: 15px; border-radius: 5px; overflow-x: auto; font-family: Consolas, monospace; font-size: 0.9em; }} .footer {{ margin-top: 40px; text-align: center; color: #94a3b8; font-size: 0.8em; }}</style></head><body><div class="container"><h1>NDUKS TECH Network Doctor Report v5.1</h1><div class="meta"><strong>Generated:</strong> {datetime.now().isoformat(timespec='seconds')}<br><strong>Computer:</strong> {safe_computer}<br><strong>OS:</strong> {safe_os}<br><strong>Admin Privileges:</strong> {is_admin()}<br></div><p><strong>Privacy:</strong> This report may contain internal IP addresses, adapter names and network configuration. Review it before sharing.</p><h2>System Snapshot</h2><pre>{safe_snapshot}</pre><h2>Status Strip</h2><pre>VPN/Proxy: {safe_vpn}\nIPv6:      {safe_ipv6}\nFirewall:  {safe_firewall}</pre><h2>Last Speed Test</h2><pre>Download: {safe_dl}\nUpload:   {safe_ul}</pre><h2>Adapters</h2><pre>{safe_adapters}</pre><h2>Firewall Profiles</h2><pre>{safe_fw}</pre><h2>IP Configuration</h2><pre>{safe_ip}</pre><div class="footer">Generated by NDUKS TECH Network Doctor v5.1</div></div></body></html>"""
            return html
        def wrapped(): self.events.put(("report","report", work())); return "Report prepared"
        self.async_run("Prepare HTML report", wrapped)

    def _save_report(self, report):
        path = filedialog.asksaveasfilename(title="Save HTML Report", initialfile=f"NDUKS-Report-{datetime.now():%Y%m%d-%H%M%S}.html", defaultextension=".html", filetypes=[("HTML Report","*.html")])
        if not path: return
        Path(path).write_text(report, encoding="utf-8"); self.log_tool(f"Report saved to:\n{path}")
        messagebox.showinfo("Saved", f"HTML Report saved to:\n{path}")

    def scan_network(self):
        self.is_running = True
        self.topo_status.config(text="Scanning all subnets...")
        self.log("Starting subnet-aware network topology scan (all NICs)...")
        self.topo_canvas.delete("all"); self.dev_tree.delete(*self.dev_tree.get_children())
        
        def worker():
            try:
                ps_script = r"""
                $result = @()
                Get-NetIPAddress -AddressFamily IPv4 | Where-Object { $_.IPAddress -notlike '127.*' -and $_.IPAddress -notlike '169.254.*' } | ForEach-Object {
                    $adapter = Get-NetAdapter -InterfaceIndex $_.InterfaceIndex -ErrorAction SilentlyContinue
                    $gw = (Get-NetIPConfiguration -InterfaceIndex $_.InterfaceIndex -ErrorAction SilentlyContinue).IPv4DefaultGateway.NextHop
                    if ($adapter) {
                        $result += [pscustomobject]@{
                            IP = $_.IPAddress
                            PrefixLength = $_.PrefixLength
                            Gateway = if ($gw) { $gw } else { "" }
                            AdapterName = $adapter.InterfaceDescription
                        }
                    }
                }
                $result | ConvertTo-Json -Compress
                """
                code, out = powershell_run(ps_script, 10)
                if code != 0 or not out.strip():
                    raise RuntimeError("Failed to retrieve IP configuration from system.")
                
                data = json.loads(out)
                if isinstance(data, dict): data = [data]
                
                if not data:
                    raise RuntimeError("No valid IPv4 addresses found on any NIC.")

                local_nets = []
                for item in data:
                    try:
                        ip_str = item["IP"]
                        prefix = int(item["PrefixLength"])
                        net = ipaddress.ip_interface(f"{ip_str}/{prefix}").network
                        if net.num_addresses <= 256:
                            if net not in [n[0] for n in local_nets]:
                                local_nets.append((net, ip_str, item["Gateway"]))
                    except Exception:
                        pass

                if not local_nets:
                    raise RuntimeError("No subnets small enough to scan were found.")

                all_devices = {}
                
                for net, l_ip, gw_ip in local_nets:
                    if not self.is_running: return
                    self.events.put(("log", "scan", f"Scanning subnet {net}...", None))
                    
                    candidates = [str(ip) for ip in net.hosts() if str(ip) != l_ip]
                    def probe(ip):
                        if not self.is_running: return
                        try:
                            subprocess.run(["ping.exe","-n","1","-w","250",ip], shell=False, capture_output=True, timeout=1.2, creationflags=getattr(subprocess,"CREATE_NO_WINDOW",0))
                        except Exception: pass
                    
                    with ThreadPoolExecutor(max_workers=96) as pool:
                        list(pool.map(probe, candidates))
                    
                    if not self.is_running: return

                _, arp_out = command(["arp.exe","-a"], 15)
                for line in arp_out.splitlines():
                    m = re.search(r"(\d+\.\d+\.\d+\.\d+)\s+([0-9a-fA-F-]{17})\s+(dynamic|static)", line, re.I)
                    if m:
                        ip, mac, dtype = m.groups()
                        try:
                            if not ipaddress.ip_address(ip).is_loopback and not ipaddress.ip_address(ip).is_link_local:
                                all_devices[ip] = {"ip": ip, "mac": mac, "type": dtype, "name": "Unknown"}
                        except ValueError: pass

                devices = list(all_devices.values())
                
                def resolve(dev):
                    try: dev["name"] = socket.gethostbyaddr(dev["ip"])[0]
                    except Exception: pass
                    dev["os"] = fingerprint_os(dev["ip"])
                with ThreadPoolExecutor(max_workers=32) as pool: list(pool.map(resolve, devices))
                
                primary_gw = "Unknown"
                for net, l_ip, gw_ip in local_nets:
                    if gw_ip:
                        primary_gw = gw_ip
                        break

                devices.sort(key=lambda d: ipaddress.ip_address(d["ip"]))
                self.events.put(("topo_update","ok",{"local_ip": local_nets[0][1] if local_nets else "", "gateway_ip": primary_gw, "network": f"{len(local_nets)} subnet(s)", "devices":devices}))
            except Exception as e: self.events.put(("topo_update","err", str(e)))
        
        threading.Thread(target=worker, daemon=True).start()

    def _show_topology(self, payload):
        if isinstance(payload, str): self.topo_status.config(text=f"Scan failed: {payload}"); return
        local_ip = payload["local_ip"]; gateway_ip = payload["gateway_ip"]; devices = payload["devices"]
        self.topo_status.config(text=f"Networks {payload.get('network','unknown')} — {len(devices)} devices.")
        self.topo_canvas.delete("all")
        n = len(devices); R = max(200, n * 15); cx = R + 100; cy = R + 100
        gw_x, gw_y = cx, cy; pc_x, pc_y = cx - R//2, cy + R//2
        self.topo_canvas.create_oval(gw_x-40, gw_y-40, gw_x+40, gw_y+40, fill="#f59e0b", outline="")
        self.topo_canvas.create_text(gw_x, gw_y, text="Router/Gateway", fill="white", font=("Segoe UI", 9, "bold"))
        self.topo_canvas.create_text(gw_x, gw_y+55, text=gateway_ip, fill="#cbd5e1", font=("Consolas", 9))
        self.topo_canvas.create_oval(pc_x-40, pc_y-40, pc_x+40, pc_y+40, fill="#3b82f6", outline="")
        self.topo_canvas.create_text(pc_x, pc_y, text="This PC", fill="white", font=("Segoe UI", 9, "bold"))
        self.topo_canvas.create_text(pc_x, pc_y+55, text=local_ip, fill="#cbd5e1", font=("Consolas", 9))
        self.topo_canvas.create_line(pc_x, pc_y-40, gw_x-20, gw_y+30, width=3, fill="#475569")
        step = (2 * math.pi) / max(n, 1)
        for i, dev in enumerate(devices):
            if dev["ip"] in (local_ip, gateway_ip): continue
            angle = i * step; dx = R * math.cos(angle); dy = R * math.sin(angle); dev_x, dev_y = gw_x + dx, gw_y + dy
            self.topo_canvas.create_oval(dev_x-25, dev_y-25, dev_x+25, dev_y+25, fill="#10b981", outline="")
            self.topo_canvas.create_text(dev_x, dev_y, text=dev["ip"], fill="white", font=("Segoe UI", 8, "bold"))
            self.topo_canvas.create_text(dev_x, dev_y+36, text=dev.get("os","Unknown"), fill="#cbd5e1", font=("Segoe UI", 7))
            self.topo_canvas.create_line(gw_x+dx//3, gw_y+dy//3, dev_x, dev_y, width=2, fill="#334155", dash=(2,2))
            self.dev_tree.insert("", "end", values=("Device", dev["ip"], dev["mac"], dev["name"], dev.get("os","Unknown")))
        self.dev_tree.insert("", "end", values=("Gateway", gateway_ip, "N/A", "Network Router", "Network appliance / unknown"))
        self.dev_tree.insert("", "end", values=("Local PC", local_ip, "N/A", "This Computer", platform.platform()))
        self.topo_canvas.configure(scrollregion=self.topo_canvas.bbox("all"))
        self.log(f"Topology scan complete. Found {len(devices)} devices.", "good")

    def get_snapshot(self):
        res = {
            "Adapter": "", "Status": "", "IPv4": "", "PrefixLength": 24, "Gateway": "", 
            "DNS": "", "Internet": False, "Tcp443": False, "HttpsWorks": False, 
            "DNSWorks": False, "LatencyMs": None, "IPv6": "", "VpnAdapter": "", 
            "ProxyEnabled": False, "ProxyServer": "", "FirewallOn": 0, "FirewallTotal": 0,
            "AllIPs": []
        }
        
        try:
            ps_script = r"""
            $result = @()
            Get-NetIPAddress -AddressFamily IPv4 | Where-Object { $_.IPAddress -notlike '127.*' -and $_.IPAddress -notlike '169.254.*' } | ForEach-Object {
                $adapter = Get-NetAdapter -InterfaceIndex $_.InterfaceIndex -ErrorAction SilentlyContinue
                if ($adapter) {
                    $result += [pscustomobject]@{
                        Name = $adapter.InterfaceDescription
                        IP = $_.IPAddress
                        Status = $adapter.Status
                        PrefixLength = $_.PrefixLength
                    }
                }
            }
            $result | ConvertTo-Json -Compress
            """
            code, out = powershell_run(ps_script, 5)
            if code == 0 and out.strip():
                data = json.loads(out)
                if isinstance(data, dict): data = [data]
                res["AllIPs"] = data
                
                for item in data:
                    if item.get("Status") == "Up":
                        res["Adapter"] = item.get("Name", "")
                        res["IPv4"] = item.get("IP", "")
                        res["PrefixLength"] = item.get("PrefixLength", 24)
                        res["Status"] = item.get("Status", "")
                        break
                if not res["Adapter"] and data:
                    res["Adapter"] = data[0].get("Name", "")
                    res["IPv4"] = data[0].get("IP", "")
                    res["PrefixLength"] = data[0].get("PrefixLength", 24)
                    res["Status"] = data[0].get("Status", "")
        except Exception: pass

        try:
            code, out = command(["ipconfig"], timeout=5)
            if code == 0:
                m = re.search(r"Default Gateway.*?:\s*(\d+\.\d+\.\d+\.\d+)", out)
                if m: res["Gateway"] = m.group(1)
                m = re.search(r"DNS Servers.*?:\s*(\d+\.\d+\.\d+\.\d+)", out)
                if m: res["DNS"] = m.group(1)
        except Exception: pass

        if not res["IPv4"]:
            return res

        gw = res["Gateway"]
        gw_reachable = False
        if gw:
            try:
                code, out = command(["ping", "-n", "1", "-w", "500", gw], timeout=1)
                if code == 0: gw_reachable = True
            except Exception: pass

        if gw_reachable:
            try:
                start = time.perf_counter()
                with socket.create_connection(("1.1.1.1", 443), timeout=1.5):
                    res["LatencyMs"] = int((time.perf_counter() - start) * 1000)
                    res["Tcp443"] = True
            except Exception: pass

            try:
                socket.gethostbyname("example.com")
                res["DNSWorks"] = True
            except Exception: pass

            if res["Tcp443"] or res["DNSWorks"]:
                res["Internet"] = True

        try:
            code, out = powershell_run("(Get-NetFirewallProfile | Where-Object {$_.Enabled -eq $true}).Count", 3)
            if code == 0 and out.isdigit():
                res["FirewallOn"] = int(out)
                res["FirewallTotal"] = 3
        except Exception: pass

        return res

    def resume_and_refresh(self):
        self.is_running = True
        self.log("Background task scheduler re-enabled.")
        self.refresh()

    def refresh(self):
        def work():
            s=self.get_snapshot(); self.previous=self.snapshot.copy(); self.snapshot=s
            self.events.put(("snapshot","dashboard",s)); return s
        self.async_run("Refresh dashboard",work); self.load_adapters()

    def _show_snapshot(self,s):
        self.metrics["adapter"].set(s.get("Adapter") or "Not detected"); self.metrics["ip"].set(s.get("IPv4") or "No IPv4")
        self.metrics["gateway"].set(s.get("Gateway") or "No gateway")
        self.metrics["internet"].set("Reachable" if s.get("Internet") else "Not confirmed")
        self.metrics["latency"].set(f'{s["LatencyMs"]} ms' if s.get("LatencyMs") is not None else "No reply")
        if not self.speed_testing and self.download_speed == 0.0 and self.upload_speed == 0.0:
            self.metrics["download"].set("—"); self.metrics["upload"].set("—")
        vpn = s.get("VpnAdapter") or ""; proxy = f'{s.get("ProxyServer")}' if s.get("ProxyEnabled") else ""
        if vpn and proxy: self.strip_vars["vpn"].set(f"VPN: {vpn}  |  Proxy: {proxy}")
        elif vpn: self.strip_vars["vpn"].set(f"VPN: {vpn}")
        elif proxy: self.strip_vars["vpn"].set(f"Proxy: {proxy}")
        else: self.strip_vars["vpn"].set("None detected")
        v6 = s.get("IPv6") or ""; self.strip_vars["ipv6"].set(v6 if v6 else "No global IPv6 address")
        try: on = int(s.get("FirewallOn") or 0); total = int(s.get("FirewallTotal") or 0)
        except Exception: on, total = 0, 0
        if total == 0: self.strip_vars["firewall"].set("Unknown")
        elif on == total: self.strip_vars["firewall"].set(f"{on}/{total} profiles enabled")
        elif on == 0: self.strip_vars["firewall"].set("ALL profiles OFF — exposed!")
        else: self.strip_vars["firewall"].set(f"{on}/{total} profiles enabled")
        
        self.ips_tree.delete(*self.ips_tree.get_children())
        all_ips = s.get("AllIPs", [])
        if not all_ips:
            self.ips_tree.insert("", "end", values=("No interfaces detected", "—", "—"))
        else:
            for entry in all_ips:
                self.ips_tree.insert("", "end", values=(entry.get("Name", "Unknown"), entry.get("IP", "—"), entry.get("Status", "—")))

        self.log("Network dashboard updated.")

    def load_adapters(self):
        def worker():
            try:
                rows=powershell_json("Get-NetAdapter | Select-Object Name,Status | ConvertTo-Json -Compress")
                if isinstance(rows,dict): rows=[rows]
                self.events.put(("adapters","adapters", rows))
            except Exception as e: self.events.put(("log","adapters", f"Adapter list error: {e}", "bad"))
        threading.Thread(target=worker,daemon=True).start()

    def _set_adapters(self,rows):
        self.adapters=rows; names=[x.get("Name","") for x in rows]; self.adapter_box["values"]=names
        if names and self.adapter.get() not in names: self.adapter.set(names[0])

    def require_admin(self):
        if is_admin(): return True
        messagebox.showwarning("Administrator required","Right-click Run-Network-Doctor.bat and choose Run as administrator."); return False

    def repair(self,label,cmd,restart=False):
        if not self.require_admin(): return
        extra=" A Windows restart may be required." if restart else ""
        if not messagebox.askyesno("Confirm repair",f"Run {label}?{extra}\n\nContinue?"): return
        self.command_task(label,cmd)

    def command_task(self,label,cmd):
        def work():
            code,out=command(shlex.split(cmd),90)
            self.events.put(("log", label, f"$ {cmd}\n{out or '(no output)'}\nExit code: {code}", "good" if code == 0 else "warn"))
            if code: raise RuntimeError(out or f"Command returned {code}")
            return out
        self.async_run(label,work)

    def release_renew(self):
        if not self.require_admin(): return
        if not messagebox.askyesno("Release / renew", "This may disconnect the PC temporarily. Continue?"): return
        def work():
            results=[]
            for args in (["ipconfig.exe","/release"], ["ipconfig.exe","/renew"]):
                code,out=command(args,90); results.append(f"{' '.join(args)} (exit {code})\n{out}")
                if code:
                    self.events.put(("log","DHCP","\n".join(results),"warn")); raise RuntimeError(f"{' '.join(args)} failed: {out or code}")
            self.events.put(("log","DHCP","\n".join(results),"good")); return "DHCP release and renew completed"
        self.async_run("Release / renew IP",work)

    def adapter_change(self,enable):
        if not self.require_admin(): return
        name=self.adapter.get()
        if not name: messagebox.showwarning("Select adapter","Select an adapter first."); return
        verb="Enable" if enable else "Disable"
        if not messagebox.askyesno(f"{verb} adapter",f"{verb} '{name}'? Disabling the active adapter disconnects this PC."): return
        escaped = name.replace("'","''")
        script = f"{verb}-NetAdapter -Name '{escaped}' -Confirm:$false -ErrorAction Stop"
        self.async_run(f"{verb} adapter", lambda: self._run_ps_task(script))

    def _run_ps_task(self, script):
        code, output = powershell_run(script, 90)
        self.events.put(("log","PowerShell", output or f"PowerShell completed (exit {code}).", "good" if code == 0 else "warn"))
        if code: raise RuntimeError(output or f"PowerShell returned {code}")
        return output

    def apply_dns(self):
        if not self.require_admin(): return
        name=self.adapter.get()
        if not name: messagebox.showwarning("Select adapter","Select an adapter first."); return
        presets={"Cloudflare":["1.1.1.1","1.0.0.1"],"Google":["8.8.8.8","8.8.4.4"],"Quad9":["9.9.9.9","149.112.112.112"],"Automatic (DHCP)":None}
        choice=self.dns.get()
        if not messagebox.askyesno("Change DNS",f"Apply {choice} DNS to '{name}'?"): return
        escaped = name.replace("'","''")
        if presets[choice]:
            vals=",".join("'" + ip + "'" for ip in presets[choice])
            ps=f"Set-DnsClientServerAddress -InterfaceAlias '{escaped}' -ServerAddresses @({vals}) -ErrorAction Stop"
        else: ps=f"Set-DnsClientServerAddress -InterfaceAlias '{escaped}' -ResetServerAddresses -ErrorAction Stop"
        self.async_run("Apply DNS settings", lambda: self._run_ps_task(ps))

    def diagnose(self):
        def work():
            self.events.put(("clear_findings","diagnosis", None))
            s=self.get_snapshot(); self.previous=self.snapshot.copy(); self.snapshot=s; self.events.put(("snapshot","diagnosis",s))
            if not s.get("Adapter"): self.events.put(("finding","diag",("ISSUE","No network adapter configuration","Check Wi-Fi/Ethernet, cable, radio switch and Device Manager.")))
            else: self.events.put(("finding","diag",("OK", f'Adapter: {s.get("Adapter")} ({s.get("Status")})', "Adapter is detected.")))
            ip=(s.get("IPv4","") or "").split(",")[0].strip()
            if not ip: self.events.put(("finding","diag",("ISSUE","No IPv4 address","Check DHCP/router; try Renew IP or verify static IP.")))
            elif ip.startswith("169.254."): self.events.put(("finding","diag",("ISSUE","Self-assigned APIPA address","DHCP did not assign an address. Check router DHCP and LAN.")))
            else: self.events.put(("finding","diag",("OK", f"IPv4: {ip}", "An IPv4 address is assigned.")))
            if not s.get("Gateway"): self.events.put(("finding","diag",("ISSUE","Default gateway missing","Reconnect to LAN or check router/DHCP gateway settings.")))
            else: self.events.put(("finding","diag",("OK", f'Gateway: {s["Gateway"]}', "Default gateway is configured.")))
            if not s.get("Internet"): self.events.put(("finding","diag",("CHECK","External connectivity test failed","ICMP/TCP may be blocked. Check router/ISP/proxy and try HTTPS test.")))
            else: self.events.put(("finding","diag",("OK","External connectivity confirmed","At least one external TCP/HTTPS connectivity test succeeded.")))
            if not s.get("DNSWorks"): self.events.put(("finding","diag",("ISSUE","DNS lookup failed","Check DNS settings; try Flush DNS or a trusted resolver.")))
            else: self.events.put(("finding","diag",("OK","DNS resolution works","Test domain resolved.")))
            https_ok = bool(s.get("HttpsWorks"))
            self.events.put(("finding","diag",("OK" if https_ok else "CHECK", "HTTPS test passed" if https_ok else "HTTPS test failed", "The Windows connectivity-test endpoint responded." if https_ok else "Check proxy, firewall, captive portal, TLS or ISP.")))
            if s.get("VpnAdapter"): self.events.put(("finding","diag",("CHECK", f"VPN adapter active: {s['VpnAdapter']}", "If you have unexpected connectivity issues, try stopping the VPN to isolate.")))
            if s.get("ProxyEnabled"): self.events.put(("finding","diag",("CHECK", f"System proxy configured: {s.get('ProxyServer')}", "If the proxy is unreachable, browsing will fail. Verify the proxy or turn it off.")))
            try: on = int(s.get("FirewallOn") or 0)
            except Exception: on = 0
            if on == 0: self.events.put(("finding","diag",("ISSUE","Windows Firewall is disabled for all profiles", "Enable the firewall unless you have a deliberate alternative in place.")))
            elif s.get("IPv6"): self.events.put(("finding","diag",("OK", f"IPv6 global address: {s['IPv6']}", "IPv6 is configured. If dual-stack fails, try IPv4-only to isolate.")))
            return "Smart diagnosis completed"
        self.async_run("Smart diagnosis", work)

    def start_monitor(self):
        self.is_running = True
        if self.monitoring: return
        target = self.graph_target.get().strip() or "1.1.1.1"
        if not valid_target(target): return
        self.monitoring = True; self.graph_data.clear()
        self.status.set(f"Monitoring {target}"); self.log(f"Live monitoring started for {target}.","good")
        def loop():
            while self.monitoring and self.is_running:
                try:
                    code, out = command(["ping.exe","-n","1","-w","1000",target], timeout=3)
                    if code == 0:
                        m = re.search(r"time[=<]([0-9]+)ms", out); self.events.put(("graph_update","mon", int(m.group(1)) if m else 0))
                    else: self.events.put(("graph_update","mon", -1))
                except Exception: self.events.put(("graph_update","mon", -1))
                for _ in range(20):
                    if not self.monitoring or not self.is_running: break
                    time.sleep(.1)
        threading.Thread(target=loop,daemon=True).start()

    def stop_monitor(self):
        self.monitoring=False; self.status.set("Ready"); self.log("Live monitoring stopped.")

    def _draw_graph(self, latency):
        c = self.graph_canvas; c.delete("all")
        max_points=100; pad_l=40; pad_b=20; pad_t=20; spacing=15
        width=max(c.winfo_width(), pad_l + max_points*spacing); height=c.winfo_height() or 150
        gh = height - pad_t - pad_b
        self.graph_data.append(latency)
        if len(self.graph_data) > max_points: self.graph_data.pop(0)
        timeouts=self.graph_data.count(-1)
        if self.graph_data:
            self.packet_loss=(timeouts/len(self.graph_data))*100
            self.loss_lbl.config(text=f"Loss: {self.packet_loss:.1f}%", fg="#fca5a5" if self.packet_loss > 0 else "#86efac")
        max_lat=max(max([x for x in self.graph_data if x!=-1], default=0), 50)
        for i in range(5):
            y_val=(max_lat/4)*i; y_pos=height-pad_b-(i*gh/4)
            c.create_line(pad_l,y_pos,width,y_pos, fill="#1e3a8a", dash=(2,2))
            c.create_text(pad_l-5,y_pos,text=f"{int(y_val)}ms", fill="#cbd5e1", anchor="e", font=("Consolas",8))
        for i in range(0,len(self.graph_data),10):
            x_pos=pad_l+(i*spacing); c.create_text(x_pos,height-5,text=f"-{len(self.graph_data)-i}s", fill="#cbd5e1", anchor="s", font=("Consolas",8))
        prev=None
        for i,val in enumerate(self.graph_data):
            x=pad_l+(i*spacing)
            if val==-1: y=height-pad_b; color="#ef4444"
            else: y=height-pad_b-((val/max_lat)*gh); color="#38bdf8"
            if val==-1: prev=None
            else:
                if prev is not None: c.create_line(prev[0],prev[1],x,y, fill="#38bdf8", width=2)
                prev=(x,y)
            c.create_oval(x-2,y-2,x+2,y+2, fill=color, outline="")
        c.configure(scrollregion=(0,0,width,height))
        if self.monitoring: c.xview_moveto(1.0)
        txt=f"{latency} ms" if latency!=-1 else "Timeout"
        c.create_text(10,10, text=txt, fill="#86efac" if latency!=-1 else "#fca5a5", anchor="nw", font=("Segoe UI",10,"bold"))

    def start_throughput(self):
        self.is_running = True
        if self.throughput_monitoring: return
        self.throughput_monitoring = True
        self.throughput_data = {"in": [], "out": []}
        self.throughput_prev = None
        self._tp_session_in = 0; self._tp_session_out = 0
        self.log("Throughput monitor started.")
        def loop():
            while self.throughput_monitoring and self.is_running:
                try:
                    script = "Get-NetAdapterStatistics | Select-Object Name,ReceivedBytes,SentBytes | ConvertTo-Json -Compress"
                    data = powershell_json(script)
                    if isinstance(data, dict): data = [data]
                    total_in = sum(int(x.get("ReceivedBytes") or 0) for x in data)
                    total_out = sum(int(x.get("SentBytes") or 0) for x in data)
                    
                    if self.throughput_prev is not None:
                        dt = max(time.perf_counter() - self.throughput_prev[2], 0.1)
                        rate_in = max((total_in - self.throughput_prev[0]) / dt, 0)
                        rate_out = max((total_out - self.throughput_prev[1]) / dt, 0)
                        self._tp_session_in += (total_in - self.throughput_prev[0]) if total_in >= self.throughput_prev[0] else 0
                        self._tp_session_out += (total_out - self.throughput_prev[1]) if total_out >= self.throughput_prev[1] else 0
                        self.events.put(("tp_update","tp",(rate_in, rate_out, self._tp_session_in, self._tp_session_out)))
                    self.throughput_prev = (total_in, total_out, time.perf_counter())
                except Exception: pass
                time.sleep(1)
        threading.Thread(target=loop, daemon=True).start()

    def stop_throughput(self):
        self.throughput_monitoring = False
        self.log("Throughput monitor stopped.")

    def _draw_throughput(self, payload):
        rate_in, rate_out, sess_in, sess_out = payload
        self.tp_in_lbl.config(text=f"IN:  {fmt_bytes(rate_in)}/s")
        self.tp_out_lbl.config(text=f"OUT: {fmt_bytes(rate_out)}/s")
        self.tp_total_lbl.config(text=f"Session: {fmt_bytes(sess_in)} in / {fmt_bytes(sess_out)} out")
        self.throughput_data["in"].append(rate_in)
        self.throughput_data["out"].append(rate_out)
        for k in ("in","out"):
            if len(self.throughput_data[k]) > 120: self.throughput_data[k].pop(0)
        c = self.tp_canvas; c.delete("all")
        width=max(c.winfo_width(), 600); height=c.winfo_height() or 150
        pad_l, pad_b, pad_t = 50, 20, 15
        gh = height - pad_t - pad_b
        allvals = self.throughput_data["in"] + self.throughput_data["out"]
        max_v = max(max(allvals, default=0), 1024)
        for i in range(4):
            y = pad_t + i * gh / 3; v = max_v * (1 - i / 3)
            c.create_line(pad_l, y, width, y, fill="#1e3a8a", dash=(2,2))
            c.create_text(pad_l-6, y, text=fmt_bytes(v)+"/s", fill="#cbd5e1", anchor="e", font=("Consolas",7))
        spacing = (width - pad_l) / max(len(self.throughput_data["in"]), 1)
        for key, color in (("in","#38bdf8"),("out","#f59e0b")):
            prev=None
            for i, v in enumerate(self.throughput_data[key]):
                x = pad_l + i*spacing; y = pad_t + gh - (v/max_v)*gh
                if prev is not None: c.create_line(prev[0],prev[1],x,y, fill=color, width=2)
                prev=(x,y)

    def ping_system(self):
        target = self.monitoring_target.get().strip()
        if not valid_target(target): return
        self.ping_result_lbl.config(text=f"Pinging {target}...", fg="#a16207"); self.log(f"Pinging system: {target}...")
        def worker():
            try:
                code, out = command(["ping.exe","-n","2","-w","2000",target], timeout=6)
                if code == 0:
                    m = re.search(r"Average = ([0-9]+)ms", out); lat = m.group(1) if m else "?"
                    self.events.put(("ping_result","sys",(True, f"Online ({lat} ms)")))
                else: self.events.put(("ping_result","sys",(False, "Offline / Timeout")))
            except Exception: self.events.put(("ping_result","sys",(False, "Error")))
        threading.Thread(target=worker, daemon=True).start()

    def _show_ping_result(self, result):
        is_online, text = result
        color = "#15803d" if is_online else "#b91c1c"
        self.ping_result_lbl.config(text=f"Status: {text}", fg=color); self.log(f"Ping result: {text}", "good" if is_online else "bad")

    def compare(self):
        if not self.previous or not self.snapshot: messagebox.showinfo("Comparison","Capture a baseline, perform a repair, then refresh to compare."); return
        changes=[f"{k}: {self.previous.get(k)}  ->  {self.snapshot.get(k)}" for k in ("Adapter","Status","IPv4","Gateway","DNS","Internet","DNSWorks","LatencyMs","IPv6","VpnAdapter","ProxyEnabled","FirewallOn") if self.previous.get(k) != self.snapshot.get(k)]
        messagebox.showinfo("Before / after","\n".join(changes or ["No changes detected."]))
        for x in changes: self.log(x)

if __name__ == "__main__":
    if os.name != "nt":
        print("This application is designed for Windows 10/11."); sys.exit(1)
    App().mainloop()
