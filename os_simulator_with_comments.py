

import tkinter as tk
from tkinter import ttk, messagebox, scrolledtext
import threading, time, random, queue, math
from enum import Enum

# COLOUR PALETTE
# Centralized color definitions are used throughout the GUI.
# Keeping them here makes theme changes easy.

BG     = "#f5f6fa"
CARD   = "#ffffff"
CARD2  = "#eef0f7"
BORDER = "#d0d4e8"
ACCENT = "#5046e5"
GREEN  = "#16a34a"
YELLOW = "#d97706"
RED    = "#dc2626"
CYAN   = "#0284c7"
ORANGE = "#ea580c"
PINK   = "#db2777"
WHITE  = "#ffffff"
MUTED  = "#6b7280"

PROC_COLS = ["#5046e5","#d97706","#16a34a","#dc2626",
             "#0284c7","#ea580c","#db2777","#0891b2"]

def blend(hx, a=0.18, bg="#f5f6fa"):
    hx=hx.lstrip("#"); bg=bg.lstrip("#")
    r1,g1,b1=int(hx[0:2],16),int(hx[2:4],16),int(hx[4:6],16)
    r2,g2,b2=int(bg[0:2],16),int(bg[2:4],16),int(bg[4:6],16)
    return "#{:02x}{:02x}{:02x}".format(
        int(r1*a+r2*(1-a)), int(g1*a+g2*(1-a)), int(b1*a+b2*(1-a)))

# ENUMS & DATA MODELS
# Defines process states and the Process object used by the simulator.

class State(Enum):
    READY    = "READY"
    RUNNING  = "RUNNING"
    WAITING  = "WAITING"
    CRITICAL = "IN CRITICAL"
    DONE     = "DONE"
    RACE     = "RACE!"

class Process:
    _idc = 0
    def __init__(self, name, burst):
        Process._idc += 1
        self.pid      = Process._idc
        self.name     = name
        self.burst    = burst
        self.state    = State.READY
        self.color    = PROC_COLS[(self.pid-1) % len(PROC_COLS)]
        self.progress = 0
        self.cs_count = 0
        self.thread   = None

# SYNCHRONIZATION PRIMITIVES
# Implementations of Binary Semaphore, Counting Semaphore,
# Mutex Lock and Peterson's Algorithm.


class BinarySemaphore:
    """S ∈ {0,1}  — works exactly like a mutex"""
    def __init__(self):
        self._s    = 1
        self._cond = threading.Condition(threading.Lock())
        self.queue = []
    def wait(self, pid):
        with self._cond:
            self.queue.append(pid)
            while self._s == 0:
                self._cond.wait()
            self.queue.remove(pid)
            self._s = 0
    def signal(self):
        with self._cond:
            self._s = 1
            self._cond.notify_all()
    def reset(self):
        with self._cond:
            self._s = 1; self.queue.clear(); self._cond.notify_all()
    @property
    def value(self): return self._s

class CountingSemaphore:
    """S ∈ {0,1,2,...N}  — N resources"""
    def __init__(self, n=3):
        self._s    = n
        self._n    = n
        self._cond = threading.Condition(threading.Lock())
        self.queue = []
    def wait(self, pid):
        with self._cond:
            self.queue.append(pid)
            while self._s == 0:
                self._cond.wait()
            self.queue.remove(pid)
            self._s -= 1
    def signal(self):
        with self._cond:
            self._s = min(self._s+1, self._n)
            self._cond.notify_all()
    def reset(self):
        with self._cond:
            self._s = self._n; self.queue.clear(); self._cond.notify_all()
    @property
    def value(self): return self._s
    @property
    def capacity(self): return self._n

class MutexLock:
    """Simple acquire/release mutex"""
    def __init__(self):
        self._locked = False
        self._cond   = threading.Condition(threading.Lock())
        self.owner   = None
        self.queue   = []
    def acquire(self, pid):
        with self._cond:
            self.queue.append(pid)
            while self._locked:
                self._cond.wait()
            self.queue.remove(pid)
            self._locked = True
            self.owner   = pid
    def release(self):
        with self._cond:
            self._locked = False
            self.owner   = None
            self._cond.notify_all()
    def reset(self):
        with self._cond:
            self._locked = False; self.owner = None
            self.queue.clear(); self._cond.notify_all()
    @property
    def locked(self): return self._locked

class PetersonLock:
    def __init__(self):
        self.flag = [False, False]
        self.turn = 0
    def acquire(self, i):
        j = 1-i
        self.flag[i] = True
        self.turn    = j
        while self.flag[j] and self.turn == j:
            time.sleep(0.015)
    def release(self, i):
        self.flag[i] = False
    def reset(self):
        self.flag=[False,False]; self.turn=0



# MAIN APPLICATION WINDOW
# Creates the GUI, manages simulation state and coordinates all views.

class OSSimulator(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Interactive OS Simulator")
        self.geometry("1420x860")
        self.configure(bg=BG)
        self.resizable(True, True)

        # primitives
        self.bin_sem   = BinarySemaphore()
        self.cnt_sem   = CountingSemaphore(3)
        self.mutex     = MutexLock()
        self.peterson  = PetersonLock()

        # state
        self.processes      = []
        self.burst_entries  = []
        self.current_mode   = tk.StringVar(value="none")
        self.cnt_sem_n      = tk.IntVar(value=3)
        self.log_queue      = queue.Queue()
        self.running        = False
        self.shared_counter = 0
        self.race_count     = 0
        self.cmp_results    = {}
        self.session_results= {}   # stores results of each mode the user actually ran

        self._build_ui()
        self._poll_log()
        self._anim_loop()

    
    #  UI
    
    def _build_ui(self):
        # ── banner ──
        ban = tk.Frame(self, bg=ACCENT, height=48)
        ban.pack(fill=tk.X); ban.pack_propagate(False)
        tk.Label(ban, text="⚙  Interactive OS Simulator",
                 bg=ACCENT, fg=WHITE,
                 font=("Segoe UI",15,"bold")).pack(side=tk.LEFT, padx=18, pady=6)
        tk.Label(ban,
                 text="Critical Section  |  Binary Semaphore  |  Counting Semaphore  |  Peterson's Algorithm  |  Mutex Lock",
                 bg=ACCENT, fg="#c8c4ff",
                 font=("Segoe UI",8)).pack(side=tk.LEFT, padx=6)

        body = tk.Frame(self, bg=BG)
        body.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)

        # ── Left panel with scrollbar ──
        lf_outer = tk.Frame(body, bg=BG, width=300)
        lf_outer.pack(side=tk.LEFT, fill=tk.Y, padx=(0,6))
        lf_outer.pack_propagate(False)

        # canvas + scrollbar for left panel
        lf_canvas = tk.Canvas(lf_outer, bg=BG, highlightthickness=0, width=285)
        lf_scrollbar = tk.Scrollbar(lf_outer, orient=tk.VERTICAL,
                                    command=lf_canvas.yview)
        lf_canvas.configure(yscrollcommand=lf_scrollbar.set)
        lf_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        lf_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        # actual content frame inside canvas
        lf = tk.Frame(lf_canvas, bg=BG)
        lf_window = lf_canvas.create_window((0,0), window=lf, anchor=tk.NW)

        def _on_frame_configure(e):
            # Update scroll region to include ALL content including bottom padding
            lf_canvas.configure(scrollregion=lf_canvas.bbox("all"))

        def _on_canvas_configure(e):
            lf_canvas.itemconfig(lf_window, width=e.width)

        def _on_mousewheel(e):
            lf_canvas.yview_scroll(int(-1*(e.delta/120)), "units")

        def _on_child_configure(e):
            # Also update when any child changes size
            lf_canvas.configure(scrollregion=lf_canvas.bbox("all"))

        lf.bind("<Configure>", _on_frame_configure)
        lf_canvas.bind("<Configure>", _on_canvas_configure)
        lf_canvas.bind_all("<MouseWheel>", _on_mousewheel)
        # Update scroll region after everything is built
        lf_outer.bind("<Configure>", _on_child_configure)

        cf = tk.Frame(body, bg=BG)
        cf.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0,6))

        rf = tk.Frame(body, bg=BG, width=300)
        rf.pack(side=tk.RIGHT, fill=tk.Y); rf.pack_propagate(False)

        self._build_left(lf)
        self._build_center(cf)
        self._build_right(rf)

    # ── LEFT ──
    def _build_left(self, p):
        self._sec(p, "➕  Create Processes")

        r1=tk.Frame(p,bg=BG); r1.pack(fill=tk.X,pady=2)
        tk.Label(r1,text="Name prefix:",bg=BG,fg=MUTED,font=("Segoe UI",9)).pack(side=tk.LEFT)
        self.ent_name=self._ent(r1,6); self.ent_name.pack(side=tk.LEFT,padx=4)
        self.ent_name.insert(0,"P")

        r2=tk.Frame(p,bg=BG); r2.pack(fill=tk.X,pady=2)
        tk.Label(r2,text="How many:",bg=BG,fg=MUTED,font=("Segoe UI",9)).pack(side=tk.LEFT)
        self.ent_count=self._ent(r2,4); self.ent_count.pack(side=tk.LEFT,padx=4)
        self.ent_count.insert(0,"3")
        self._btn(p,"🔄  Generate Burst Fields",self._gen_fields,"#374151")

        self.bf_frame=tk.Frame(p,bg=BG); self.bf_frame.pack(fill=tk.X,pady=2)
        self._gen_fields()
        self._btn(p,"➕  Add Processes",self._add_procs,ACCENT)

        # added list
        self._sec(p,"📋  Added Processes")
        self.pl_frame=tk.Frame(p,bg=CARD); self.pl_frame.pack(fill=tk.X,padx=4,pady=2)
        tk.Label(self.pl_frame,text="No processes yet.",bg=CARD,fg=MUTED,
                 font=("Segoe UI",8,"italic")).pack(pady=3)

        # ── mode selection ──
        self._sec(p,"🔒  Synchronisation Mode")
        modes=[
            ("🔴  No Sync — Race Condition",    "none",    RED),
            ("🔵  Binary Semaphore  (S=0/1)",   "binary",  CYAN),
            ("🟢  Counting Semaphore (S=0..N)", "counting",GREEN),
            ("🟠  Peterson's Algorithm (2-proc)","peterson",ORANGE),
            ("🟡  Mutex Lock",                  "mutex",   YELLOW),
        ]
        self.mode_btns={}
        for txt,val,col in modes:
            b=tk.Button(p,text=txt,
                command=lambda v=val,c=col:self._sel_mode(v,c),
                bg=CARD2,fg=WHITE,font=("Segoe UI",8,"bold"),
                relief=tk.FLAT,cursor="hand2",
                activebackground=CARD2,activeforeground=WHITE,
                padx=6,pady=5,anchor=tk.W)
            b.pack(fill=tk.X,padx=4,pady=1)
            self.mode_btns[val]=(b,col)

            # N spinner appears directly under Counting Semaphore button
            if val=="counting":
                csf=tk.Frame(p,bg=CARD2)
                csf.pack(fill=tk.X,padx=4,pady=(0,2))
                tk.Label(csf,text="    └ N = resources allowed:",
                         bg=CARD2,fg=MUTED,
                         font=("Segoe UI",8)).pack(side=tk.LEFT,padx=(4,2))
                sb=tk.Spinbox(csf,from_=1,to=8,textvariable=self.cnt_sem_n,
                              width=3,bg=CARD2,fg=GREEN,
                              buttonbackground=CARD2,
                              relief=tk.FLAT,font=("Segoe UI",9,"bold"),
                              command=self._update_cnt_sem)
                sb.pack(side=tk.LEFT,padx=4)
                tk.Label(csf,text="(1–8)",
                         bg=CARD2,fg=MUTED,
                         font=("Segoe UI",7)).pack(side=tk.LEFT)

        self._sel_mode("none",RED)

        self._sec(p,"🚀  Controls")

        # Speed slider — SLOW for demo, FAST for normal
        sf=tk.Frame(p,bg=BG); sf.pack(fill=tk.X,padx=4,pady=(2,4))
        tk.Label(sf,text="⚡ Speed:",bg=BG,fg=MUTED,
                 font=("Segoe UI",8)).pack(side=tk.LEFT)
        self.speed_var=tk.IntVar(value=2)
        speed_labels=["🐢 Very Slow","🐌 Slow","▶ Normal","⚡ Fast","🚀 Very Fast"]
        self.speed_slider=tk.Scale(
            sf, from_=1, to=5,
            orient=tk.HORIZONTAL,
            variable=self.speed_var,
            bg=BG, fg='#374151',
            highlightthickness=0,
            troughcolor=CARD2,
            activebackground=ACCENT,
            length=140, showvalue=False,
            command=self._update_speed_label)
        self.speed_slider.pack(side=tk.LEFT,padx=4)
        self.lbl_speed=tk.Label(sf,text="🐌 Slow",bg=BG,fg=ACCENT,
                                font=("Segoe UI",8,"bold"),width=12,anchor=tk.W)
        self.lbl_speed.pack(side=tk.LEFT)

        self._btn(p,"▶  Run Simulation",   self._run,        GREEN)
        self._btn(p,"⏹  Stop & Reset",     self._reset,      RED)
        self._btn(p,"📊  Compare All Modes",self._run_cmp,    YELLOW)

        # semaphore meter
        self._sec(p,"📊  Live Semaphore State")
        self.cv_meter=tk.Canvas(p,bg=CARD,height=70,
                                highlightthickness=1,
                                highlightbackground=BORDER)
        self.cv_meter.pack(fill=tk.X,padx=4,pady=2)

        # shared counter
        self._sec(p,"🔢  Shared Counter")
        ctr_frame=tk.Frame(p,bg="#eef4ff",bd=2,relief=tk.GROOVE)
        ctr_frame.pack(fill=tk.X,padx=4,pady=4)
        self.lbl_ctr=tk.Label(ctr_frame,text="Value: 0",
                              bg="#eef4ff",fg=ACCENT,
                              font=("Segoe UI",20,"bold"),pady=8)
        self.lbl_ctr.pack(fill=tk.X)
        self.lbl_race=tk.Label(ctr_frame,text="Race conditions: 0",
                               bg="#eef4ff",fg="#dc2626",
                               font=("Segoe UI",9,"bold"),pady=4)
        self.lbl_race.pack(fill=tk.X)
        # spacer at bottom so scroll reaches counter
        tk.Frame(p,bg=BG,height=20).pack(fill=tk.X)

    # CENTER 
    def _build_center(self, p):
        s=ttk.Style(); s.theme_use("clam")
        s.configure("TNotebook",background=BG,borderwidth=0)
        s.configure("TNotebook.Tab",background=CARD2,foreground=MUTED,
                    padding=[11,5],font=("Segoe UI",8))
        s.map("TNotebook.Tab",
              background=[("selected",ACCENT)],
              foreground=[("selected",WHITE)])
        nb=ttk.Notebook(p); nb.pack(fill=tk.BOTH,expand=True)
        self.nb=nb

        tabs=[
            ("  Process Timeline  ", self._tab_timeline),
            ("  Critical Section  ", self._tab_cs),
            ("  Binary Semaphore  ", self._tab_bsem),
            ("  Counting Semaphore", self._tab_csem),
            ("  Peterson's Algo   ", self._tab_peterson),
            ("  Mutex Lock        ", self._tab_mutex),
            ("  Sync Comparison   ", self._tab_cmp),
        ]
        for title,builder in tabs:
            f=tk.Frame(nb,bg=BG); nb.add(f,text=title); builder(f)

    # ── RIGHT (log) ──
    def _build_right(self,p):
        self._sec(p,"📋  Live Event Log")
        self.log_box=scrolledtext.ScrolledText(
            p,bg=CARD,fg="#166534",font=("Consolas",8),
            relief=tk.FLAT,state=tk.DISABLED,wrap=tk.WORD,bd=1,highlightthickness=1,highlightbackground=BORDER)
        self.log_box.pack(fill=tk.BOTH,expand=True,padx=4,pady=4)
        for tag,col in [("RACE","#b91c1c"),("CS","#92400e"),("SEM","#075985"),
                        ("PET","#9a3412"),("MTX","#9d174d"),("DONE","#14532d"),("INFO","#4b5563")]:
            self.log_box.tag_config(tag,foreground=col)
        self._btn(p,"🗑  Clear Log",self._clear_log,CARD2)

    # 
    #  TAB BUILDERS
    # 
    def _tab_timeline(self,f):
        self._hint(f,"Each bar = one process. Colour = current state. Burst time shown left.")
        self.cv_tl=tk.Canvas(f,bg=CARD,highlightthickness=0)
        self.cv_tl.pack(fill=tk.BOTH,expand=True,padx=8,pady=6)
        self._tl0=time.time()

    def _tab_cs(self,f):
        self._hint(f,"Critical Section orbital view. Arrow = trying to enter. RED box = Race Condition!")
        self.cv_cs=tk.Canvas(f,bg=CARD,highlightthickness=0)
        self.cv_cs.pack(fill=tk.BOTH,expand=True,padx=8,pady=6)

    def _tab_bsem(self,f):
        self._hint(f,"Binary Semaphore: S ∈ {0,1}. Works like a lock. Only ONE process in CS at a time.")
        # theory card
        tc=tk.Frame(f,bg="#eef0f7",bd=1,relief=tk.GROOVE); tc.pack(fill=tk.X,padx=8,pady=(4,0))
        theory=(
            "  Binary Semaphore\n"
            "  ─────────────────────────────────\n"
            "  S = 1  →  resource FREE\n"
            "  S = 0  →  resource BUSY\n\n"
            "  wait(S):    if S==0 → block\n"
            "              else S = 0, enter CS\n\n"
            "  signal(S):  S = 1, wake next"
        )
        tk.Label(tc,text=theory,bg="#eef0f7",fg="#075985",font=("Consolas",9),
                 justify=tk.LEFT,padx=10,pady=6).pack(side=tk.LEFT)
        self.cv_bsem=tk.Canvas(f,bg=CARD,highlightthickness=0)
        self.cv_bsem.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)

    def _tab_csem(self,f):
        self._hint(f,"Counting Semaphore: S ∈ {0..N}. N processes can be in CS simultaneously.")
        tc=tk.Frame(f,bg="#eef0f7",bd=1,relief=tk.GROOVE); tc.pack(fill=tk.X,padx=8,pady=(4,0))
        theory=(
            "  Counting Semaphore\n"
            "  ─────────────────────────────────────\n"
            "  S = N  →  N resources available\n"
            "  S = 0  →  all resources busy, BLOCK\n\n"
            "  wait(S):    if S==0 → block\n"
            "              else S = S-1, enter CS\n\n"
            "  signal(S):  S = S+1, wake one blocked"
        )
        tk.Label(tc,text=theory,bg="#eef0f7",fg="#14532d",font=("Consolas",9),
                 justify=tk.LEFT,padx=10,pady=6).pack(side=tk.LEFT)
        self.cv_csem=tk.Canvas(f,bg=CARD,highlightthickness=0)
        self.cv_csem.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)

    def _tab_peterson(self,f):
        self._hint(f,"Peterson's Algorithm: software-only, 2 processes. Uses flag[] and turn.")
        row=tk.Frame(f,bg=BG); row.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)
        # code panel
        cf=tk.Frame(row,bg="#eef0f7",bd=1,relief=tk.GROOVE); cf.pack(side=tk.LEFT,fill=tk.BOTH,expand=True,padx=(0,6))
        tk.Label(cf,text="Peterson's Algorithm — Code",bg="#eef0f7",fg=ACCENT,
                 font=("Segoe UI",9,"bold")).pack(pady=4)
        code=(
            "  // Shared variables\n"
            "  boolean flag[2] = {false, false}\n"
            "  int     turn\n\n"
            "  // Process i :\n"
            "  flag[i] = true     // I want CS\n"
            "  turn    = j        // you go first\n\n"
            "  while (flag[j] AND turn == j)\n"
            "      ;  // busy-wait\n\n"
            "  ╔══ CRITICAL SECTION ══╗\n"
            "  ╚══════════════════════╝\n\n"
            "  flag[i] = false    // I am done\n\n"
            "  Guarantees:\n"
            "  ✓ Mutual Exclusion\n"
            "  ✓ Progress\n"
            "  ✓ Bounded Waiting"
        )
        ct=tk.Text(cf,bg="#eef0f7",fg="#075985",font=("Consolas",9),
                   relief=tk.FLAT,state=tk.DISABLED,width=34)
        ct.pack(padx=8,pady=4,fill=tk.BOTH,expand=True)
        ct.config(state=tk.NORMAL); ct.insert(tk.END,code); ct.config(state=tk.DISABLED)
        # live state
        sf=tk.Frame(row,bg=CARD,bd=1,relief=tk.GROOVE); sf.pack(side=tk.RIGHT,fill=tk.BOTH,expand=True)
        tk.Label(sf,text="Live Peterson Variables",bg=CARD,fg=ACCENT,
                 font=("Segoe UI",9,"bold")).pack(pady=4)
        self.cv_pet=tk.Canvas(sf,bg=CARD,highlightthickness=0)
        self.cv_pet.pack(fill=tk.BOTH,expand=True)

    def _tab_mutex(self,f):
        self._hint(f,"Mutex Lock: acquire() before CS, release() after. Only owner can release.")
        tc=tk.Frame(f,bg="#eef0f7",bd=1,relief=tk.GROOVE); tc.pack(fill=tk.X,padx=8,pady=(4,0))
        theory=(
            "  Mutex Lock\n"
            "  ──────────────────────────────────────────\n"
            "  acquire():  if locked → block (wait queue)\n"
            "              else lock it, enter CS\n\n"
            "  release():  unlock, wake next in queue\n\n"
            "  Difference from Binary Semaphore:\n"
            "  Only the OWNER process can release mutex.\n"
            "  Any process can call semaphore signal()."
        )
        tk.Label(tc,text=theory,bg="#eef0f7",fg="#9d174d",font=("Consolas",9),
                 justify=tk.LEFT,padx=10,pady=6).pack(side=tk.LEFT)
        self.cv_mtx=tk.Canvas(f,bg=CARD,highlightthickness=0)
        self.cv_mtx.pack(fill=tk.BOTH,expand=True,padx=8,pady=4)

    def _tab_cmp(self,f):
        self._hint(f,"Runs you completed will appear here. Click '📊 Compare All Modes' to view.")
        self.cv_cmp=tk.Canvas(f,bg=CARD,highlightthickness=0)
        self.cv_cmp.pack(fill=tk.BOTH,expand=True,padx=8,pady=6)

    
    #  HELPER WIDGETS
    
    def _sec(self,p,t):
        f=tk.Frame(p,bg=BG); f.pack(fill=tk.X,padx=4,pady=(7,1))
        tk.Label(f,text=t,bg=BG,fg=ACCENT,font=("Segoe UI",8,"bold")).pack(anchor=tk.W)
        tk.Frame(f,bg=BORDER,height=1).pack(fill=tk.X,pady=1)

    def _btn(self,p,t,cmd,col=ACCENT):
        c='#1f2937' if col==YELLOW else WHITE
        b=tk.Button(p,text=t,command=cmd,bg=col,fg=c,
                    font=("Segoe UI",8,"bold"),relief=tk.FLAT,cursor="hand2",
                    activebackground=col,padx=6,pady=5)
        b.pack(fill=tk.X,padx=4,pady=1); return b

    def _ent(self,p,w=10):
        return tk.Entry(p,bg=CARD2,fg='#1f2937',insertbackground='#1f2937',
                        relief=tk.FLAT,font=("Segoe UI",9),width=w,
                        highlightthickness=1,highlightcolor=ACCENT,
                        highlightbackground=BORDER)

    def _hint(self,p,t):
        tk.Label(p,text=t,bg=BG,fg='#4b5563',font=("Segoe UI",8,"italic")).pack(pady=3)

    def _sc(self,s):
        return {State.READY:MUTED,State.RUNNING:GREEN,State.WAITING:YELLOW,
                State.CRITICAL:ORANGE,State.DONE:ACCENT,State.RACE:RED}.get(s,MUTED)


    #  LOGGING
    
    def _log(self,msg,tag="INFO"):
        self.log_queue.put((f"[{time.strftime('%H:%M:%S')}]  {msg}\n",tag))

    def _poll_log(self):
        try:
            while True:
                msg,tag=self.log_queue.get_nowait()
                self.log_box.config(state=tk.NORMAL)
                self.log_box.insert(tk.END,msg,tag)
                self.log_box.see(tk.END)
                self.log_box.config(state=tk.DISABLED)
        except queue.Empty: pass
        self.after(80,self._poll_log)

    def _clear_log(self):
        self.log_box.config(state=tk.NORMAL)
        self.log_box.delete("1.0",tk.END)
        self.log_box.config(state=tk.DISABLED)

    
    #  SPEED CONTROL
    
    def _update_speed_label(self, val=None):
        labels = {1:"🐢 Very Slow", 2:"🐌 Slow",
                  3:"▶ Normal", 4:"⚡ Fast", 5:"🚀 Very Fast"}
        v = self.speed_var.get()
        self.lbl_speed.config(text=labels.get(v,"▶ Normal"))

    def _speed_multiplier(self):
        """Returns time multiplier — higher = slower simulation"""
        mults = {1: 4.0, 2: 2.5, 3: 1.0, 4: 0.4, 5: 0.15}
        return mults.get(self.speed_var.get(), 1.0)

    def _spleep(self, base_seconds):
        """Sleep for base_seconds * speed_multiplier"""
        time.sleep(base_seconds * self._speed_multiplier())

    # 
    #  MODE SELECTION
    
    def _sel_mode(self, mode, col):
        self.current_mode.set(mode)
        labels = {
            "none":     "🔴  No Sync — Race Condition",
            "binary":   "🔵  Binary Semaphore  (S=0/1)",
            "counting": "🟢  Counting Semaphore (S=0..N)",
            "peterson": "🟠  Peterson's Algorithm (2-proc)",
            "mutex":    "🟡  Mutex Lock",
        }
        for v,(b,c) in self.mode_btns.items():
            if v == mode:
                # selected — fill with mode colour, add ✔ prefix
                b.config(
                    bg=c,
                    fg=BG if c in (YELLOW, GREEN) else WHITE,
                    relief=tk.RAISED,
                    text=f"✔  {labels[v]}",
                    font=("Segoe UI", 8, "bold")
                )
            else:
                # not selected — grey card, original label
                b.config(
                    bg=CARD2,
                    fg='#374151',
                    relief=tk.FLAT,
                    text=labels[v],
                    font=("Segoe UI", 8)
                )
        self._log(f"Mode selected: {mode.upper()}", "INFO")
        self._log(f"Mode selected: {mode.upper()}","INFO")

    def _update_cnt_sem(self):
        n=self.cnt_sem_n.get()
        self.cnt_sem=CountingSemaphore(n)
        self._log(f"Counting Semaphore N set to {n}","SEM")

    
    #  BURST FIELDS
    
    def _gen_fields(self):
        for w in self.bf_frame.winfo_children(): w.destroy()
        self.burst_entries.clear()
        try: count=max(1,min(int(self.ent_count.get()),8))
        except: count=3
        base=self.ent_name.get().strip() or "P"
        # header
        h=tk.Frame(self.bf_frame,bg=BG); h.pack(fill=tk.X,pady=(3,1))
        tk.Label(h,text="Process",bg=BG,fg=MUTED,font=("Segoe UI",7,"bold"),
                 width=7,anchor=tk.W).pack(side=tk.LEFT)
        tk.Label(h,text="Burst (sec)",bg=BG,fg=MUTED,
                 font=("Segoe UI",7,"bold")).pack(side=tk.LEFT,padx=4)
        defs=[2.0,3.5,5.0,4.5,6.0,3.0,5.5,2.5]
        for i in range(count):
            r=tk.Frame(self.bf_frame,bg=BG); r.pack(fill=tk.X,pady=1)
            nm=f"{base}{i+1}"
            tk.Label(r,text=nm,bg=BG,fg=PROC_COLS[i%len(PROC_COLS)],
                     font=("Segoe UI",8,"bold"),width=7,anchor=tk.W).pack(side=tk.LEFT)
            e=self._ent(r,6); e.pack(side=tk.LEFT,padx=4)
            e.insert(0,str(defs[i%len(defs)]))
            self.burst_entries.append((nm,e))

    
    #  ADD PROCESSES
    
    def _add_procs(self):
        if self.running:
            messagebox.showwarning("Running","Stop simulation first."); return
        if not self.burst_entries:
            messagebox.showinfo("","Click Generate Burst Fields first."); return

        # Clear old processes before adding new ones
        # so processes don't accumulate across runs
        self.processes.clear()
        Process._idc = 0

        for nm,ent in self.burst_entries:
            try:
                b=float(ent.get())
                assert b>0
            except:
                messagebox.showerror("Error",f"{nm}: burst must be positive number."); return
            p=Process(name=nm,burst=b)
            self.processes.append(p)
            self._log(f"Process {nm} created  [burst={b}s]","INFO")
        self._log(f"Total: {len(self.processes)} processes","INFO")
        self._refresh_pl()

    def _refresh_pl(self):
        for w in self.pl_frame.winfo_children(): w.destroy()
        if not self.processes:
            tk.Label(self.pl_frame,text="No processes yet.",bg=CARD,fg=MUTED,
                     font=("Segoe UI",8,"italic"),bd=0).pack(pady=3); return
        for p in self.processes:
            r=tk.Frame(self.pl_frame,bg=CARD); r.pack(fill=tk.X,padx=4,pady=1)
            tk.Label(r,text=p.name,bg=CARD,fg=p.color,
                     font=("Segoe UI",8,"bold"),width=5,anchor=tk.W).pack(side=tk.LEFT)
            tk.Label(r,text=f"burst={p.burst}s",bg=CARD,fg=MUTED,
                     font=("Segoe UI",8)).pack(side=tk.LEFT,padx=4)

    
    #  RESET
    
    def _reset(self):
        self.running=False; time.sleep(0.15)
        Process._idc=0; self.processes.clear()
        self.bin_sem=BinarySemaphore()
        self.cnt_sem=CountingSemaphore(self.cnt_sem_n.get())
        self.mutex=MutexLock()
        self.peterson=PetersonLock()
        self.shared_counter=0; self.race_count=0
        self.cmp_results={}
        self.session_results={}   # clear saved runs
        self._tl0=time.time()
        self.lbl_ctr.config(text="Value: 0",fg=ACCENT)
        self.lbl_race.config(text="Race conditions: 0")
        self._refresh_pl()
        # reset mode display to none so CS tab shows no stale mode label
        self._sel_mode("none", RED)
        # clear comparison chart
        self._draw_cmp()
        self._log("══ Reset complete — add new processes to continue ══","INFO")

    
    #  RUN SIMULATION
    
    def _run(self):
        if not self.processes:
            messagebox.showinfo("","Add processes first."); return
        if self.running:
            messagebox.showinfo("","Already running. Stop first."); return
        mode=self.current_mode.get()
        if mode=="peterson" and len(self.processes)!=2:
            messagebox.showwarning("Peterson",
                "Peterson's Algorithm needs exactly 2 processes.\nAdd exactly 2."); return
        if mode=="counting":
            self.cnt_sem=CountingSemaphore(self.cnt_sem_n.get())
        self.running=True
        self.shared_counter=0; self.race_count=0
        self.bin_sem.reset(); self.cnt_sem.reset()
        self.mutex.reset(); self.peterson.reset()
        self._tl0=time.time()
        for p in self.processes:
            p.state=State.READY; p.progress=0; p.cs_count=0
        self._log(f"══ Simulation START  mode={mode.upper()} ══","INFO")
        self._log_mode_theory(mode)
        for p in self.processes:
            t=threading.Thread(target=self._lifecycle,args=(p,mode),daemon=True)
            p.thread=t; t.start()

    def _log_mode_theory(self,mode):
        msgs={
            "none":    ("⚠ No synchronisation — Race Condition WILL occur!","RACE"),
            "binary":  ("Binary Semaphore S=1 active — only 1 process in CS","SEM"),
            "counting":(f"Counting Semaphore S={self.cnt_sem_n.get()} — {self.cnt_sem_n.get()} processes allowed in CS","SEM"),
            "peterson":("Peterson's: flag[]={F,F} turn=0 initialised","PET"),
            "mutex":   ("Mutex Lock: unlocked — first acquire() wins","MTX"),
        }
        if mode in msgs:
            self._log(*msgs[mode])

    
    # PROCESS LIFECYCLE
    # Each process thread follows this path:
    # READY -> RUNNING -> WAITING -> CRITICAL SECTION -> DONE
    # Depending on the selected synchronization mechanism,
    # access to the critical section may be controlled.
    
    def _lifecycle(self,p,mode):
        # stagger start so processes don't all hit CS at same moment
        self._spleep(random.uniform(0.1, 0.6))
        p.state=State.RUNNING
        self._log(f"{p.name} → RUNNING","INFO")
        # use the process's own burst — longer burst = more pre-CS time
        self._work(p, 0, 40, max(p.burst * 0.4, 1.5))
        if not self.running: return

        # ── enter waiting ──
        p.state=State.WAITING
        self._log(f"{p.name} → WAITING (wants CS)","INFO")
        pet_i=self.processes.index(p)%2

        if mode=="binary":
            self._log(f"{p.name}: binary_sem.wait()  S={self.bin_sem.value}","SEM")
            self.bin_sem.wait(p.pid)
            self._log(f"{p.name}: acquired  S={self.bin_sem.value}","SEM")
        elif mode=="counting":
            self._log(f"{p.name}: counting_sem.wait()  S={self.cnt_sem.value}","SEM")
            self.cnt_sem.wait(p.pid)
            self._log(f"{p.name}: acquired  S={self.cnt_sem.value}","SEM")
        elif mode=="peterson":
            self._log(f"{p.name}: flag[{pet_i}]=True  turn={1-pet_i}","PET")
            self.peterson.acquire(pet_i)
            self._log(f"{p.name}: Peterson — CS acquired","PET")
        elif mode=="mutex":
            self._log(f"{p.name}: mutex.acquire()","MTX")
            self.mutex.acquire(p.pid)
            self._log(f"{p.name}: mutex locked — entering CS","MTX")
        # "none" → no lock

        if not self.running:
            if mode=="binary":   self.bin_sem.signal()
            if mode=="counting": self.cnt_sem.signal()
            if mode=="mutex":    self.mutex.release()
            if mode=="peterson": self.peterson.release(pet_i)
            return

        # ── critical section ──
        p.state=State.CRITICAL; p.cs_count+=1
        self._log(f"{p.name} ── ENTERED Critical Section ──","CS")

        if mode=="none":
            others=[x for x in self.processes
                    if x.pid!=p.pid and x.state==State.CRITICAL]
            if others:
                self.race_count+=1
                p.state=State.RACE
                for q in others: q.state=State.RACE
                self._log(
                    f"⚠ RACE CONDITION!  {p.name} & "
                    f"{', '.join(q.name for q in others)} both in CS! (#{self.race_count})","RACE")
                self.lbl_race.config(text=f"Race conditions: {self.race_count}")

        # simulate CS work — duration controlled by speed slider
        local=self.shared_counter
        for step in range(60):
            if not self.running: break
            p.progress=50+int(step*0.5)
            self._spleep(0.1)   # 0.1s × multiplier per step
        self.shared_counter=local+1
        self.lbl_ctr.config(
            text=f"Value: {self.shared_counter}",
            fg=RED if (mode=="none" and self.race_count>0) else ACCENT)

        self._log(f"{p.name} ── EXITING CS  (counter={self.shared_counter}) ──","CS")
        p.state=State.RUNNING

        # ── release ──
        if mode=="binary":
            self.bin_sem.signal()
            self._log(f"{p.name}: binary_sem.signal()  S={self.bin_sem.value}","SEM")
        elif mode=="counting":
            self.cnt_sem.signal()
            self._log(f"{p.name}: counting_sem.signal()  S={self.cnt_sem.value}","SEM")
        elif mode=="peterson":
            self.peterson.release(pet_i)
            self._log(f"{p.name}: flag[{pet_i}]=False","PET")
        elif mode=="mutex":
            self.mutex.release()
            self._log(f"{p.name}: mutex.release()","MTX")

        self._work(p,80,100,1.0)
        p.state=State.DONE; p.progress=100
        self._log(f"{p.name} → DONE  (CS count={p.cs_count})","DONE")

        # check if ALL processes are done
        all_done = all(x.state==State.DONE for x in self.processes)
        if all_done:
            self._log("══ All processes complete ══","DONE")
            self._log(f"   Final counter value: {self.shared_counter}","DONE")
            self._log(f"   Race conditions:     {self.race_count}","DONE")
            # Save result for this mode into session_results
            cur_mode = self.current_mode.get()
            self.session_results[cur_mode] = {
                "counter": self.shared_counter,
                "races":   self.race_count,
                "procs":   len(self.processes),
            }
            self._log(f"   Result saved for mode: {cur_mode.upper()} — you can now run another mode or compare","INFO")
            # ── Auto-release running flag so user can run another mode
            #    without pressing Stop & Reset ──
            self.running = False

    def _work(self, p, s, e, dur):
        steps = 20
        for i in range(steps):
            if not self.running: return
            p.progress = s + int((i/steps)*(e-s))
            self._spleep(dur/steps)

    
    #  COMPARISON

    def _run_cmp(self):
        if self.running:
            messagebox.showinfo("","Stop current simulation first."); return
        if not self.session_results:
            messagebox.showinfo("No Data",
                "Run at least one simulation first!\n\n"
                "Steps:\n"
                "1. Add processes\n"
                "2. Select a mode\n"
                "3. Click Run Simulation\n"
                "4. Wait for processes to finish\n"
                "5. Then click Compare All Modes")
            return
        self.cmp_results = dict(self.session_results)
        self.nb.select(6)
        # Wait for tab/canvas to render before drawing
        self.after(200, self._draw_cmp)
        self._log(f"══ Comparison showing {len(self.cmp_results)} mode(s) you ran ══","INFO")

    
    #  ANIMATION LOOP
    
    def _anim_loop(self):
        self._draw_tl()
        self._draw_cs()
        self._draw_bsem()
        self._draw_csem()
        self._draw_peterson()
        self._draw_mutex()
        self._draw_meter()
        self._draw_cmp()
        self.after(140,self._anim_loop)


    #  DRAW: TIMELINE
    
    def _draw_tl(self):
        c=self.cv_tl; c.delete("all")
        W=c.winfo_width() or 640; H=c.winfo_height() or 360
        ML,MR,MT=100,90,18   # MR=90 gives space for state label on right
        if not self.processes:
            c.create_text(W//2,H//2,text="Add processes then ▶ Run",
                          fill=MUTED,font=("Segoe UI",12,"bold")); return
        n=len(self.processes)
        rH=min(62,(H-MT-20)//n); bH=int(rH*0.52)
        for i,p in enumerate(self.processes):
            y=MT+i*rH+rH//2
            c.create_text(ML-8,y-5,text=p.name,
                          fill=p.color,font=("Segoe UI",9,"bold"),anchor=tk.E)
            c.create_text(ML-8,y+7,text=f"b={p.burst}s",
                          fill=MUTED,font=("Segoe UI",7),anchor=tk.E)
            # track
            c.create_rectangle(ML,y-bH//2,W-MR,y+bH//2,
                               fill=CARD2,outline=BORDER,width=1)
            pw=int((p.progress/100)*(W-MR-ML))
            if pw>0:
                c.create_rectangle(ML,y-bH//2,ML+pw,y+bH//2,
                                   fill=self._sc(p.state),outline="")
            # state label — always on the RIGHT side, never cut off
            c.create_text(W-MR+6, y,
                          text=p.state.value,
                          fill=self._sc(p.state),
                          font=("Segoe UI",8,"bold"), anchor=tk.W)
        leg=[("READY",MUTED),("RUNNING",GREEN),("WAITING",YELLOW),
             ("IN CRITICAL",ORANGE),("RACE!",RED),("DONE",ACCENT)]
        for i,(l,col) in enumerate(leg):
            c.create_rectangle(8,8+i*18,19,19+i*18,fill=col,outline="")
            c.create_text(23,13+i*18,text=l,fill=col,font=("Segoe UI",7),anchor=tk.W)


    #  DRAW: CRITICAL SECTION

    def _draw_cs(self):
        c=self.cv_cs; c.delete("all")
        W=c.winfo_width() or 640; H=c.winfo_height() or 360
        cx,cy=W//2,H//2

        # Empty state after reset 
        if not self.processes and not self.running:
            c.create_text(cx,cy-20,
                text="Add processes and click ▶ Run",
                fill=MUTED,font=("Segoe UI",12,"bold"))
            c.create_text(cx,cy+10,
                text="Then switch to this tab to watch Critical Section access",
                fill=MUTED,font=("Segoe UI",9))
            return

        in_cs=[p for p in self.processes if p.state in(State.CRITICAL,State.RACE)]
        is_race=any(p.state==State.RACE for p in self.processes)
        ccol=RED if is_race else (YELLOW if in_cs else BORDER)
        bw,bh=190,84
        c.create_rectangle(cx-bw//2,cy-bh//2,cx+bw//2,cy+bh//2,
                           fill=CARD2,outline=ccol,width=3)
        c.create_text(cx,cy-16,text="CRITICAL SECTION",
                      fill=ccol,font=("Segoe UI",10,"bold"))
        ins=", ".join(p.name for p in in_cs) if in_cs else "— empty —"
        c.create_text(cx,cy+14,text=ins,
                      fill=GREEN if in_cs and not is_race else(RED if is_race else MUTED),
                      font=("Segoe UI",11,"bold"))
        active=[p for p in self.processes if p.state!=State.DONE]
        done=[p for p in self.processes if p.state==State.DONE]
        orb=min(W,H)//2-55
        for i,p in enumerate(active):
            ang=(2*math.pi*i/max(len(active),1))-math.pi/2
            px=cx+int(orb*math.cos(ang)); py=cy+int(orb*math.sin(ang))
            fc=self._sc(p.state)
            c.create_oval(px-20,py-20,px+20,py+20,
                          fill=blend(fc),outline=p.color,width=2)
            c.create_text(px,py,text=p.name,fill="#ffffff",font=("Segoe UI",8,"bold"))
            if p.state in(State.WAITING,State.CRITICAL,State.RACE):
                dx,dy=cx-px,cy-py; dist=max((dx**2+dy**2)**.5,1)
                ux,uy=dx/dist,dy/dist
                x1=px+ux*22;y1=py+uy*22
                x2=cx-ux*(bw//2+4);y2=cy-uy*(bh//2+4)
                c.create_line(x1,y1,x2,y2,fill=p.color,width=2,
                              arrow=tk.LAST,dash=(5,4) if p.state==State.WAITING else())
        for i,p in enumerate(done):
            c.create_oval(10+i*46,H-28,34+i*46,H-8,
                          fill=blend(ACCENT),outline=ACCENT,width=1)
            c.create_text(22+i*46,H-18,text=p.name,fill=ACCENT,font=("Segoe UI",7))
        # mode label — only show when simulation is actually running
        if self.running:
            mc={"none":RED,"binary":CYAN,"counting":GREEN,"peterson":ORANGE,"mutex":PINK}
            m=self.current_mode.get()
            c.create_text(W-8,8,text=f"Mode: {m.upper()}",
                          fill=mc.get(m,MUTED),font=("Segoe UI",8,"bold"),anchor=tk.NE)

    
    #  DRAW: BINARY SEMAPHORE TAB
    
    def _draw_bsem(self):
        c=self.cv_bsem; c.delete("all")
        W=c.winfo_width() or 600; H=c.winfo_height() or 280
        mode=self.current_mode.get()
        if mode!="binary":
            c.create_text(W//2,H//2,
                text="Select 'Binary Semaphore' mode and run.",
                fill=MUTED,font=("Segoe UI",11)); return
        val=self.bin_sem.value
        col=GREEN if val>0 else RED
        # semaphore circle
        r=38; bx,by=W//2,55
        c.create_oval(bx-r,by-r,bx+r,by+r,fill=blend(col),outline=col,width=3)
        c.create_text(bx,by-12,text="S",fill=MUTED,font=("Segoe UI",9))
        c.create_text(bx,by+10,text=str(val),fill=col,font=("Segoe UI",22,"bold"))
        c.create_text(bx,by+32,text="Binary Semaphore",fill=MUTED,font=("Segoe UI",8))
        # state label
        c.create_text(bx,by+50,
            text="FREE — any process may enter" if val==1 else "BUSY — others must wait",
            fill=col,font=("Segoe UI",9,"bold"))
        # wait queue
        wq=[p for p in self.processes if p.state==State.WAITING]
        c.create_text(W//2,120,text=f"Wait Queue ({len(wq)})",
                      fill=MUTED,font=("Segoe UI",9,"italic"))
        for i,p in enumerate(wq):
            qx=W//2-(len(wq)-1)*55+i*110
            c.create_rectangle(qx-40,132,qx+40,158,
                               fill=blend(p.color),outline=p.color,width=2)
            c.create_text(qx,145,text=p.name,fill=p.color,font=("Segoe UI",9,"bold"))
        # CS box
        c.create_line(W//2,95,W//2,178,fill=CYAN,width=2,arrow=tk.LAST,dash=(5,3))
        c.create_rectangle(W//2-85,180,W//2+85,230,
            fill=CARD2,
            outline=YELLOW if any(p.state==State.CRITICAL for p in self.processes) else BORDER,
            width=2)
        c.create_text(W//2,198,text="CRITICAL SECTION",fill=YELLOW,font=("Segoe UI",9,"bold"))
        ins=[p for p in self.processes if p.state==State.CRITICAL]
        c.create_text(W//2,218,
            text=", ".join(p.name for p in ins) if ins else "—",
            fill=GREEN if ins else MUTED,font=("Segoe UI",10,"bold"))

    
    #  DRAW: COUNTING SEMAPHORE TAB
    
    def _draw_csem(self):
        c=self.cv_csem; c.delete("all")
        W=c.winfo_width() or 600; H=c.winfo_height() or 280
        mode=self.current_mode.get()
        if mode!="counting":
            c.create_text(W//2,H//2,
                text="Select 'Counting Semaphore' mode and run.",
                fill=MUTED,font=("Segoe UI",11)); return
        val=self.cnt_sem.value; N=self.cnt_sem.capacity
        col=GREEN if val>0 else RED
        # draw N slots
        slot_w=50; total_w=N*slot_w+(N-1)*8
        sx=W//2-total_w//2
        c.create_text(W//2,22,text=f"Counting Semaphore — {val}/{N} slots available",
                      fill=col,font=("Segoe UI",10,"bold"))
        used=N-val
        for i in range(N):
            x=sx+i*(slot_w+8)
            fill=blend(RED,0.5) if i<used else blend(GREEN,0.4)
            outline=RED if i<used else GREEN
            c.create_rectangle(x,36,x+slot_w,74,fill=fill,outline=outline,width=2)
            c.create_text(x+slot_w//2,55,
                text="BUSY" if i<used else "FREE",
                fill=RED if i<used else GREEN,font=("Segoe UI",7,"bold"))
        # processes in CS
        in_cs=[p for p in self.processes if p.state==State.CRITICAL]
        c.create_text(W//2,92,text="In Critical Section:",fill=MUTED,font=("Segoe UI",8,"italic"))
        for i,p in enumerate(in_cs):
            px2=W//2-(len(in_cs)-1)*55+i*110
            c.create_rectangle(px2-40,102,px2+40,126,
                               fill=blend(p.color),outline=p.color,width=2)
            c.create_text(px2,114,text=p.name,fill=p.color,font=("Segoe UI",9,"bold"))
        # wait queue
        wq=[p for p in self.processes if p.state==State.WAITING]
        c.create_text(W//2,145,text=f"Wait Queue ({len(wq)} blocked):",
                      fill=MUTED,font=("Segoe UI",8,"italic"))
        for i,p in enumerate(wq):
            qx=W//2-(len(wq)-1)*55+i*110
            c.create_rectangle(qx-40,158,qx+40,182,
                               fill=blend(YELLOW,0.3),outline=YELLOW,width=1)
            c.create_text(qx,170,text=p.name,fill=YELLOW,font=("Segoe UI",9,"bold"))
        # key difference note
        c.create_text(W//2,H-20,
            text=f"Unlike Binary (max 1), Counting allows {N} simultaneous — one per resource slot",
            fill=MUTED,font=("Segoe UI",8))

    
    #  DRAW: PETERSON
    
    def _draw_peterson(self):
        c=self.cv_pet; c.delete("all")
        W=c.winfo_width() or 300; H=c.winfo_height() or 300
        mode=self.current_mode.get()
        if mode!="peterson":
            c.create_text(W//2,H//2,
                text="Select Peterson mode\n& add exactly 2 processes.",
                fill=MUTED,font=("Segoe UI",10),justify=tk.CENTER); return
        procs=self.processes[:2]
        cols=[p.color for p in procs] if len(procs)==2 else [ACCENT,ORANGE]
        names=[p.name for p in procs] if len(procs)==2 else ["P1","P2"]
        while len(names)<2: names.append(f"P{len(names)+1}")
        while len(cols)<2: cols.append(MUTED)
        f0,f1=self.peterson.flag[0],self.peterson.flag[1]
        turn=self.peterson.turn
        bw,bh=110,42
        for i,(nm,col) in enumerate(zip(names,cols)):
            bx=18+i*(W-bw-36)
            c.create_rectangle(bx,18,bx+bw,18+bh,
                               fill=blend(col),outline=col,width=2)
            c.create_text(bx+bw//2,39,text=nm,fill=col,font=("Segoe UI",10,"bold"))
        for i,(flag,col) in enumerate(zip([f0,f1],cols)):
            fx=18+i*(W-bw-36)+bw//2
            c.create_text(fx,82,text=f"flag[{i}]",fill=MUTED,font=("Consolas",9))
            c.create_text(fx,100,text=str(flag).upper(),
                          fill=GREEN if flag else RED,font=("Consolas",12,"bold"))
        c.create_text(W//2,130,
            text=f"turn = {turn}  →  {names[turn] if turn<len(names) else '?'}",
            fill=cols[turn] if turn<len(cols) else MUTED,font=("Consolas",11,"bold"))
        in_cs=[p for p in self.processes if p.state==State.CRITICAL]
        c.create_text(W//2,158,
            text=f"CS: {', '.join(p.name for p in in_cs) if in_cs else 'empty'}",
            fill=YELLOW if in_cs else MUTED,font=("Segoe UI",10))
        bwp=[p for p in self.processes if p.state==State.WAITING]
        if bwp:
            c.create_text(W//2,180,
                text=f"Busy-waiting: {', '.join(p.name for p in bwp)}",
                fill=YELLOW,font=("Segoe UI",9))
        for i,(txt,col) in enumerate([("✓ Mutual Exclusion",GREEN),
                                       ("✓ Progress",GREEN),
                                       ("✓ Bounded Waiting",GREEN)]):
            c.create_text(W//2,212+i*20,text=txt,fill=col,font=("Segoe UI",9))

    #  DRAW: MUTEX

    def _draw_mutex(self):
        c=self.cv_mtx; c.delete("all")
        W=c.winfo_width() or 600; H=c.winfo_height() or 280
        mode=self.current_mode.get()
        if mode!="mutex":
            c.create_text(W//2,H//2,
                text="Select 'Mutex Lock' mode and run.",
                fill=MUTED,font=("Segoe UI",11)); return
        locked=self.mutex.locked
        col=RED if locked else GREEN
        # lock icon area
        bx,by=W//2,60
        c.create_rectangle(bx-50,by-30,bx+50,by+30,
                           fill=blend(col),outline=col,width=3)
        c.create_text(bx,by-10,text="MUTEX",fill=MUTED,font=("Segoe UI",9))
        c.create_text(bx,by+12,
            text="🔒 LOCKED" if locked else "🔓 UNLOCKED",
            fill=col,font=("Segoe UI",11,"bold"))
        owner_pid=self.mutex.owner
        owner_name="—"
        for p in self.processes:
            if p.pid==owner_pid: owner_name=p.name
        c.create_text(W//2,105,
            text=f"Owner: {owner_name}",
            fill=PINK,font=("Segoe UI",10,"bold"))
        # wait queue
        wq=[p for p in self.processes if p.state==State.WAITING]
        c.create_text(W//2,130,text=f"Wait Queue ({len(wq)})",
                      fill=MUTED,font=("Segoe UI",9,"italic"))
        for i,p in enumerate(wq):
            qx=W//2-(len(wq)-1)*55+i*110
            c.create_rectangle(qx-40,142,qx+40,166,
                               fill=blend(p.color),outline=p.color,width=2)
            c.create_text(qx,154,text=p.name,fill=p.color,font=("Segoe UI",9,"bold"))
        # CS
        c.create_line(W//2,92,W//2,188,fill=PINK,width=2,arrow=tk.LAST,dash=(5,3))
        c.create_rectangle(W//2-85,190,W//2+85,238,
            fill=CARD2,
            outline=YELLOW if any(p.state==State.CRITICAL for p in self.processes) else BORDER,
            width=2)
        c.create_text(W//2,208,text="CRITICAL SECTION",fill=YELLOW,font=("Segoe UI",9,"bold"))
        ins=[p for p in self.processes if p.state==State.CRITICAL]
        c.create_text(W//2,226,
            text=", ".join(p.name for p in ins) if ins else "—",
            fill=GREEN if ins else MUTED,font=("Segoe UI",10,"bold"))
        # difference note
        c.create_text(W//2,H-14,
            text="Key: only the owner process can release — unlike semaphore",
            fill=MUTED,font=("Segoe UI",8))

    
    #  DRAW: SIDE METER
    
    def _draw_meter(self):
        c=self.cv_meter; c.delete("all")
        W=c.winfo_width() or 260; mode=self.current_mode.get()
        if mode=="binary":
            val=self.bin_sem.value; col=GREEN if val>0 else RED
            c.create_text(8,20,text="Binary S =",fill=MUTED,font=("Segoe UI",10,"bold"),anchor=tk.W)
            c.create_text(98,20,text=str(val),fill=col,font=("Segoe UI",20,"bold"),anchor=tk.W)
            wq=self.bin_sem.queue[:]
            c.create_text(8,46,text=f"Queue: {wq}",fill=YELLOW,font=("Consolas",8),anchor=tk.W)
        elif mode=="counting":
            val=self.cnt_sem.value; N=self.cnt_sem.capacity
            col=GREEN if val>0 else RED
            c.create_text(8,20,text=f"Count S =",fill=MUTED,font=("Segoe UI",10,"bold"),anchor=tk.W)
            c.create_text(88,20,text=f"{val}/{N}",fill=col,font=("Segoe UI",16,"bold"),anchor=tk.W)
            wq=self.cnt_sem.queue[:]
            c.create_text(8,46,text=f"Queue: {wq}",fill=YELLOW,font=("Consolas",8),anchor=tk.W)
        elif mode=="mutex":
            col=RED if self.mutex.locked else GREEN
            c.create_text(8,20,text="Mutex:",fill=MUTED,font=("Segoe UI",10,"bold"),anchor=tk.W)
            c.create_text(70,20,text="LOCKED" if self.mutex.locked else "FREE",
                          fill=col,font=("Segoe UI",14,"bold"),anchor=tk.W)
            c.create_text(8,46,text=f"Queue: {self.mutex.queue}",
                          fill=YELLOW,font=("Consolas",8),anchor=tk.W)
        elif mode=="peterson":
            c.create_text(8,20,text="Peterson:",fill=MUTED,font=("Segoe UI",10,"bold"),anchor=tk.W)
            c.create_text(8,40,
                text=f"flag={self.peterson.flag}  turn={self.peterson.turn}",
                fill=ORANGE,font=("Consolas",8),anchor=tk.W)
        else:
            c.create_text(8,30,text="No sync — race condition mode",
                          fill=RED,font=("Segoe UI",9),anchor=tk.W)

    
    #  DRAW: COMPARISON

    def _draw_cmp(self):
        c=self.cv_cmp; c.delete("all")
        W=c.winfo_width() or 660; H=c.winfo_height() or 360
        if not self.cmp_results:
            c.create_text(W//2, H//2-30,
                text="No simulations run yet",
                fill=ACCENT, font=("Segoe UI",14,"bold"))
            c.create_text(W//2, H//2+5,
                text="Run one or more simulations first, then click '📊 Compare All Modes'.",
                fill=MUTED, font=("Segoe UI",10))
            c.create_text(W//2, H//2+28,
                text="Only the modes you actually ran will appear here.",
                fill=MUTED, font=("Segoe UI",10))
            return

        # Build ordered list of only modes that were run
        order  = ["none","binary","counting","peterson","mutex"]
        labels_map = {
            "none":     "No Sync",
            "binary":   "Binary\nSemaphore",
            "counting": "Counting\nSemaphore",
            "peterson": "Peterson's\nAlgo",
            "mutex":    "Mutex\nLock",
        }
        colors_map = {
            "none":RED,"binary":CYAN,"counting":GREEN,
            "peterson":ORANGE,"mutex":PINK
        }
        run_modes = [m for m in order if m in self.cmp_results]
        n_modes   = len(run_modes)

        # Title
        c.create_text(W//2, 18,
            text=f"Synchronisation Comparison  —  {n_modes} Mode{'s' if n_modes!=1 else ''} You Ran",
            fill="#1f2937", font=("Segoe UI",11,"bold"))
        c.create_text(W//2, 36,
            text="Results from your actual simulations — processes and burst times as you set them",
            fill=MUTED, font=("Segoe UI",8,"italic"))

        if n_modes == 0:
            return

        col_w   = W // (n_modes+1)
        bw      = min(80, col_w - 20)
        base_y  = H - 100
        max_bh  = base_y - 60

        # Find max counter across all run modes for scaling
        max_val = max(self.cmp_results[m]["counter"] for m in run_modes)
        max_val = max(max_val, 1)

        # Expected counter = max processes used across runs
        expected = max(self.cmp_results[m].get("procs", 2) for m in run_modes)

        # Expected line
        exp_h = int((expected / max(expected,1)) * max_bh * 0.7)
        exp_y = base_y - exp_h
        c.create_line(col_w//2, exp_y, W - col_w//2, exp_y,
                      fill=BORDER, width=1, dash=(6,4))
        c.create_text(col_w//2 - 4, exp_y,
                      text=f"Expected\ncounter={expected}",
                      fill=MUTED, font=("Segoe UI",7),
                      anchor=tk.E, justify=tk.RIGHT)

        for i, mode in enumerate(run_modes):
            r     = self.cmp_results[mode]
            val   = r["counter"]
            races = r["races"]
            procs = r.get("procs", 2)
            col   = colors_map[mode]
            lbl   = labels_map[mode]
            bx    = col_w * (i+1)

            # Bar
            act_h = max(int((val / max(expected,1)) * max_bh * 0.7), 8)
            bar_y1 = base_y - act_h

            c.create_rectangle(bx-bw//2+2, bar_y1, bx+bw//2-2, base_y,
                               fill=blend(col,0.45), outline=col, width=2)

            # Counter value inside bar
            c.create_text(bx, bar_y1 + act_h//2,
                          text=str(val),
                          fill=col, font=("Segoe UI",16,"bold"))

            # Processes used label above bar
            c.create_text(bx, bar_y1-14,
                          text=f"{procs} process{'es' if procs!=1 else ''}",
                          fill=MUTED, font=("Segoe UI",7))

            # Race badge
            badge_col = RED if races > 0 else GREEN
            badge_txt = f"⚠ {races} race{'s' if races!=1 else ''}!" if races > 0 else "✓ No races"
            c.create_rectangle(bx-44, base_y+6, bx+44, base_y+24,
                               fill=blend(badge_col,0.15), outline=badge_col, width=1)
            c.create_text(bx, base_y+15,
                          text=badge_txt,
                          fill=badge_col, font=("Segoe UI",8,"bold"))

            # Mode label
            for j, line in enumerate(lbl.split("\n")):
                c.create_text(bx, base_y+32+j*14,
                              text=line,
                              fill=col, font=("Segoe UI",9,"bold"))

            # Verdict
            verdict = "✓  SAFE"  if races == 0 else "✗  UNSAFE"
            v_color = GREEN       if races == 0 else RED
            c.create_text(bx, base_y+68,
                          text=verdict,
                          fill=v_color, font=("Segoe UI",10,"bold"))

        # Footer
        c.create_text(W//2, H-10,
            text="Number inside bar = final counter value  |  SAFE = counter correct & zero races",
            fill=MUTED, font=("Segoe UI",8))


#  ENTRY POINT

if __name__=="__main__":
    app=OSSimulator()
    app.mainloop()
