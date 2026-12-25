"""
Piano Coach: a desktop app for practicing piano with your MIDI keyboard.

Run it:   python piano_coach_app.py      (or double-click "Piano Coach.bat")

It uses the other scripts in this folder:
    midi_recorder.py        reading your keyboard
    sheet_to_reference.py   turning sheet music into a piece you can practice (needs music21)
    practice_coach.py       metronome, grading, trouble spots and drills
    music_view.py           the sheet music, the on-screen keyboard and playing pieces in the app
    take_export.py          your recordings: playing them back and saving them as video or audio
    transpose.py            putting a piece in another key
"""

import ctypes
import json
import os
import queue
import re
import subprocess
import threading
import time
import tkinter as tk
import traceback
from contextlib import redirect_stdout
from datetime import datetime
from io import StringIO
from pathlib import Path
from tkinter import filedialog, messagebox, ttk

import mido

import practice_coach as pc
import struggle_finder as sf
import take_export as te
import transpose as tr
from midi_recorder import RECORDINGS_DIR, is_note_on, note_name
from midi_recorder import save as save_take
from music_view import BUILTIN, MusicPanel, output_kind, output_label, output_ports, play_notes

APP_DIR = Path(__file__).parent
SETTINGS_PATH = APP_DIR / "app_settings.json"
FONT = "Segoe UI"
C = {
    "bg": "#f7f5f0", "panel": "#ffffff", "ink": "#1d2433", "muted": "#6b7280", "line": "#ddd8cc",
    "accent": "#2f6f5e", "accent_dark": "#235446", "accent_off": "#9fbcb2", "dim": "#e2ded4",
    "downbeat": "#d9822b", "good": "#3a9d6a", "warn": "#e2a93b", "bad": "#d1495b", "none": "#e9e6df",
    "tour": "#fff6d6", "tour_line": "#e0a024",
}
TEMPO_NAMES = [(60, "Largo: very slow"), (76, "Adagio: slow"), (108, "Andante: walking pace"),
               (120, "Moderato: moderate"), (168, "Allegro: fast"), (10_000, "Presto: very fast")]


# ================================================================ small helpers

def load_settings():
    try:
        return json.loads(SETTINGS_PATH.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def get_int(var, default):
    try:
        return int(var.get())
    except (tk.TclError, ValueError):
        return default


TEMPO_MIN, TEMPO_MAX = 20, 260  # BPM you can choose for practice and drills


def tempo_in(var):
    """The tempo typed in a box, or None if it isn't a usable number of BPM (yet)."""
    try:
        bpm = round(float(var.get()))
    except (tk.TclError, ValueError):
        return None
    return bpm if TEMPO_MIN <= bpm <= TEMPO_MAX else None


SMALL_WORDS = {"a", "an", "and", "at", "for", "in", "of", "on", "the", "to"}


def friendly(name):
    """'demo_ode_to_joy_ref' -> 'Demo Ode to Joy'; 'maybe_in_d-flat_major_ref' -> 'Maybe in D♭ major'"""
    base, key = name.removesuffix("_ref"), ""
    m = re.search(r"_in_([a-g])(-flat|-sharp)?_(major|minor)$", base)
    if m:  # a transposed piece
        base = base[:m.start()]
        key = f" in {m[1].upper()}{'♭' if m[2] == '-flat' else '♯' if m[2] == '-sharp' else ''} {m[3]}"
    words = base.replace("_", " ").split()
    return (" ".join(w if i and w in SMALL_WORDS else w[:1].upper() + w[1:] for i, w in enumerate(words))
            or name) + key


def when_text(t):
    """'20 Dec 11:39' (with the year if it isn't this year)."""
    if t is None:
        return ""
    return f"{t.day} {t:%b}" + (f" {t.year}" if t.year != datetime.now().year else "") + f"  {t:%H:%M}"


def drill_label(unit, lo, hi):
    return f"Drill {unit}{'s' if lo != hi else ''} {pc.range_text(lo, hi)}"


def tempo_name(bpm):
    return next(label for limit, label in TEMPO_NAMES if bpm < limit)


def severity_color(value):
    if value is None:
        return C["none"]
    if value < 0.001:
        return C["good"]
    return C["warn"] if value < 0.15 else C["bad"]


def result_severity(res):
    """How much went wrong in each measure of one graded attempt (0 = clean)."""
    errors = {spot: 0.0 for spot in res["notes_per_spot"]}
    for e in res["events"]:
        errors[e["spot"]] = errors.get(e["spot"], 0.0) + pc.ERROR_WEIGHT[e["kind"]]
    for spot, drift in res["spot_offsets"].items():
        if abs(drift) >= pc.DRIFT_MS:
            errors[spot] += 0.5
    return {spot: errors[spot] / max(1, res["notes_per_spot"].get(spot, 1)) for spot in errors}


def is_piece_file(path):
    stem = path.stem
    if stem == "practice_log" or "_practice_" in stem or "_drill_" in stem:
        return False
    if stem.endswith("_ref"):
        return True
    try:
        return "source" in json.loads(path.read_text())
    except (OSError, json.JSONDecodeError):
        return False


def piece_summary(path):
    data = json.loads(path.read_text())
    notes = data.get("notes", [])
    bars = data.get("measures") or []
    hands = sorted({n["hand"] for n in notes if n.get("hand")})
    source = data.get("source")
    return {
        "name": path.stem,
        "notes": len(notes),
        "measures": f"{bars[0]['number']}-{bars[-1]['number']}" if bars else "none",
        "bpm": f"{data['bpm']:g}" if data.get("bpm") else "-",
        "hands": ", ".join(hands) if hands else "-",
        "kind": "Built-in demo" if source == "built-in demo" else "Sheet music" if source else "Recorded",
        "time": data.get("time_signature", ""),
    }


# ================================================================ demo pieces

NOTE_INDEX = {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}


def midi_of(name):
    m = re.fullmatch(r"([A-G])([#b]?)(-?\d)", name)
    return 12 * (int(m.group(3)) + 1) + NOTE_INDEX[m.group(1)] + {"#": 1, "b": -1, "": 0}[m.group(2)]


DEMO_PIECES = {
    "demo_c_major_scale_ref": {
        "bpm": 80,
        "right": [["C4", "D4", "E4", "F4"], ["G4", "A4", "B4", "C5"], ["C5", "B4", "A4", "G4"], ["F4", "E4", "D4", "C4"]],
        "left": [[("C3", 4)], [("G2", 4)], [("C3", 4)], [("G2", 2), ("C3", 2)]],
    },
    "demo_ode_to_joy_ref": {  # Beethoven, public domain
        "bpm": 100,
        "right": [["E4", "E4", "F4", "G4"], ["G4", "F4", "E4", "D4"], ["C4", "C4", "D4", "E4"],
                  [("E4", 1.5), ("D4", 0.5), ("D4", 2)],
                  ["E4", "E4", "F4", "G4"], ["G4", "F4", "E4", "D4"], ["C4", "C4", "D4", "E4"],
                  [("D4", 1.5), ("C4", 0.5), ("C4", 2)]],
        "left": [[("C3", 4)], [("G2", 4)], [("C3", 4)], [("G2", 4)],
                 [("C3", 4)], [("G2", 4)], [("C3", 4)], [("G2", 2), ("C3", 2)]],
    },
}


def write_demo(name, spec):
    spb = 60 / spec["bpm"]
    notes = []
    for hand in ("right", "left"):
        for bar, items in enumerate(spec[hand]):
            beat = bar * 4.0
            for item in items:
                pitch_name, length = (item, 1.0) if isinstance(item, str) else item
                p = midi_of(pitch_name)
                notes.append({"pitch": p, "name": note_name(p), "start": round(beat * spb, 4),
                              "end": round((beat + length) * spb, 4), "duration": round(length * spb, 4),
                              "velocity": 72, "measure": bar + 1, "beat": beat, "quarters": length,
                              "spelled": pitch_name, "hand": hand})
                beat += length
    notes.sort(key=lambda n: (n["start"], n["pitch"]))
    events = [(n["start"], mido.Message("note_on", note=n["pitch"], velocity=72)) for n in notes]
    events += [(n["end"] - 0.001, mido.Message("note_off", note=n["pitch"], velocity=0)) for n in notes]
    events.sort(key=lambda e: e[0])
    save_take(events, name, verbose=False)  # writes the .mid (and a plain .json we replace next)
    info = {"source": "built-in demo", "bpm": spec["bpm"], "tempo_changes": False, "time_signature": "4/4",
            "quarters_per_measure": 4.0, "key_sharps": 0,
            "measures": [{"number": k + 1, "beat": 4.0 * k, "length": 4.0} for k in range(len(spec["right"]))]}
    (RECORDINGS_DIR / f"{name}.json").write_text(json.dumps({**info, "notes": notes}, indent=2))


# ================================================================ widgets

class Tooltip:
    def __init__(self, widget, text):
        self.widget, self.text, self.tip, self.job = widget, text, None, None
        widget.bind("<Enter>", lambda e: self.schedule(), add="+")
        widget.bind("<Leave>", lambda e: self.hide(), add="+")

    def schedule(self):
        self.job = self.widget.after(350, self.show)

    def show(self):
        if self.tip:
            return
        x = self.widget.winfo_rootx() + 12
        y = self.widget.winfo_rooty() + self.widget.winfo_height() + 6
        self.tip = tk.Toplevel(self.widget)
        self.tip.wm_overrideredirect(True)
        self.tip.wm_geometry(f"+{x}+{y}")
        tk.Label(self.tip, text=self.text, justify="left", wraplength=320, bg="#2b3142", fg="white",
                 font=(FONT, 9), padx=10, pady=7).pack()

    def hide(self):
        if self.job:
            self.widget.after_cancel(self.job)
            self.job = None
        if self.tip:
            self.tip.destroy()
            self.tip = None


def help_icon(parent, text):
    icon = ttk.Label(parent, text=" ? ", style="HelpIcon.TLabel", cursor="question_arrow")
    Tooltip(icon, text)
    return icon


class BeatDisplay(ttk.Frame):
    """Circles that light up on each click, plus a big label for the count-in / measure."""

    def __init__(self, parent, show_text=True, compact=False):
        super().__init__(parent)
        self.beats, self.current, self.compact = 4, 0, compact
        self.r, self.gap = (12, 10) if compact else (15, 16)
        self.canvas = tk.Canvas(self, height=48 if compact else 64, bg=C["bg"], highlightthickness=0)
        self.canvas.bind("<Configure>", lambda e: self.draw())
        self.main = self.status = None
        if compact:  # circles on the left, text on the right: saves room for the sheet music
            self.canvas.configure(width=self.circles_width())
            self.canvas.pack(side="left")
            text = ttk.Frame(self)
            text.pack(side="left", fill="x", expand=True, padx=(16, 0))
            self.main = ttk.Label(text, text="Ready", font=(FONT, 17, "bold"))
            self.main.pack(anchor="w")
            self.status = ttk.Label(text, text="", style="Muted.TLabel", justify="left", wraplength=560)
            self.status.pack(anchor="w", fill="x")
            text.bind("<Configure>", lambda e: self.status.configure(wraplength=max(200, e.width - 8)))
            return
        self.canvas.pack(fill="x")
        if show_text:
            self.main = ttk.Label(self, text="Ready", font=(FONT, 24, "bold"), anchor="center")
            self.main.pack(fill="x")
            self.status = ttk.Label(self, text="", style="Muted.TLabel", anchor="center", justify="center",
                                    wraplength=460)
            self.status.pack(fill="x", pady=(2, 0))

    def circles_width(self):
        return self.beats * (2 * self.r + self.gap) + 10

    def draw(self):
        c = self.canvas
        c.delete("all")
        if self.compact and int(c["width"]) != self.circles_width():
            c.configure(width=self.circles_width())
        r, gap = self.r, self.gap
        width = max(c.winfo_width(), self.circles_width() if self.compact else 200)
        total = self.beats * 2 * r + (self.beats - 1) * gap
        x0 = (r + 6) if self.compact else (width - total) / 2 + r
        y = max(c.winfo_height(), 40) / 2 if self.compact else 32
        for i in range(self.beats):
            on = i + 1 == self.current
            color = (C["downbeat"] if i == 0 else C["accent"]) if on else C["dim"]
            rr = r + (4 if self.compact else 5) if on else r
            x = x0 + i * (2 * r + gap)
            c.create_oval(x - rr, y - rr, x + rr, y + rr, fill=color, outline="")
            c.create_text(x, y, text=str(i + 1), fill="white" if on else C["muted"],
                          font=(FONT, 10 if self.compact else 11, "bold"))

    def show_beat(self, beat, beats, counting_in=False, measure=None):
        self.beats, self.current = beats, beat
        self.draw()
        if not self.main:
            return
        if counting_in:
            self.main.config(text=f"Count-in   {beat}", foreground=C["downbeat"])
            self.status.config(text="Listen to the clicks. Start playing on the next beat 1.")
        elif beat == 1:
            self.main.config(text=f"Measure {measure}" if measure is not None else "Finish up",
                             foreground=C["accent"])
            self.status.config(text="Play along with the clicks." if measure is not None else "Last notes...")

    def set_status(self, text, main=None):
        if self.status:
            self.status.config(text=text)
        if main and self.main:
            self.main.config(text=main, foreground=C["ink"])

    def reset(self, main="Ready", status="", beats=None):
        self.current = 0
        if beats:
            self.beats = beats
        self.draw()
        if self.main:
            self.main.config(text=main, foreground=C["ink"])
            self.status.config(text=status)


class HeatStrip(tk.Canvas):
    """One colored box per measure: green = clean, yellow = small problems, red = big problems."""
    BOX, GAP = 34, 5

    def __init__(self, parent, on_click=None, empty_text="Nothing yet"):
        super().__init__(parent, height=self.BOX, bg=C["bg"], highlightthickness=0,
                         cursor="hand2" if on_click else "")
        self.on_click, self.empty_text = on_click, empty_text
        self.spots, self.values, self.boxes = [], {}, []
        self.bind("<Configure>", lambda e: self.draw())
        self.bind("<Button-1>", self.click)

    def set(self, spots, values):
        self.spots, self.values = list(spots), values
        self.draw()

    def draw(self):
        self.delete("all")
        self.boxes = []
        step = self.BOX + self.GAP
        per_row = max(1, (max(self.winfo_width(), 100) + self.GAP) // step)
        rows = max(1, -(-len(self.spots) // per_row))
        if int(self["height"]) != rows * step - self.GAP:
            self.configure(height=rows * step - self.GAP)
        if not self.spots:
            self.create_text(2, self.BOX / 2, anchor="w", text=self.empty_text, fill=C["muted"], font=(FONT, 10))
            return
        for k, spot in enumerate(self.spots):
            row, col = divmod(k, per_row)
            x, y = col * step, row * step
            value = self.values.get(spot)
            color = severity_color(value)
            self.create_rectangle(x, y, x + self.BOX, y + self.BOX, fill=color, outline="")
            text_color = C["ink"] if color in (C["none"], C["warn"]) else "white"
            self.create_text(x + self.BOX / 2, y + self.BOX / 2, text=str(spot), fill=text_color,
                             font=(FONT, 9, "bold"))
            self.boxes.append((x, y, spot))

    def click(self, event):
        for x, y, spot in self.boxes:
            if self.on_click and x <= event.x <= x + self.BOX and y <= event.y <= y + self.BOX:
                self.on_click(spot)


def legend(parent, labels=("clean", "small problems", "needs work", "not played")):
    frame = ttk.Frame(parent)
    for color, text in zip((C["good"], C["warn"], C["bad"], C["none"]), labels):
        if not text:
            continue
        swatch = tk.Canvas(frame, width=12, height=12, bg=C["bg"], highlightthickness=0)
        swatch.create_rectangle(0, 0, 12, 12, fill=color, outline="")
        swatch.pack(side="left", padx=(0, 4))
        ttk.Label(frame, text=text, style="Muted.TLabel").pack(side="left", padx=(0, 12))
    return frame


class ProgressChart(tk.Canvas):
    def __init__(self, parent):
        super().__init__(parent, height=190, bg=C["panel"], highlightthickness=1, highlightbackground=C["line"])
        self.attempts = []
        self.bind("<Configure>", lambda e: self.draw())

    def set(self, attempts):
        self.attempts = attempts[-40:]
        self.draw()

    def draw(self):
        self.delete("all")
        w, h = max(self.winfo_width(), 200), max(self.winfo_height(), 120)
        left, right, top, bottom = 40, 14, 14, 26
        for pct in (0, 50, 75, 100):
            y = top + (1 - pct / 100) * (h - top - bottom)
            self.create_line(left, y, w - right, y, fill=C["dim"], dash=(2, 3) if pct in (50, 75) else ())
            self.create_text(left - 6, y, text=f"{pct}%", anchor="e", fill=C["muted"], font=(FONT, 8))
        if not self.attempts:
            self.create_text(w / 2, h / 2, text="Your scores will show up here after you practice.",
                             fill=C["muted"], font=(FONT, 10))
            return
        n = len(self.attempts)
        span = w - left - right

        def point(i, a):
            x = left + (span / 2 if n == 1 else i * span / (n - 1))
            return x, top + (1 - a["score"]) * (h - top - bottom)

        pts = [point(i, a) for i, a in enumerate(self.attempts)]
        if n > 1:
            self.create_line(*[v for p in pts for v in p], fill=C["accent"], width=2, smooth=False)
        for (x, y), a in zip(pts, self.attempts):
            color = C["downbeat"] if a.get("mode") == "drill" else C["accent"]
            self.create_oval(x - 4, y - 4, x + 4, y + 4, fill=color, outline="white")
        for i in {0, n - 1}:
            when = datetime.fromisoformat(self.attempts[i]["time"]).strftime("%b %d")
            self.create_text(pts[i][0], h - 10, text=when, fill=C["muted"], font=(FONT, 8),
                             anchor="w" if i == 0 and n > 1 else "e" if n > 1 else "center")


class ReportView(ttk.Frame):
    """Read-only formatted text with an optional scrollbar and embedded buttons."""

    def __init__(self, parent, height=10):
        super().__init__(parent)
        self.text = tk.Text(self, wrap="word", height=height, bg=C["panel"], fg=C["ink"], relief="flat",
                            padx=14, pady=10, font=(FONT, 10), highlightthickness=1,
                            highlightbackground=C["line"], cursor="arrow", spacing2=2)
        bar = ttk.Scrollbar(self, orient="vertical", command=self.text.yview)
        self.text.configure(yscrollcommand=bar.set)
        self.text.pack(side="left", fill="both", expand=True)
        bar.pack(side="right", fill="y")
        t = self.text
        t.tag_configure("h1", font=(FONT, 16, "bold"), spacing1=4, spacing3=6)
        t.tag_configure("h", font=(FONT, 11, "bold"), spacing1=10, spacing3=3)
        t.tag_configure("bold", font=(FONT, 10, "bold"))
        t.tag_configure("muted", foreground=C["muted"])
        t.tag_configure("good", foreground=C["good"], font=(FONT, 10, "bold"))
        t.tag_configure("bad", foreground=C["bad"])
        t.tag_configure("bullet", lmargin1=16, lmargin2=32)
        t.tag_configure("tip", lmargin1=32, lmargin2=32, foreground=C["muted"], spacing3=4)
        t.tag_configure("code", font=("Consolas", 10), background="#f0eee8")
        t.configure(state="disabled")

    def clear(self):
        self.text.configure(state="normal")
        self.text.delete("1.0", "end")
        self.text.configure(state="disabled")

    def add(self, text, *tags):
        self.text.configure(state="normal")
        self.text.insert("end", text, tags)
        self.text.configure(state="disabled")

    def add_rich(self, text, *tags):
        """Insert text with **bold** and `code` spans."""
        for part in re.split(r"(\*\*[^*]+\*\*|`[^`]+`)", text):
            if part.startswith("**"):
                self.add(part[2:-2], "bold", *tags)
            elif part.startswith("`"):
                self.add(part[1:-1], "code", *tags)
            elif part:
                self.add(part, *tags)

    def add_button(self, text, command):
        self.text.configure(state="normal")
        button = ttk.Button(self.text, text=text, command=command, style="Small.TButton", cursor="hand2")
        self.text.window_create("end", window=button, padx=2, pady=4)
        self.text.configure(state="disabled")

    def markdown(self, source):
        """Tiny markdown: '# ', '## ', '- ', '1. ', **bold**, `code`."""
        for line in source.strip("\n").split("\n"):
            if line.startswith("# "):
                self.add(line[2:] + "\n", "h1")
            elif line.startswith("## "):
                self.add(line[3:] + "\n", "h")
            elif line.startswith("- "):
                self.add_rich("•  " + line[2:] + "\n", "bullet")
            elif re.match(r"\d+\. ", line):
                self.add_rich(line + "\n", "bullet")
            else:
                self.add_rich(line + "\n")
        self.text.yview_moveto(0)


# ================================================================ guided tour

TOUR_STEPS = [
    ("Home", None, "Welcome to Piano Coach!",
     "This quick tour shows you around. It takes about a minute. Use Next and Back, "
     "or Skip if you'd rather explore on your own. You can restart it any time from the Help tab."),
    ("Home", "keyboard", "1. Your keyboard",
     "Connect your digital piano or MIDI keyboard with a USB cable. It shows up here with a green dot. "
     "Click Test and press any key to check that the coach can hear it."),
    ("Home", "piece", "2. The piece you're practicing",
     "Pick what to practice here. Two demos are included: a C major scale and Ode to Joy. "
     "Every tab works on this piece."),
    ("Pieces", "import", "3. Add your own music",
     "Import sheet music (MusicXML from MuseScore works best), or record a piece by playing it yourself. "
     "Your pieces appear in the list on the left."),
    ("Learn", "learn_setup", "4. Learn the notes",
     "New piece? Start here. The keys to press light up, and the coach waits until you play the right ones. "
     "A wrong note means you play it again. No metronome, no rush."),
    ("Practice", "practice_setup", "5. Choose what to practice",
     "Pick the measures, which hand, and the tempo. Starting slow (50 to 75% of the full tempo) makes "
     "learning much faster."),
    ("Practice", "practice_music", "6. Read along",
     "This is the music you chose, with a piano keyboard underneath. The keys to press light up: blue for the "
     "right hand, purple for the left, lighter for what comes next. Click ▶ Listen to hear it first, or click "
     "any note (or use the ← → keys) to step through it."),
    ("Practice", "practice_now", "7. Play along",
     "Press Start. You'll hear a count-in (1 2 3 4). The circles show each beat, with beat 1 in orange. "
     "Then play along with the clicks. Keys turn green when you play the right note and red for a wrong one."),
    ("Practice", "practice_result", "8. See what went wrong",
     "Afterwards the notes are colored: green is right, red is wrong or missed, orange is early, late or a "
     "pause. Hover over a note for details. Feedback has your score and a strip of measures: click one to "
     "drill it."),
    ("Trouble spots", "trouble_list", "9. Find the cause",
     "Trouble spots looks at all your recent attempts and finds the measures that keep going wrong. "
     "It also tells you why: a wrong sharp or flat, dropped chord notes, pausing before a hand shift, rushing..."),
    ("Drill", "drill_setup", "10. Drill it",
     "A drill repeats one tricky spot. Get 3 clean runs in a row and the tempo goes up 5 BPM, until you "
     "reach the full tempo. Press the Space bar to start each run."),
    ("Metronome", "metronome", "11. A plain metronome",
     "For warming up or any other practice. Tap the Tap button in rhythm to set the tempo."),
    ("Help", "help", "12. Help is always here",
     "Every feature is explained in Help, with tips and fixes for common problems. Try this now: choose "
     "the demo C major scale, right hand only, 60 BPM, and press Start on the Practice tab. Have fun!"),
]


class Tour:
    def __init__(self, app):
        self.app, self.i = app, 0
        self.win = tk.Toplevel(app.root)
        self.win.title("Piano Coach tour")
        self.win.transient(app.root)
        self.win.resizable(False, False)
        self.win.configure(bg=C["tour"])
        self.win.protocol("WM_DELETE_WINDOW", self.finish)
        body = ttk.Frame(self.win, style="Tour.TFrame", padding=18)
        body.pack(fill="both", expand=True)
        self.step = ttk.Label(body, style="TourMuted.TLabel")
        self.step.pack(anchor="w")
        self.title = ttk.Label(body, style="TourTitle.TLabel")
        self.title.pack(anchor="w", pady=(2, 6))
        self.body = ttk.Label(body, style="Tour.TLabel", wraplength=380, justify="left")
        self.body.pack(anchor="w", fill="x")
        buttons = ttk.Frame(body, style="Tour.TFrame")
        buttons.pack(fill="x", pady=(14, 0))
        ttk.Button(buttons, text="Skip tour", command=self.finish).pack(side="left")
        self.next_btn = ttk.Button(buttons, text="Next", style="Accent.TButton", command=self.next)
        self.next_btn.pack(side="right")
        self.back_btn = ttk.Button(buttons, text="Back", command=self.back)
        self.back_btn.pack(side="right", padx=6)
        self.win.bind("<Right>", lambda e: self.next())
        self.win.bind("<Left>", lambda e: self.back())
        self.win.bind("<Escape>", lambda e: self.finish())
        self.show()

    def show(self):
        tab, target, title, text = TOUR_STEPS[self.i]
        self.app.nb.select(self.app.tabs[tab])
        self.app.highlight(target)
        self.step.config(text=f"Step {self.i + 1} of {len(TOUR_STEPS)}")
        self.title.config(text=title)
        self.body.config(text=text)
        self.back_btn.state(["disabled"] if self.i == 0 else ["!disabled"])
        self.next_btn.config(text="Finish" if self.i == len(TOUR_STEPS) - 1 else "Next")
        self.win.update_idletasks()
        self.place(self.app.tour_targets.get(target))
        self.win.lift()
        self.win.focus_force()

    def place(self, target):
        root, win = self.app.root, self.win
        rx, ry, rw, rh = root.winfo_rootx(), root.winfo_rooty(), root.winfo_width(), root.winfo_height()
        ww, wh = win.winfo_reqwidth(), win.winfo_reqheight()
        on_right = target is not None and target.winfo_rootx() + target.winfo_width() / 2 > rx + rw / 2
        x = rx + 24 if on_right else rx + rw - ww - 24
        win.geometry(f"+{max(0, x)}+{max(0, ry + rh - wh - 24)}")

    def next(self):
        if self.i == len(TOUR_STEPS) - 1:
            self.finish()
        else:
            self.i += 1
            self.show()

    def back(self):
        if self.i > 0:
            self.i -= 1
            self.show()

    def finish(self):
        self.app.highlight(None)
        self.app.settings["tour_done"] = True
        self.app.save_settings()
        self.win.destroy()
        self.app.tour = None


# ================================================================ help content

HELP_TOPICS = [
    ("Quick start", """
# Quick start
Piano Coach listens to your MIDI keyboard while you play. Then it shows you exactly which measures went wrong, why, and how to fix them.

## Your first practice in 5 steps
1. Connect your keyboard to the computer with a USB cable and turn it on.
2. At the top of the window, check that **Keyboard** has a green dot. Click **Test** and press a key to check that it works.
3. Choose a **Piece**. Two demos are included: a C major scale and Ode to Joy.
4. New piece? Learn the notes first on the **Learn** tab: play the keys that light up, at your own pace.
5. Then on the **Practice** tab, choose the right hand and a slow tempo (60 BPM is a good start). Click **▶ Listen** to hear how it goes, then click **Start**.
6. Listen to the count-in clicks (1 2 3 4), then play along with the clicks. The music and the keyboard on screen show you what to play. Your score appears when the piece ends.

## Then get better at it
- **Trouble spots** shows which measures keep going wrong across all your attempts, and why.
- **Drill** repeats one tricky spot and speeds up as you get it right.
- **Pieces** is where you add your own music.

Click **Take the tour** on the left for a one-minute walk around the app.
"""),
    ("Connecting your keyboard", """
# Connecting your keyboard
Most digital pianos and keyboards have a **USB to Host** port (a square USB-B socket, like on a printer). Connect it to your computer with a USB cable. Older keyboards with round 5-pin MIDI sockets need a USB-MIDI adapter.

## Checking it works
1. Turn the keyboard on. It should appear under **Keyboard** at the top with a green dot. If it doesn't, click the refresh button.
2. Click **Test** and press any key within 10 seconds. You should see the name of the note you pressed.

## If it doesn't work
- **No keyboard found:** check the cable and that the keyboard is on, then click refresh. Try another USB port.
- **"Couldn't open the keyboard":** another program is using it. Close music apps (MuseScore, a DAW, piano learning apps, browser tabs that use MIDI), then try again.
- **More than one choice in the list:** pick the one named after your keyboard.
- **Test doesn't hear anything:** make sure the right keyboard is selected. Some keyboards have a setting that turns USB MIDI on or off. Check your keyboard's manual.
"""),
    ("Adding music", """
# Adding music
Open the **Pieces** tab. There are two ways to add a piece.

## 1. Import sheet music (best)
Click **Import sheet music...** and choose a file. The coach then knows every measure, beat and hand, so it can use the metronome and give feedback for each measure.
- **MusicXML** (`.musicxml` or `.mxl`) works best. You can download it free from musescore.com (Download > MusicXML) or export it from the free MuseScore app (File > Export > MusicXML).
- **Best of all: MusicXML + MIDI.** If the site also offers a MIDI download (musescore.com does), save it in the same folder with the same name, e.g. `etude.mxl` and `etude.mid`, then import the `.mxl`. The coach takes the notes and markings from the MusicXML and the exact speed, loudness and pedal from the MIDI, so it plays just like it does on the site. Some MusicXML files (especially from older MuseScore versions) leave out tempo changes, and this fixes that.
- **MIDI** (`.mid`) and **ABC** (`.abc`) files also work on their own.
- **PDF or photo:** this needs the free program Audiveris installed. Or open the PDF in MuseScore (it can import PDFs), check it, and export MusicXML. Reading notes from a picture makes mistakes: the coach fixes a misread clef, puts the hands back together and lists measures with a misread rhythm, but there's no tempo, dynamics or pedal in a scan. Click **Listen** to check the result, and set the tempo yourself.

After an import, a message lists anything worth checking (for example "no tempo in the file").

Import options:
- **Hands:** import both hands, or only the right hand (top staff) or the left hand (bottom staff).
- **Measures:** import only part of the piece, for example measures 1 to 8.
- **Tempo:** use the tempo printed in the score, or choose your own.
- **Play repeats:** follow repeat signs, so the coach expects the music in the order you actually play it.

Importing needs the music21 library. If you see an error about it, run `pip install music21` in a terminal.

## 2. Record a piece by playing it
Type a name, click **Record**, and play the piece the way it should sound. Recording stops 4 seconds after you finish. The coach uses your recording as the correct version.
A recorded piece doesn't know where the measures and beats are. So it's split into **sections** of 8 notes, and you practice it without the metronome.

## Managing pieces
- **Listen** plays the piece right here in the app. It switches to the Practice tab so you can watch the music and the keys as it plays. Click **■ Stop** to stop it.
- **Transpose...** puts the piece in another key. Choose the key it's in (the coach finds it for you from the key signature and the notes) and the key you want, then **Closest**, **Higher** or **Lower**. Every note moves by the same amount, and sharps and flats are written the way the new key writes them. It's saved as a new piece, such as *Maybe - Yiruma in C major*, so the original and its practice history stay as they are.
- **Your recordings...** lists every time you played the piece: listen to any of them, or save one as a video or audio file. See **Your recordings**.
- **Delete** removes the piece (your practice history stays).

Pieces imported with an older version of the app still work. Import them again to get sharps and flats spelled the way the sheet music writes them.
"""),
    ("Learning a piece", """
# Learning a piece
The **Learn** tab is the place to start with a new piece. There's no metronome and no rush: the coach waits for you.
1. Choose the measures and the hand. A few measures with one hand is a good start.
2. Click **Start learning** (or press the Space bar).
3. Play the notes that light up on the keyboard. When you get them right, the next notes light up.
4. Play a wrong note and you have to play it again. Choose **Start the measure over** if you'd rather redo the whole measure.

## Colors
- On the keyboard: **blue** (right hand) and **purple** (left hand) are the keys to press now. Keys turn **green** when you press a right one and **red** for a wrong one.
- On the music: notes turn **green** when you got them right the first time, and **red** when they needed another try.

At the end you see how many wrong notes you played and where. Click **Learn measures ...** to go over just those.

## Test yourself
Tick **Test myself** to read the notes from the music without the keys lighting up. The keys only light up after a mistake, as a hint. When you can get through it all green, move on to the **Practice** tab and play it with the metronome.

**▶ Listen** plays the chosen measures at 75% speed, so you know how they should sound.
"""),
    ("Practicing", """
# Practicing
On the **Practice** tab:
1. **What to practice:** the whole piece, or a range of measures. Choose both hands or one hand.
2. **Tempo:** in BPM (beats per minute). Type it, use the arrows or drag the slider (20 to 260). The score's tempo is shown next to it. Start at 50 to 75% of it. The buttons set those speeds for you. The tempo you set is remembered for each piece.
3. **Play along with the metronome:** keep this on to check your timing.
4. Click **▶ Listen** (above the music) to hear it at your tempo first, if you like.
5. Click **Start**.

The music and the keyboard on the right show what to play, and follow along as you play. See **Sheet music & keyboard**.

## With the metronome
You'll hear a **count-in**: one bar of clicks (you can choose more). Start playing on the next beat 1. The first beat of every bar sounds higher and its circle lights up orange. The big label shows which measure you should be playing.
Recording stops by itself one bar after the end, or you can click **Stop**.

## Without the metronome
Play at your own pace. Recording starts on your first note and stops 4 seconds after you stop playing. Only your notes and big pauses are checked, not your timing. This is good when you're still learning the notes. The keyboard waits for you: the next keys light up once you've played the current ones.

Every attempt is recorded. Click **Listen to my take** (under **Feedback**) to hear yourself, as loud and soft as you played and with your pedal. **Save as video / audio** saves it as a file. See **Your recordings**.
"""),
    ("Sheet music & keyboard", """
# Sheet music & keyboard
The **Practice**, **Drill** and **Learn** tabs show the music you're about to play, with a piano keyboard underneath. Switch between **Music** and **Feedback** (or **Runs**) at the top. On the music, choose **Sheet music** or **Falling notes** (see below).

## Before you play
- Click **▶ Listen** to hear the chosen measures at your practice tempo. The keys light up as each note sounds, and a line moves through the music. Click **■ Stop** to stop.
- Click any note, or press the **← →** arrow keys, to step through the music one chord at a time. The keyboard shows which keys to press, and the line under the music names the notes.
- **Blue** keys are for the right hand and **purple** keys for the left. **Lighter** keys show what comes next.
- If you practice one hand, the other hand's notes are grey.
- **−** and **+** make the music smaller or bigger.
- Pieces imported from a MusicXML file also show their markings: dynamics (**p**, **f**...), crescendo and diminuendo hairpins, words like *dolce*, pedal marks, slurs, and staccato, accent and fermata marks. Pieces imported before this was added need to be imported again to show them.
- **Listen** plays the dynamics (for both hands), hairpins, *cresc.* and *dim.*, accents, staccato, rolled chords and the **pedal**. It follows the tempo changes saved in the file.
- Where the music says *sempre Ped.* (keep pedalling), or a pedal line lasts for many measures, Listen changes the pedal where the harmony changes, like a pianist would. Music with no pedal marks at all gets automatic pedal too.
- **Sound:** *Piano (built-in)* is a real piano sound, played through your computer's speakers. *Computer speakers* is Windows' own simple piano, which the app plays louder. *Keyboard* plays through your digital piano (turn its volume up). If *Piano (built-in)* isn't in the list, see **Better piano sound** in Problems.

## Falling notes
Click **Falling notes** (above the music) to see the notes fall onto the keyboard instead of sheet music. Click **Sheet music** to go back. Your choice is used on every tab and remembered.
- Each note falls in line with its key and reaches the keyboard at the moment it should be played. **Taller** notes are held longer.
- **Blue** notes are for the right hand and **purple** for the left. Notes being played light up and glow on the line above the keys. If you practice one hand, the other hand's notes are grey.
- The thin lines across are the start of each measure, with its number on the left.
- **Listen:** the notes fall in time with the music.
- **Practice with the metronome:** the notes fall in time with the clicks. They start coming down during the count-in, so you can see what's first.
- **Without the metronome**, and in **Learn**, the notes wait for you: they slide down to the next chord once you've played the current one.
- Before you play, the **mouse wheel** or the **← →** keys move through the music. Click a note to jump to it.
- **+** makes the notes taller (easier to read). **−** shows more of what's coming.
- After you play, the notes take the colors of how they went (green, red or orange), just like the sheet music.
- When you listen to a recording of yourself, **brighter** notes are ones you played **louder**.
- **Test myself** in Learn always uses the sheet music, because falling notes would show you the keys.

## While you play
- The keys for the next notes light up. A key turns **green** when you press a right note and **red** for a wrong one.
- **Without the metronome** the coach waits for you, so you can learn the notes slowly.
- **With the metronome** a line moves through the music in time with the clicks.

## After you play
The notes are colored by how they went:
- **Green:** right.
- **Red:** wrong or missed. A small red note name shows what you played instead.
- **Orange:** early, late, or you paused before it (two little orange lines).

Hover over a note to see exactly what happened. **Feedback** has your score and the full list.

## Sound
**Sound** (above the music) chooses where Listen plays:
- **Piano (built-in):** a real piano sound through your computer's speakers. It gets brighter as well as louder when a note is played harder, like a real piano.
- **Computer speakers:** Windows' own simple piano sound.
- **Keyboard:** your digital piano's own sound, if it accepts notes from the computer over USB.

Recordings of you always play on **Piano (built-in)** when it's installed (unless you chose your keyboard), because Windows' piano can't play your loudness and pedal properly.

## About the music
The coach draws the music from the notes it knows, so it's simpler than printed music: there are no slurs, fingerings or dynamics. Pieces you recorded yourself don't have written note lengths, so they're shown as noteheads only.
"""),
    ("Reading your results", """
# Reading your results
## The score
- **With the metronome:** 60% comes from notes and 40% from timing.
- **Without it:** notes only.

## Notes
- **Played X instead of Y:** you pressed the wrong key. This counts as one mistake.
- **Missed:** you skipped a note. **In the chord** means it's one note of a chord.
- **Extra note:** you played a note that isn't in the music, often by brushing a nearby key.
- Your hands don't have to be exactly together. Up to 0.3 seconds apart is fine.

## Timing (metronome only)
- **Early / late:** a note more than 0.1 seconds before or after the click.
- **Rushing / dragging:** a whole measure tends to be early or late. That usually means it feels hard.
- **Audio delay:** computers play sounds slightly late. A steady delay of up to 0.12 seconds is removed, so it doesn't count against you.

## Pauses
**Paused ... before** means the gap before a note was much longer than written. Pauses are the best clue to where the music feels hard.

## On the music
After each attempt the notes on the **Music** page are colored: **green** is right, **red** is wrong or missed, **orange** is early, late or a pause. Hover over a note to see what happened.

## The measure strip
On the **Feedback** page there's one box per measure: **green** is clean, **yellow** has small problems, **red** needs work, and **grey** means you didn't play it. Click a box to drill that measure.
"""),
    ("Your recordings", """
# Your recordings
Every time you play on the **Practice** or **Drill** tab, the coach records exactly what you played: every note, how hard you played it, and how you used the pedal (including half pedal, if your keyboard sends it).

## Listen to yourself
- **Listen to my take** (under **Feedback** on the Practice tab) plays your last attempt.
- **Your recordings** (on the **Pieces** tab, or **Save as video / audio** under Feedback) lists every attempt at the current piece: when, what you played, the tempo, your score and how long it was. Choose one and click **Listen**, or double-click it.

It plays on the piano sound, as loud and soft as you played each note, with your pedal. The keys you pressed light up. In **Falling notes**, brighter notes are ones you played louder.

## Save a copy
In **Your recordings**, choose a recording, then a kind of file, and click **Save...**:
- **Video with falling notes (.mp4):** notes fall onto a keyboard and reach it as you played them, with your playing as the sound. Right hand blue, left hand purple. Brighter notes were played louder, and keys you hit harder flash brighter. A bar in the corner shows your pedal. It plays on phones and computers and can be posted online. Making it takes about half as long as the recording.
- **Audio (.mp3):** just the sound, to listen to anywhere.
- **Audio, best quality (.wav):** the same without compression, for editing. A bigger file.
- **MIDI file (.mid):** the notes and the pedal exactly as you played them, to open in music programs such as MuseScore or GarageBand.

Click **Cancel** to stop making a file. When it's done, **Open** plays it and **Show in folder** shows where it is.

Saving video and audio needs the piano sound (see **Better piano sound** in Problems) and PyAV (`pip install av`). MIDI files need nothing extra.
"""),
    ("Trouble spots", """
# Trouble spots
This tab looks at your **last 10 attempts** at the piece, with recent ones counting more. It ranks the measures that keep going wrong and works out the likely cause:
- **Plays X instead of Y:** if it's the same mistake every time, it has become a habit. One key off usually means a missed sharp, flat or natural. Twelve keys off means the right note in the wrong octave.
- **Chord notes get dropped:** practice the chord shape on its own. Place all your fingers, press together, release, repeat.
- **You pause going into this measure:** usually a hand-position change, or not reading ahead. Practice the end of the measure before into the start of this one. That's why the suggested drill sometimes includes the measure before.
- **You rush / slow down here:** count out loud, or practice it slower until it's even.
- **Most mistakes are in one hand:** practice that hand alone first.

Click **Drill** next to a trouble spot to work on it right away.

## Patterns across runs
Click **Patterns across runs** (above the list) for a deeper look. It compares **all your runs** of the piece (up to 30, recent ones counting more) to find what you, in particular, find hard:
- **What trips you up:** every note is tagged with what can make it hard: a big jump, a sharp or flat that isn't in the key signature, a big chord, fast notes, both hands at once, notes far above or below the staff, coming back in after a rest, the first note of a measure, repeated notes. The coach compares how often each kind goes wrong for you with your other notes, and lists the ones that clearly stand out (not chance), with how to practice them. It also tells you when it's only in one hand.
- **Where you struggle:** passages that go wrong in most runs, and which of your weak points they contain.
- **Watch out:** passages you haven't practiced much yet that are full of the kinds of notes that trip you up. Get to them before they become a problem.
- **Notes that keep going wrong:** the exact notes, and what you usually play instead.
- **Hidden slowdowns:** places where you slow down in most runs, even when the notes are right. A sign that your hands or eyes aren't ready for what comes next.
- **Progress:** what's getting better, what isn't (try a different way of practicing it), and where your runs tend to stop.

The measure map then shows the **risk** of each measure: red means likely trouble, also for measures you haven't played yet. Play the piece at least twice to see patterns. The more runs, the more it finds.

## Progress
The chart shows your score for each attempt: green dots for practice runs, orange dots for drill runs. **Clear history** deletes the practice history for this piece only.
"""),
    ("Drills", """
# Drills
A drill repeats one short spot until you can play it cleanly at full speed.
1. Choose the measures, or click **Use my worst spot**, which picks it from your trouble spots.
2. Choose the hand, then the tempo: **Start at** is exactly where the drill starts, and **Goal** is where it ends. Both are remembered for each piece. If you've drilled that spot before, you'll see **Last time on this spot: 55 BPM**; click **Start at 55** to pick up from there.
3. Click **Start drill**, then **Play a run** (or press the **Space bar**) for each try.

## Changing the tempo during a drill
Click **−5** or **+5** next to the tempo at the top, or type a new number in **Start at** or **Goal**. The next run uses the new tempo, and the count of clean runs starts again.

## The rules
- A **clean run** scores 90% or more with no pauses.
- **3 clean runs in a row** raise the tempo by 5 BPM.
- Scoring below 60% **twice** lowers the tempo by 5 BPM, because playing slowly and correctly beats playing fast with mistakes.
- When you reach the target tempo, the drill is done. The coach then suggests connecting the spot to the measures around it.
"""),
    ("Metronome", """
# Metronome
- Set the tempo with the slider or the buttons, or **tap** the Tap button 4 or more times in rhythm.
- Choose the **beats per bar**: 4 for most music, 3 for waltzes, 2 for marches, 6 for some slower pieces in 6/8.
- The first beat of each bar is higher and orange.
- The Italian tempo name (Adagio, Allegro, ...) is shown as a guide.
"""),
    ("Practice tips", """
# Practice tips
- **Slow is fast.** Play slowly enough to play it right. Speed comes from repeating it correctly.
- **Small chunks.** Practice 1 to 4 measures at a time, not the whole piece every time.
- **Hands separately, then together.**
- **3 clean runs before speeding up.** The drill does this for you.
- **Fix habits early.** If the same wrong note keeps coming back, stop and look at the score, then play just that spot slowly 5 times correctly.
- **Practice the joins.** Mistakes often happen moving from one measure to the next. Practice the last beat of one measure into the first beat of the next.
- **Short and often.** 15 to 20 minutes every day beats one long session a week.
- **Listen to yourself.** Use Listen to my take now and then.
"""),
    ("Problems & questions", """
# Problems & questions
## I don't hear the metronome
Check the Windows volume and output device, and that **Click sound** is ticked. The circles always show the beat, even with no sound.

## I don't hear anything when I click Listen
Check that **Sound** (above the music) is set to **Piano (built-in)** or **Computer speakers**, and check the Windows volume. If you chose your keyboard, turn its volume up. Some keyboards only play notes from the computer when a USB MIDI setting is turned on (see your keyboard's manual).

## Better piano sound
Windows' built-in piano (**Computer speakers**) is basic. Two ways to get a better one:
- Choose your **keyboard** under **Sound**: it plays through your digital piano's own piano sound, with the pedal.
- Or add a real piano sound to the app:
  1. In a terminal run `pip install pyfluidsynth`.
  2. Download FluidSynth for Windows (the `win10-x64` zip from github.com/FluidSynth/fluidsynth/releases) and unzip it into a folder called `sound\fluidsynth` next to this app.
  3. Download a free piano SoundFont (a `.sf2` file, for example *Salamander Grand Piano* or *MuseScore_General*) and put it in the `sound` folder.
  4. Restart the app and choose **Piano (built-in)** under **Sound**.

## A piece plays at the wrong speed
Re-import it (pieces imported with older versions of the app used only the first tempo in the file). If it's still off, the file may be missing tempo changes: download the MIDI of the same piece too and put it next to the MusicXML with the same name (see **Adding music**). You can also type a tempo when you import.

## It says I'm late but I'm on the beat
Small audio delays are removed automatically. Bluetooth headphones and speakers add much more delay, so use wired speakers or headphones, or your computer's speakers.

## "This piece has no beat information"
Recorded pieces, and pieces converted with an older version of the converter, don't know where the beats are. Import the sheet music again to use the metronome.

## The measure numbers look off by one
Some pieces start with a short **pickup** measure, which is numbered 0.

## Where are my files?
Everything is in the `recordings` folder next to this app: pieces (`*_ref.json` and `.mid`), your takes, and `practice_log.json`, your practice history. Videos and audio you save go where you choose (your Videos or Music folder at first). Delete `practice_log.json` to start your history fresh.

## Does it use AI?
It doesn't need a trained AI model. It compares each note you play with the music, then looks for patterns in your own practice history. That's more accurate than a model trained without your data, and it can explain why something goes wrong.

## Can I still use the command line?
Yes. `midi_recorder.py`, `sheet_to_reference.py`, `analyze_recordings.py` and `practice_coach.py` all still work on their own. `take_export.py <take> <file.mp4>` saves a recording as a video or audio file, and `transpose.py <piece> "C major"` puts a piece in another key.
"""),
]


# ================================================================ the app

class App:
    def __init__(self, root):
        self.root = root
        root.title("Piano Coach")
        scale = root.winfo_fpixels("1i") / 96  # Windows display scaling (1.25 = 125%)
        width = min(int(1200 * scale), int(root.winfo_screenwidth() * 0.94))
        height = min(int(800 * scale), int(root.winfo_screenheight() * 0.88))
        root.geometry(f"{width}x{height}+{max(0, (root.winfo_screenwidth() - width) // 2)}+20")
        root.minsize(min(width, int(1000 * scale)), min(height, int(680 * scale)))
        root.report_callback_exception = self.report_exception
        self.setup_style()
        self.settings = load_settings()
        self.q = queue.Queue()
        self.stop = threading.Event()
        self.busy = None
        self.session = None
        self.full_ref = None
        self.last_take = None
        self.tour = None
        self.tour_targets = {}
        self.highlighted = None
        self.start_widgets, self.stop_widgets = [], []
        self.pieces = {}
        self.metro_bpm, self.metro_beats, self.taps = 80, 4, []
        self.scale = scale
        self.panels, self.listen_panel, self.view_jobs = [], None, {}
        self.out_var, self.out_ports = tk.StringVar(), {}
        self.tempo_loading = False  # True while a piece's tempos are put in the boxes (not the player's choice)
        self.settings_job = self.drill_tempo_job = None
        self.d_applied, self.d_last_bpm = (None, None), None

        self.build_header()
        self.nb = ttk.Notebook(root)
        self.nb.pack(fill="both", expand=True, padx=16, pady=(4, 16))
        self.tabs = {}
        for name, builder in (("Home", self.build_home), ("Pieces", self.build_pieces), ("Learn", self.build_learn),
                              ("Practice", self.build_practice), ("Trouble spots", self.build_trouble),
                              ("Drill", self.build_drill), ("Metronome", self.build_metronome),
                              ("Help", self.build_help)):
            frame = ttk.Frame(self.nb, padding=16)
            self.nb.add(frame, text=f"  {name}  ")
            self.tabs[name] = frame
            builder(frame)
        self.nb.bind("<<NotebookTabChanged>>", lambda e: self.on_tab())
        root.bind_all("<KeyPress-space>", self.on_space)
        root.bind_all("<KeyPress-Left>", lambda e: self.on_arrow(e, -1))
        root.bind_all("<KeyPress-Right>", lambda e: self.on_arrow(e, 1))
        root.protocol("WM_DELETE_WINDOW", self.on_close)

        self.ensure_demos()
        self.refresh_outputs()
        self.refresh_ports()
        self.refresh_pieces(select=self.settings.get("piece"))
        self.update_controls()
        root.after(20, self.poll)
        root.after(4000, self.auto_refresh_ports)
        if not self.settings.get("tour_done"):
            root.after(700, self.welcome)

    # ------------------------------------------------------------ style
    def setup_style(self):
        style = ttk.Style(self.root)
        style.theme_use("clam")
        self.root.configure(bg=C["bg"])
        style.configure(".", background=C["bg"], foreground=C["ink"], font=(FONT, 10), bordercolor=C["line"],
                        lightcolor=C["bg"], darkcolor=C["line"], troughcolor=C["dim"], focuscolor=C["accent"])
        style.configure("Muted.TLabel", foreground=C["muted"])
        style.configure("H1.TLabel", font=(FONT, 22, "bold"))
        style.configure("H2.TLabel", font=(FONT, 13, "bold"))
        style.configure("Title.TLabel", font=(FONT, 17, "bold"), foreground=C["accent"])
        style.configure("Big.TLabel", font=(FONT, 44, "bold"))
        style.configure("Huge.TLabel", font=(FONT, 60, "bold"), foreground=C["accent"])
        style.configure("HelpIcon.TLabel", foreground="white", background=C["accent_off"], font=(FONT, 8, "bold"))
        style.configure("Dot.TLabel", font=(FONT, 14))
        for name, border, width, label in (("Card", C["line"], 1, C["ink"]), ("Tour", C["tour_line"], 3, C["tour_line"])):
            style.configure(f"{name}.TLabelframe", bordercolor=border, lightcolor=border, darkcolor=border,
                            borderwidth=width, relief="solid")
            style.configure(f"{name}.TLabelframe.Label", foreground=label, font=(FONT, 11, "bold"))
        style.configure("TButton", padding=(12, 6), background="#ece9e1")
        style.map("TButton", background=[("active", "#e0dcd1"), ("disabled", "#f0eee8")])
        style.configure("Small.TButton", padding=(8, 2), font=(FONT, 9))
        style.configure("Accent.TButton", background=C["accent"], foreground="white", font=(FONT, 11, "bold"),
                        padding=(18, 9), bordercolor=C["accent"])
        style.map("Accent.TButton", background=[("disabled", C["accent_off"]), ("active", C["accent_dark"])],
                  foreground=[("disabled", "#eef3f1")])
        style.configure("Stop.TButton", font=(FONT, 11, "bold"), padding=(18, 9))
        style.configure("TNotebook", background=C["bg"], borderwidth=0, tabmargins=(0, 4, 0, 0))
        style.configure("TNotebook.Tab", padding=(10, 7), font=(FONT, 10), background="#ebe8e0")
        style.map("TNotebook.Tab", background=[("selected", C["bg"])], foreground=[("selected", C["accent"])],
                  font=[("selected", (FONT, 10, "bold"))])
        style.configure("Treeview", rowheight=28, background=C["panel"], fieldbackground=C["panel"])
        style.configure("Treeview.Heading", font=(FONT, 10, "bold"), background="#ebe8e0")
        style.map("Treeview", background=[("selected", C["accent"])], foreground=[("selected", "white")])
        style.configure("Tour.TFrame", background=C["tour"])
        style.configure("Tour.TLabel", background=C["tour"], font=(FONT, 10))
        style.configure("TourMuted.TLabel", background=C["tour"], foreground=C["muted"], font=(FONT, 9))
        style.configure("TourTitle.TLabel", background=C["tour"], font=(FONT, 13, "bold"))
        style.configure("Horizontal.TProgressbar", background=C["accent"])
        # Two-way switch (Music | Feedback) made of radio buttons that look like buttons.
        style.configure("Toolbutton", padding=(14, 5), background="#ebe8e0", font=(FONT, 10))
        style.map("Toolbutton", background=[("selected", C["accent"]), ("active", "#e0dcd1")],
                  foreground=[("selected", "white")])
        style.configure("Small.Toolbutton", padding=(9, 2), font=(FONT, 9))  # Sheet music | Falling notes

    def card(self, parent, title, key=None, **kw):
        frame = ttk.Labelframe(parent, text=f" {title} ", style="Card.TLabelframe", padding=14, **kw)
        if key:
            self.tour_targets[key] = frame
        return frame

    def highlight(self, key):
        if self.highlighted is not None:
            self.highlighted.configure(style="Card.TLabelframe")
            self.highlighted = None
        widget = self.tour_targets.get(key)
        if widget is not None:
            widget.configure(style="Tour.TLabelframe")
            self.highlighted = widget

    # ------------------------------------------------------------ plumbing
    def poll(self):
        try:
            while True:
                self.q.get_nowait()()
        except queue.Empty:
            pass
        self.root.after(15, self.poll)

    def ui(self, fn, *args):
        """Run fn on the UI thread (safe to call from worker threads)."""
        self.q.put(lambda: fn(*args))

    def run_bg(self, task, work, done=None):
        """Run work() in a background thread; then done(result) on the UI thread."""
        self.stop.clear()
        self.set_busy(task)

        def runner():
            try:
                result = work()
            except SystemExit as e:
                self.ui(self.finish_bg, None, None, str(e), None)
            except Exception as e:
                self.ui(self.finish_bg, None, None, self.explain_error(e), traceback.format_exc())
            else:
                self.ui(self.finish_bg, done, result, None, None)

        threading.Thread(target=runner, daemon=True).start()

    def finish_bg(self, done, result, error, details):
        self.set_busy(None)
        if error:
            self.fail_task(error, details)
        elif done:
            done(result)

    def fail_task(self, message, details=None):
        """Show an error, and reset anything that was showing a recording in progress."""
        for display in (self.p_beat, self.d_beat):
            if display.main and display.main.cget("text") not in ("Ready",):
                display.reset("Ready")
        for panel in self.panels:
            panel.stop_mode()
        messagebox.showwarning("Piano Coach", message + (f"\n\nDetails:\n{details[-800:]}" if details else ""))

    @staticmethod
    def explain_error(e):
        text = str(e)
        if "open" in text.lower() and ("port" in text.lower() or "midi" in text.lower()):
            return ("Couldn't open the keyboard. Another program may be using it. Close other music apps "
                    "(MuseScore, a DAW, piano apps) and try again.\n\n" + text)
        return f"Something went wrong: {text}"

    def report_exception(self, exc, value, tb):
        messagebox.showerror("Piano Coach", f"Something went wrong: {value}\n\n"
                             + "".join(traceback.format_exception(exc, value, tb))[-1200:])

    def set_busy(self, task):
        self.busy = task
        self.update_controls()

    def update_controls(self):
        busy = self.busy
        for w in self.start_widgets:
            w.state(["disabled"] if busy else ["!disabled"])
        for w in self.stop_widgets:
            w.state(["!disabled"] if busy and busy != "metronome" else ["disabled"])
        playable = self.session is not None and not self.session.done and not busy
        self.d_play.state(["!disabled"] if playable else ["disabled"])
        self.d_end.state(["!disabled"] if self.session is not None and not busy else ["disabled"])
        retempo = self.session is not None and self.session.metronome and not busy
        for w in self.d_tempo_btns:
            w.state(["!disabled"] if retempo else ["disabled"])
        self.m_toggle.config(text="Stop" if busy == "metronome" else "Start")
        self.m_toggle.state(["disabled"] if busy and busy != "metronome" else ["!disabled"])
        for panel in self.panels:
            here = busy == "listen" and self.listen_panel is panel
            panel.listen_btn.config(text="■  Stop" if here else "▶  Listen")
            panel.listen_btn.state(["!disabled"] if here or not busy else ["disabled"])

    def save_settings(self):
        self.settings_job = None
        try:
            SETTINGS_PATH.write_text(json.dumps(self.settings, indent=2))
        except OSError:
            pass

    def save_settings_soon(self):
        """Save the settings once the player stops changing things (e.g. while dragging a slider)."""
        if self.settings_job:
            self.root.after_cancel(self.settings_job)
        self.settings_job = self.root.after(1500, self.save_settings)

    def read_tempo(self, var, title):
        """The tempo in a box, kept within TEMPO_MIN-TEMPO_MAX, or None after saying it isn't a number."""
        try:
            bpm = round(float(var.get()))
        except (tk.TclError, ValueError):
            messagebox.showinfo(title, f"Type the tempo as a number of beats per minute, from {TEMPO_MIN} "
                                       f"to {TEMPO_MAX}. For example: 60.")
            return None
        if not TEMPO_MIN <= bpm <= TEMPO_MAX:
            bpm = min(TEMPO_MAX, max(TEMPO_MIN, bpm))
            var.set(bpm)
        return bpm

    def beat_callback(self, display, panel=None):
        def on_beat(beat, beats, counting_in, measure):
            now = time.perf_counter()
            self.ui(display.show_beat, beat, beats, counting_in, measure)
            if panel:
                self.ui(panel.click, now)
        return on_beat

    def note_callback(self, panel):
        """Light up the keys you press on the on-screen keyboard (and follow along in the music)."""
        def on_note(msg):
            if msg.type in ("note_on", "note_off"):
                self.ui(panel.note_event, is_note_on(msg), msg.note)
        return on_note

    def status_callback(self, display):
        def on_status(text):
            if text.startswith("Recording"):
                self.ui(display.set_status, "Play at your own pace. The keyboard shows what comes next, and "
                                            "it stops 4 seconds after your last note.", "Recording...")
            else:
                self.ui(display.set_status, text, "Your turn")
        return on_status

    def on_close(self):
        self.stop.set()
        self.save_settings()
        self.root.destroy()

    def on_tab(self):
        tab = self.nb.tab(self.nb.select(), "text").strip()
        if tab == "Trouble spots":
            self.refresh_trouble()
        elif tab == "Home":
            self.refresh_home()

    def on_space(self, event):
        widget = event.widget
        if isinstance(widget, (tk.Entry, ttk.Entry, tk.Text, tk.Listbox, ttk.Combobox, ttk.Spinbox, ttk.Button,
                               ttk.Checkbutton, ttk.Radiobutton)):
            return None  # let Space do its normal job there
        tab = self.nb.tab(self.nb.select(), "text").strip()
        if tab == "Drill":
            self.drill_run()
            return "break"
        if tab == "Learn" and not self.busy:
            self.start_learn()
            return "break"
        return None

    def on_arrow(self, event, step):
        """← and → step through the music on the Practice and Drill tabs."""
        if isinstance(event.widget, (tk.Entry, ttk.Entry, tk.Text, tk.Listbox, ttk.Combobox, ttk.Spinbox,
                                     ttk.Notebook, ttk.Scale, ttk.Treeview)):
            return None
        tab = self.nb.tab(self.nb.select(), "text").strip()
        panel = {"Learn": self.l_music, "Practice": self.p_music, "Drill": self.d_music}.get(tab)
        if panel is None:
            return None
        panel.step(step)
        return "break"

    # ------------------------------------------------------------ sound output + music views
    def refresh_outputs(self):
        labels = {}
        for port in output_ports():
            label = output_label(port)
            labels[label if label not in labels else port] = port
        self.out_ports = labels
        for panel in self.panels:
            panel.sound_box["values"] = list(labels)
        wanted = self.settings.get("sound_out")
        current = next((label for label, port in labels.items() if port == wanted), None)
        if current is None and self.out_var.get() in labels:
            current = self.out_var.get()
        builtin = output_label(BUILTIN)
        if current is None or (current == "Computer speakers" and builtin in labels
                               and not self.settings.get("chose_speakers")):
            # default: the SoundFont piano if it's installed, else the computer's own piano sound
            current = builtin if builtin in labels else \
                "Computer speakers" if "Computer speakers" in labels else next(iter(labels), "")
        self.out_var.set(current)

    def output_changed(self):
        self.settings["sound_out"] = self.out_ports.get(self.out_var.get())
        self.settings["chose_speakers"] = (self.out_var.get() == "Computer speakers"
                                           and output_label(BUILTIN) in self.out_ports)
        self.save_settings()

    def require_output(self):
        self.refresh_outputs()
        port = self.out_ports.get(self.out_var.get())
        if not port:
            messagebox.showinfo("No sound", "Couldn't find a way to play sound on this computer.\n\n"
                                "See Help > Sheet music & keyboard.")
        return port

    def make_panel(self, parent, on_listen):
        panel = MusicPanel(parent, scale=self.scale, settings=self.settings, on_listen=on_listen,
                           sound_var=self.out_var, on_sound=self.output_changed, refresh_sounds=self.refresh_outputs,
                           tooltip=Tooltip)
        self.panels.append(panel)
        return panel

    def schedule_view(self, which):
        """Show the chosen measures and hand in the music (after the controls settle)."""
        if self.view_jobs.get(which):
            self.root.after_cancel(self.view_jobs[which])
        self.view_jobs[which] = self.root.after(200, lambda: self.update_view(which))

    def update_view(self, which):
        self.view_jobs[which] = None
        if self.full_ref is None:
            return
        if which == "p":
            spots, hand = self.practice_choice(self.p_mode, self.p_from, self.p_to, self.p_hand)
            self.p_music.set_view(spots, hand)
        elif which == "l":
            spots, hand = self.practice_choice(self.l_mode, self.l_from, self.l_to, self.l_hand)
            self.l_music.set_view(spots, hand)
        else:
            lo, hi = get_int(self.d_from, 1), get_int(self.d_to, 1)
            self.d_music.set_view((min(lo, hi), max(lo, hi)), None if self.d_hand.get() == "all" else self.d_hand.get())
            self.update_drill_last()

    def listen(self, panel, notes, speed, text, follow=True, pedal=None, controls=None, port=None):
        """Play notes (and the pedal) through the chosen sound output, lighting up the keys and following
        the music. controls: the pedals of a recording, exactly as they were moved."""
        if self.busy == "listen":
            self.stop.set()
            return
        if self.busy or not notes:
            return
        port = port or self.require_output()
        if not port:
            return
        panel.start_listen(notes if follow else None, text, shown=notes)
        self.listen_panel = panel

        def work():
            return play_notes(port, notes, speed, self.stop,
                              on_start=lambda t0, first: self.ui(panel.listen_started, t0, first, speed),
                              on_note=lambda on, n: self.ui(panel.listen_note, on, n), pedal=pedal,
                              controls=controls)

        self.run_bg("listen", work, lambda finished: panel.stop_listen())

    def listen_practice(self, whole=False):
        if self.busy == "listen":
            self.stop.set()
            return
        full = self.require_piece()
        if full is None or self.busy:
            return
        spots, hand = (None, None) if whole else self.practice_choice(self.p_mode, self.p_from, self.p_to, self.p_hand)
        try:
            ref = pc.load_reference(full["name"], spots, hand)
        except SystemExit as e:
            messagebox.showwarning("Listen", str(e))
            return
        self.show_page("p", "music")
        if whole:
            speed, text = 1.0, f"Playing {friendly(full['name'])} at full speed."
        else:
            bpm = self.read_tempo(self.p_bpm, "Listen")
            if bpm is None:
                return
            speed = bpm / self.score_bpm()
            text = (f"Playing at {bpm} BPM" if ref["has_beats"] else f"Playing at {speed:.0%} speed") + \
                   ", the speed you chose on the left. Click Stop to stop."
        self.listen(self.p_music, ref["notes"], speed, text, pedal=ref.get("pedal"))

    def listen_drill(self):
        if self.busy == "listen":
            self.stop.set()
            return
        full = self.require_piece()
        if full is None or self.busy:
            return
        s = self.session
        if s is not None:
            ref, bpm = s.ref, s.bpm
        else:
            lo, hi = get_int(self.d_from, 1), get_int(self.d_to, 1)
            hand = None if self.d_hand.get() == "all" else self.d_hand.get()
            try:
                ref = pc.load_reference(full["name"], (min(lo, hi), max(lo, hi)), hand)
            except SystemExit as e:
                messagebox.showwarning("Listen", str(e))
                return
            bpm = self.read_tempo(self.d_start, "Listen")
            if bpm is None:
                return
        self.show_page("d", "music")
        speed = bpm / self.score_bpm()
        text = (f"Playing at {bpm} BPM" if ref["has_beats"] else f"Playing at {speed:.0%} speed") + \
               ", your drill tempo. Click Stop to stop."
        self.listen(self.d_music, ref["notes"], speed, text, pedal=ref.get("pedal"))

    def listen_take(self, take=None):
        """Play back a recording of you (your last attempt by default) the way you played it: how hard you
        played every note, and the pedal as you moved it. The keys you pressed light up."""
        if self.busy == "listen":
            self.stop.set()
            return
        if self.busy:
            return
        take = take or self.last_take or self.newest_take()
        if not take:
            messagebox.showinfo("Listen", "Play the piece first. Then you can listen to how it went.")
            return
        try:
            rec = te.load_take(take)
        except te.ExportError as e:
            messagebox.showinfo("Listen", str(e))
            return
        if not rec["notes"]:
            messagebox.showinfo("Listen", "That recording has no notes.")
            return
        port = self.take_output()
        if not port:
            return
        when = rec["info"]["time"]
        text = ("Playing your last attempt" if take == self.last_take or when is None else
                f"Playing your recording from {when_text(when)}")
        text += (", with your loudness and pedal. The keys you pressed light up; brighter notes were played "
                 "louder." if port == BUILTIN or output_kind(port) == "keyboard" else ". The keys you pressed light up.")
        self.nb.select(self.tabs["Practice"])
        self.show_page("p", "music")
        self.listen(self.p_music, rec["notes"], 1.0, text, follow=False, controls=rec["controls"], port=port)

    def take_output(self):
        """Where recordings of you play: the piano sound, which plays your loudness and pedal like a real piano
        (Windows' own piano sound can't), unless your keyboard is chosen under Sound."""
        port = self.require_output()
        if port and output_kind(port) == "speakers" and BUILTIN in self.out_ports.values():
            return BUILTIN
        return port

    def newest_take(self):
        full = self.full_ref
        takes = te.list_takes(full["name"]) if full else []
        return takes[0]["take"] if takes else None

    # ------------------------------------------------------------ your recordings: listen and export
    def open_recordings(self, select=None):
        """Every recording of the current piece: listen to any of them, or save one as a video with falling
        notes, as audio, or as MIDI."""
        full = self.require_piece()
        if full is None:
            return
        piece = full["name"]
        takes = te.list_takes(piece)
        if not takes:
            messagebox.showinfo("Your recordings", f"No recordings of {friendly(piece)} yet.\n\nEvery time you "
                                "play it on the Practice or Drill tab, it's recorded, and you can save it here.")
            return
        old = getattr(self, "rec_win", None)
        if old is not None and old.winfo_exists():
            if self.busy == "export":
                old.lift()
                return
            old.destroy()
        win = self.rec_win = tk.Toplevel(self.root)
        win.title(f"Your recordings: {friendly(piece)}")
        win.transient(self.root)
        win.configure(bg=C["bg"])
        body = ttk.Frame(win, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f"Your recordings of {friendly(piece)}", style="H2.TLabel").pack(anchor="w")
        ttk.Label(body, text="Every attempt is recorded, with how hard you played each note and how you used "
                             "the pedal.", style="Muted.TLabel").pack(anchor="w", pady=(2, 10))

        cols = ("when", "kind", "what", "tempo", "score", "length")
        listing = ttk.Frame(body)
        listing.pack(fill="both", expand=True)
        tree = ttk.Treeview(listing, columns=cols, show="headings", selectmode="browse",
                            height=min(10, max(4, len(takes))))
        for col, title, width in (("when", "When", 130), ("kind", "Type", 70), ("what", "Played", 190),
                                  ("tempo", "Tempo", 70), ("score", "Score", 60), ("length", "Length", 60)):
            tree.heading(col, text=title, anchor="w")
            tree.column(col, width=width, anchor="w")
        scroll = ttk.Scrollbar(listing, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=scroll.set)
        tree.pack(side="left", fill="both", expand=True)
        scroll.pack(side="left", fill="y")
        unit = full.get("unit", "measure")
        rows = {}
        for t in takes:
            e = t["entry"] or {}
            if e.get("range"):
                lo, hi = pc.parse_range(e["range"])
                what = f"{unit.capitalize()}s {lo}-{hi}" if lo != hi else f"{unit.capitalize()} {lo}"
            else:
                what = "The whole piece" + (" (stopped early)" if e.get("partial") else "")
            if e.get("hand") in ("left", "right"):
                what += f", {e['hand']} hand"
            score = e.get("score")
            iid = tree.insert("", "end", values=(
                when_text(t["time"]), t["mode"].capitalize(), what if e else "",
                f"{e['bpm']:g} BPM" if e.get("bpm") else ("own pace" if e else ""),
                f"{score:.0%}" if score is not None else "", f"{int(t['length'] // 60)}:{int(t['length'] % 60):02d}"))
            rows[iid] = t
        first = next((iid for iid, t in rows.items() if t["take"] == select), next(iter(rows)))
        tree.selection_set(first)
        tree.see(first)

        def chosen():
            sel = tree.selection()
            return rows[sel[0]] if sel else None

        def listen():
            t = chosen()
            if t:
                self.listen_take(t["take"])

        tree.bind("<Double-1>", lambda e: listen())
        row = ttk.Frame(body)
        row.pack(fill="x", pady=(8, 0))
        b = ttk.Button(row, text="\u25b6  Listen", command=listen)
        b.pack(side="left")
        Tooltip(b, "Play it on the Practice tab: the keys you pressed light up. Click again to stop. "
                   "(Or double-click a recording.)")
        ttk.Label(row, text="   It plays on the piano sound, as loud and soft as you played it, with your pedal.",
                  style="Muted.TLabel").pack(side="left")

        ttk.Label(body, text="Save a copy", style="H2.TLabel").pack(anchor="w", pady=(18, 4))
        fmt = tk.StringVar(value=self.settings.get("export_format", ".mp4"))
        if fmt.get() not in dict(te.FORMATS):
            fmt.set(".mp4")
        hints = {".mp4": "Falling notes like the app's, with your playing as the sound. Making it takes about "
                         "half as long as the recording.",
                 ".mp3": "Your playing on the piano sound, to listen to anywhere or send to someone.",
                 ".wav": "The same as MP3 without compression, for editing (a bigger file).",
                 ".mid": "The notes and the pedal exactly as you played them, for music programs such as "
                         "MuseScore or GarageBand."}
        hint = ttk.Label(body, text="", style="Muted.TLabel", wraplength=560, justify="left")
        formats = ttk.Frame(body)
        formats.pack(fill="x")
        for ext, label in te.FORMATS:
            ttk.Radiobutton(formats, text=label, value=ext, variable=fmt,
                            command=lambda: hint.config(text=hints[fmt.get()])).pack(anchor="w", pady=1)
        hint.config(text=hints[fmt.get()])
        hint.pack(anchor="w", pady=(4, 0))

        actions = ttk.Frame(body)
        actions.pack(fill="x", pady=(12, 0))
        save_btn = ttk.Button(actions, text="Save...", style="Accent.TButton")
        save_btn.pack(side="left")
        bar = ttk.Progressbar(actions, mode="determinate", maximum=1000, length=240)
        cancel = ttk.Button(actions, text="Cancel", command=self.stop.set)
        status = ttk.Label(body, text="", style="Muted.TLabel", wraplength=560, justify="left")
        status.pack(anchor="w", pady=(8, 0))
        after = ttk.Frame(body)
        saved = {"path": None}
        ttk.Button(after, text="Open", command=lambda: saved["path"] and os.startfile(saved["path"])).pack(side="left")
        ttk.Button(after, text="Show in folder", command=lambda: saved["path"] and subprocess.Popen(
            ["explorer", "/select,", str(saved["path"])])).pack(side="left", padx=6)

        def closing():
            if self.busy == "export":
                self.stop.set()
            win.destroy()

        win.protocol("WM_DELETE_WINDOW", closing)

        def show_progress(f, text):
            if win.winfo_exists():
                bar["value"] = round(f * 1000)
                status.config(text=f"{text}  {f:.0%}")

        def finished():
            if win.winfo_exists():
                bar.pack_forget()
                cancel.pack_forget()
                save_btn.state(["!disabled"])

        def save():
            t = chosen()
            if t is None:
                return
            if self.busy:
                messagebox.showinfo("Save", "Wait until the app has finished what it's doing (or click Stop).",
                                    parent=win)
                return
            ext = fmt.get()
            self.settings["export_format"] = ext
            folder = self.settings.get("export_dir")
            if not folder or not Path(folder).is_dir():
                home = Path.home()
                folder = next((str(home / d) for d in (("Videos",) if ext == ".mp4" else ("Music",)) + ("Documents",)
                               if (home / d).is_dir()), str(home))
            name = re.sub(r'[\\/:*?"<>|]', "", f"{friendly(piece)} {t['time']:%Y-%m-%d %H.%M}") + ext
            path = filedialog.asksaveasfilename(parent=win, title="Save your recording", initialdir=folder,
                                                initialfile=name, defaultextension=ext,
                                                filetypes=[(dict(te.FORMATS)[ext], "*" + ext)])
            if not path:
                return
            path = Path(path)
            self.settings["export_dir"] = str(path.parent)
            self.save_settings()
            saved["path"] = None
            after.pack_forget()
            save_btn.state(["disabled"])
            bar["value"] = 0
            bar.pack(side="left", padx=12)
            cancel.pack(side="left")
            status.config(text="Starting...")

            def work():
                try:
                    return te.export(t["take"], path, lambda f, text: self.ui(show_progress, f, text), self.stop,
                                     title=friendly(piece))
                except te.Cancelled:
                    return "cancelled"
                except te.ExportError as e:
                    return ("problem", str(e))
                finally:
                    self.ui(finished)

            def done(result):
                if not win.winfo_exists():
                    if isinstance(result, Path):
                        messagebox.showinfo("Saved", f"Saved your recording:\n{result}")
                    return
                if result == "cancelled":
                    status.config(text="Cancelled. Nothing was saved.")
                elif isinstance(result, tuple):
                    status.config(text="")
                    messagebox.showwarning("Save", result[1], parent=win)
                else:
                    saved["path"] = result
                    status.config(text=f"Saved: {result}")
                    after.pack(anchor="w", pady=(6, 0))

            self.run_bg("export", work, done)

        save_btn.configure(command=save)

    def page_switch(self, parent, var, pages, which):
        """Music | Feedback switch at the top of a card. pages = [(label, value)]."""
        row = ttk.Frame(parent)
        for label, value in pages:
            ttk.Radiobutton(row, text=label, value=value, variable=var, style="Toolbutton", takefocus=False,
                            command=lambda: self.show_page(which, var.get())).pack(side="left", padx=(0, 2))
        return row

    def show_page(self, which, page):
        var, frames = (self.p_page, self.p_pages) if which == "p" else (self.d_page, self.d_pages)
        var.set(page)
        frames[page].tkraise()

    # ------------------------------------------------------------ header: keyboard + piece
    def build_header(self):
        top = ttk.Frame(self.root, padding=(16, 12, 16, 4))
        top.pack(fill="x")
        brand = ttk.Frame(top)
        brand.pack(side="left", padx=(0, 18))
        ttk.Label(brand, text="Piano Coach", style="Title.TLabel").pack(anchor="w")
        ttk.Label(brand, text="Practice smarter, not longer", style="Muted.TLabel").pack(anchor="w")

        kb = self.card(top, "Keyboard", "keyboard")
        kb.pack(side="left", padx=(0, 12))
        self.port_var = tk.StringVar()
        self.port_box = ttk.Combobox(kb, textvariable=self.port_var, state="readonly", width=24)
        self.port_box.grid(row=0, column=0, padx=(0, 6))
        self.port_box.bind("<<ComboboxSelected>>", lambda e: self.port_changed())
        refresh = ttk.Button(kb, text="↻", width=3, command=self.refresh_ports)
        refresh.grid(row=0, column=1)
        Tooltip(refresh, "Look for keyboards again (after plugging one in).")
        self.test_btn = ttk.Button(kb, text="Test", command=self.test_keyboard)
        self.test_btn.grid(row=0, column=2, padx=(6, 0))
        Tooltip(self.test_btn, "Press a key on your keyboard within 10 seconds to check the coach can hear it.")
        self.start_widgets.append(self.test_btn)
        status = ttk.Frame(kb)
        status.grid(row=1, column=0, columnspan=3, sticky="w", pady=(4, 0))
        self.port_dot = ttk.Label(status, text="●", style="Dot.TLabel")
        self.port_dot.pack(side="left")
        self.port_status = ttk.Label(status, text="", style="Muted.TLabel")
        self.port_status.pack(side="left", padx=(4, 0))

        pf = self.card(top, "Piece", "piece")
        pf.pack(side="left", fill="x", expand=True)
        self.piece_var = tk.StringVar()
        self.piece_box = ttk.Combobox(pf, textvariable=self.piece_var, state="readonly", width=34)
        self.piece_box.grid(row=0, column=0, sticky="w")
        self.piece_box.bind("<<ComboboxSelected>>", lambda e: self.piece_changed())
        self.piece_info = ttk.Label(pf, text="", style="Muted.TLabel")
        self.piece_info.grid(row=1, column=0, sticky="w", pady=(4, 0))

    def refresh_ports(self):
        try:
            ports = mido.get_input_names()
        except Exception as e:
            ports = []
            self.port_status.config(text=f"MIDI unavailable: {e}")
        current = self.port_var.get() or self.settings.get("port")
        self.port_box["values"] = ports
        if current in ports:
            self.port_var.set(current)
        elif ports:
            self.port_var.set(ports[0])
        else:
            self.port_var.set("")
        self.port_changed()

    def auto_refresh_ports(self):
        if not self.busy:
            try:
                ports = list(mido.get_input_names())
            except Exception:
                ports = []
            if ports != list(self.port_box["values"]):
                self.refresh_ports()
        self.root.after(4000, self.auto_refresh_ports)

    def port_changed(self):
        port = self.port_var.get()
        if port:
            self.settings["port"] = port
            self.port_dot.config(foreground=C["good"])
            self.port_status.config(text="Connected. Click Test to check it.")
        else:
            self.port_dot.config(foreground=C["bad"])
            self.port_status.config(text="No keyboard found. Plug it in and turn it on.")
        self.refresh_home()

    def require_port(self):
        port = self.port_var.get()
        if not port:
            messagebox.showinfo("No keyboard", "Connect your keyboard with a USB cable, turn it on, then click "
                                "the refresh button next to Keyboard.\n\nSee Help > Connecting your keyboard.")
            return None
        return port

    def test_keyboard(self):
        port = self.require_port()
        if not port:
            return
        self.port_status.config(text="Listening... press any key on your keyboard.")
        self.port_dot.config(foreground=C["warn"])

        def work():
            with mido.open_input(port) as p:
                for _ in p.iter_pending():
                    pass
                end = time.time() + 10
                while time.time() < end and not self.stop.is_set():
                    for msg in p.iter_pending():
                        if is_note_on(msg):
                            return note_name(msg.note)
                    time.sleep(0.01)
            return None

        def done(heard):
            self.port_dot.config(foreground=C["good"] if heard else C["warn"])
            self.port_status.config(text=f"Heard {heard}. Your keyboard works!" if heard else
                                    "Didn't hear anything. Is the right keyboard selected?")

        self.run_bg("test", work, done)

    # ------------------------------------------------------------ pieces
    def ensure_demos(self):
        if self.settings.get("demos_created"):
            return
        self.restore_demos(quiet=True)

    def restore_demos(self, quiet=False):
        RECORDINGS_DIR.mkdir(exist_ok=True)
        for name, spec in DEMO_PIECES.items():
            write_demo(name, spec)
        self.settings["demos_created"] = True
        self.save_settings()
        if not quiet:
            self.refresh_pieces(select=next(iter(DEMO_PIECES)))
            messagebox.showinfo("Demo pieces", "The demo pieces are back in your Pieces list.")

    def refresh_pieces(self, select=None):
        RECORDINGS_DIR.mkdir(exist_ok=True)
        self.pieces = {}
        for path in sorted(RECORDINGS_DIR.glob("*.json")):
            if is_piece_file(path):
                try:
                    self.pieces[path.stem] = piece_summary(path)
                except (OSError, json.JSONDecodeError, KeyError, IndexError):
                    continue
        self.piece_names = {}
        for name in self.pieces:
            label = friendly(name)
            self.piece_names[label if label not in self.piece_names else name] = name
        self.piece_box["values"] = list(self.piece_names)
        self.tree.delete(*self.tree.get_children())
        for label, name in self.piece_names.items():
            s = self.pieces[name]
            self.tree.insert("", "end", iid=name, values=(label, s["measures"], s["bpm"], s["hands"], s["kind"]))
        wanted = select if select in self.pieces else self.current_piece()
        if wanted not in self.pieces:
            wanted = next(iter(self.pieces), None)
        self.set_piece(wanted)

    def current_piece(self):
        return self.piece_names.get(self.piece_var.get()) if hasattr(self, "piece_names") else None

    def set_piece(self, name):
        if name is None:
            self.piece_var.set("")
            self.full_ref = None
            self.piece_changed()
            return
        label = next(label for label, n in self.piece_names.items() if n == name)
        self.piece_var.set(label)
        self.piece_changed()

    def piece_changed(self):
        name = self.current_piece()
        self.full_ref = None
        if name:
            try:
                self.full_ref = pc.load_reference(name)
            except (SystemExit, Exception) as e:
                messagebox.showwarning("Piano Coach", f"Couldn't load {name}: {e}")
        self.settings["piece"] = name
        ref = self.full_ref
        if ref is None:
            self.piece_info.config(text="No piece chosen. Add one on the Pieces tab.")
        else:
            s = self.pieces.get(name, {})
            unit = ref["unit"]
            spots = ref["all_spots"]
            beats = f"{s.get('time') or '4/4'}, {s.get('bpm')} BPM" if ref["has_beats"] else "recorded, no metronome"
            self.piece_info.config(text=f"{len(spots)} {unit}s ({spots[0]}-{spots[-1]}), {beats}, "
                                        f"{s.get('notes', 0)} notes, hands: {', '.join(ref['hands'])}")
            if self.tree.exists(name):
                self.tree.selection_set(name)
                self.tree.see(name)
        self.setup_learn_for_piece()
        self.setup_practice_for_piece()
        self.setup_drill_for_piece()
        self.refresh_home()
        self.refresh_trouble()

    def require_piece(self):
        if self.full_ref is None:
            messagebox.showinfo("No piece", "Choose a piece at the top first, or add one on the Pieces tab.")
            return None
        return self.full_ref

    def build_pieces(self, tab):
        tab.columnconfigure(0, weight=3)
        tab.columnconfigure(1, weight=2)
        tab.rowconfigure(0, weight=1)
        lib = self.card(tab, "Your pieces")
        lib.grid(row=0, column=0, sticky="nsew", padx=(0, 12))
        cols = ("piece", "measures", "tempo", "hands", "kind")
        self.tree = ttk.Treeview(lib, columns=cols, show="headings", selectmode="browse", height=12)
        for col, title, width in (("piece", "Piece", 220), ("measures", "Measures", 80), ("tempo", "Tempo", 60),
                                  ("hands", "Hands", 110), ("kind", "Type", 110)):
            self.tree.heading(col, text=title, anchor="w")
            self.tree.column(col, width=width, anchor="w")
        self.tree.pack(fill="both", expand=True)
        self.tree.bind("<Double-1>", lambda e: self.practice_selected())
        self.tree.bind("<<TreeviewSelect>>", lambda e: self.tree_selected())
        buttons = ttk.Frame(lib)
        buttons.pack(fill="x", pady=(10, 0))
        ttk.Button(buttons, text="Practice this", style="Accent.TButton", command=self.practice_selected).pack(side="left")
        b = ttk.Button(buttons, text="Listen", command=self.listen_selected)
        b.pack(side="left", padx=6)
        Tooltip(b, "Play the piece right here in the app. The Practice tab shows the music and the keys as it plays.")
        b = ttk.Button(buttons, text="Transpose...", command=self.transpose_selected)
        b.pack(side="left", padx=(0, 6))
        Tooltip(b, "Put the piece in another key: choose the key it's in and the key you want. It's saved as a "
                   "new piece.")
        b = ttk.Button(buttons, text="Your recordings...", command=self.recordings_selected)
        b.pack(side="left", padx=(0, 6))
        Tooltip(b, "Every time you played this piece: listen to any of them, or save one as a video with "
                   "falling notes, or as audio.")
        ttk.Button(buttons, text="Delete", command=self.delete_selected).pack(side="left")
        ttk.Label(lib, text="Tip: double-click a piece to practice it.", style="Muted.TLabel").pack(anchor="w", pady=(8, 0))

        side = ttk.Frame(tab)
        side.grid(row=0, column=1, sticky="nsew")
        imp = self.card(side, "Add sheet music", "import")
        imp.pack(fill="x")
        ttk.Label(imp, text="Import a MusicXML, MIDI, ABC or PDF file. The coach learns every measure, beat and "
                            "hand, so you get feedback for each measure.", wraplength=380, justify="left").pack(anchor="w")
        row = ttk.Frame(imp)
        row.pack(fill="x", pady=(10, 0))
        b = ttk.Button(row, text="Import sheet music...", style="Accent.TButton", command=self.import_dialog)
        b.pack(side="left")
        self.start_widgets.append(b)
        help_icon(row, "MusicXML (.musicxml / .mxl) works best. Get it free from musescore.com (Download > "
                       "MusicXML) or export it from MuseScore. PDFs need the free program Audiveris. "
                       "See Help > Adding music.").pack(side="left", padx=8)

        rec = self.card(side, "Record a piece by playing it")
        rec.pack(fill="x", pady=(12, 0))
        ttk.Label(rec, text="No sheet music? Play the piece the way it should sound, and the coach uses your "
                            "recording as the correct version. (It's split into 8-note sections and practiced "
                            "without the metronome.)", wraplength=380, justify="left").pack(anchor="w")
        row = ttk.Frame(rec)
        row.pack(fill="x", pady=(10, 0))
        ttk.Label(row, text="Name:").pack(side="left")
        self.rec_name = tk.StringVar(value="my piece")
        ttk.Entry(row, textvariable=self.rec_name, width=20).pack(side="left", padx=6)
        b = ttk.Button(row, text="Record", command=self.record_piece)
        b.pack(side="left")
        self.start_widgets.append(b)
        b = ttk.Button(row, text="Stop", command=self.stop.set)
        b.pack(side="left", padx=(6, 0))
        self.stop_widgets.append(b)
        self.rec_status = ttk.Label(rec, text="", style="Muted.TLabel", wraplength=380)
        self.rec_status.pack(anchor="w", pady=(6, 0))

        more = self.card(side, "Demo pieces")
        more.pack(fill="x", pady=(12, 0))
        ttk.Label(more, text="Deleted the demos? Bring them back here.", style="Muted.TLabel").pack(side="left")
        ttk.Button(more, text="Restore demos", command=self.restore_demos).pack(side="right")

    def tree_selected(self):
        sel = self.tree.selection()
        if sel and sel[0] != self.current_piece():
            self.set_piece(sel[0])

    def selected_piece(self):
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("Pieces", "Click a piece in the list first.")
            return None
        return sel[0]

    def practice_selected(self):
        name = self.selected_piece()
        if name:
            self.set_piece(name)
            self.nb.select(self.tabs["Practice"])

    def listen_selected(self):
        """Play the whole piece in the app, on the Practice tab so you can watch the music and keys."""
        if self.busy == "listen":
            self.stop.set()
            return
        name = self.selected_piece()
        if not name or self.busy:
            return
        if name != self.current_piece():
            self.set_piece(name)
        self.nb.select(self.tabs["Practice"])
        self.p_mode.set("all")
        self.p_hand.set("all")
        self.update_view("p")
        self.listen_practice(whole=True)

    def transpose_selected(self):
        """Put the selected piece in another key, saved as a new piece."""
        name = self.selected_piece()
        if not name:
            messagebox.showinfo("Transpose", "Choose a piece in the list first.")
            return
        try:
            data = json.loads((RECORDINGS_DIR / f"{name}.json").read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            messagebox.showwarning("Transpose", f"Couldn't read '{friendly(name)}'.")
            return
        if not data.get("notes"):
            messagebox.showinfo("Transpose", "That piece has no notes.")
            return
        found = tr.detect_key(data)
        labels = {tr.key_label(k): k for k in tr.KEYS}
        win = tk.Toplevel(self.root)
        win.title("Transpose")
        win.transient(self.root)
        win.grab_set()
        win.configure(bg=C["bg"])
        body = ttk.Frame(win, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f"Transpose {friendly(name)}", style="H2.TLabel").grid(row=0, column=0, columnspan=3,
                                                                                 sticky="w")
        ttk.Label(body, text="Put the piece in another key. It's saved as a new piece, so the original and its "
                             "practice history stay as they are.", style="Muted.TLabel", wraplength=460,
                  justify="left").grid(row=1, column=0, columnspan=3, sticky="w", pady=(2, 12))
        src_var, dst_var, way = tk.StringVar(value=tr.key_label(found)), tk.StringVar(), tk.StringVar(value="closest")

        def row(r, label, widget, tip):
            ttk.Label(body, text=label).grid(row=r, column=0, sticky="w", pady=5, padx=(0, 10))
            widget.grid(row=r, column=1, sticky="w", pady=5)
            help_icon(body, tip).grid(row=r, column=2, sticky="w", padx=6)

        src_box = ttk.Combobox(body, textvariable=src_var, values=list(labels), state="readonly", width=30)
        row(2, "It's in", src_box, "The key (scale) the piece is in now, found from its key signature and the "
                                   "notes it uses most. If it's wrong (a minor piece taken for major, say), "
                                   "choose the right one.")
        dst_box = ttk.Combobox(body, textvariable=dst_var, state="readonly", width=30)
        row(3, "Change it to", dst_box, "The key you want to play it in. Every note moves by the same amount, and "
                                        "sharps and flats are written the way the new key writes them.")
        ways = ttk.Frame(body)
        for text, value in (("Closest", "closest"), ("Higher", "up"), ("Lower", "down")):
            ttk.Radiobutton(ways, text=text, value=value, variable=way, command=lambda: update()).pack(
                side="left", padx=(0, 10))
        row(4, "Go", ways, "Closest moves the notes the shortest way (6 semitones at most). Choose Higher or "
                           "Lower if you'd rather it sit higher or lower on the keyboard.")
        preview = ttk.Label(body, text="", style="Muted.TLabel", wraplength=460, justify="left")
        preview.grid(row=5, column=0, columnspan=3, sticky="w", pady=(10, 0))
        buttons = ttk.Frame(body)
        buttons.grid(row=6, column=0, columnspan=3, sticky="e", pady=(14, 0))
        ttk.Button(buttons, text="Cancel", command=win.destroy).pack(side="right")
        go = ttk.Button(buttons, text="Transpose", style="Accent.TButton")
        go.pack(side="right", padx=8)

        def update(*_):
            src, dst = labels.get(src_var.get()), labels.get(dst_var.get())
            if not src or not dst:
                return
            try:
                _, shift = tr.transpose_data(data, src, dst, way.get())
            except ValueError as e:
                preview.config(text=str(e))
                go.state(["disabled"])
                return
            made = tr.transposed_name(name, dst)
            text = f"{tr.describe_shift(shift)}. It will be saved as '{friendly(made)}'."
            if (RECORDINGS_DIR / f"{made}.json").exists():
                text += " (That piece already exists and will be replaced.)"
            preview.config(text=text)
            go.state(["!disabled"])

        def fill_targets(*_):
            src = labels[src_var.get()]
            options = [tr.key_label(k) for k in tr.KEYS if k["mode"] == src["mode"] and k["name"] != src["name"]]
            dst_box["values"] = options
            if dst_var.get() not in options:
                prefer = ["C major", "G major"] if src["mode"] == "major" else ["A minor", "E minor"]
                dst_var.set(tr.key_label(tr.BY_NAME[next(k for k in prefer if k != src["name"])]))
            update()

        src_box.bind("<<ComboboxSelected>>", fill_targets)
        dst_box.bind("<<ComboboxSelected>>", update)
        fill_targets()

        def start():
            if self.busy:
                messagebox.showinfo("Transpose", "Wait until the app has finished what it's doing (or click Stop).",
                                    parent=win)
                return
            src, dst = labels[src_var.get()], labels[dst_var.get()]
            made = tr.transposed_name(name, dst)
            if (RECORDINGS_DIR / f"{made}.json").exists() and not messagebox.askyesno(
                    "Transpose", f"'{friendly(made)}' already exists. Replace it?", parent=win):
                return
            try:
                made, shift, _ = tr.transpose_piece(name, dst, src, way.get())
            except (ValueError, SystemExit, OSError) as e:
                messagebox.showwarning("Transpose", str(e), parent=win)
                return
            win.destroy()
            self.refresh_pieces(select=made)
            messagebox.showinfo("Transposed", f"Added '{friendly(made)}' ({tr.describe_shift(shift)} from "
                                f"{src['name']}). It's now your current piece.\n\nClick Listen to hear it, or "
                                "learn and practice it like any other piece.")

        go.configure(command=start)

    def recordings_selected(self):
        name = self.selected_piece()
        if not name:
            return
        if name != self.current_piece():
            if self.busy:
                return
            self.set_piece(name)
        self.open_recordings()

    def delete_selected(self):
        name = self.selected_piece()
        if not name or not messagebox.askyesno("Delete piece", f"Delete '{friendly(name)}'?\n\n"
                                               "Your practice history for it is kept."):
            return
        for ext in (".json", ".mid"):
            (RECORDINGS_DIR / f"{name}{ext}").unlink(missing_ok=True)
        self.refresh_pieces()

    def import_dialog(self):
        path = filedialog.askopenfilename(
            title="Choose sheet music",
            filetypes=[("Sheet music", "*.musicxml *.mxl *.xml *.mid *.midi *.abc *.pdf *.png *.jpg *.jpeg"),
                       ("All files", "*.*")])
        if not path:
            return
        win = tk.Toplevel(self.root)
        win.title("Import sheet music")
        win.transient(self.root)
        win.grab_set()
        win.configure(bg=C["bg"])
        body = ttk.Frame(win, padding=18)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=Path(path).name, style="H2.TLabel").grid(row=0, column=0, columnspan=3, sticky="w")
        ttk.Label(body, text=str(Path(path).parent), style="Muted.TLabel").grid(row=1, column=0, columnspan=3,
                                                                                sticky="w", pady=(0, 12))
        chosen = Path(path)
        pair_mid = next((chosen.with_suffix(x) for x in (".mid", ".midi") if chosen.with_suffix(x).exists()), None)
        pair_xml = next((chosen.with_suffix(x) for x in (".mxl", ".musicxml") if chosen.with_suffix(x).exists()), None)
        hint = ""
        if chosen.suffix.lower() in (".mxl", ".musicxml", ".xml") and pair_mid:
            hint = (f"Found {pair_mid.name} next to it: its speed, loudness and pedal will be used, so the piece "
                    "plays like it does on the site you got it from.")
        elif chosen.suffix.lower() in (".mid", ".midi") and pair_xml:
            hint = (f"Tip: {pair_xml.name} is in the same folder. Import that one instead: you'll get the dynamics, "
                    "slurs and pedal marks on the music, and it still uses this MIDI file's speed and loudness.")
        elif chosen.suffix.lower() in (".mxl", ".musicxml", ".xml"):
            hint = ("Tip: if the site also offers a MIDI download of this piece, save it next to this file with the "
                    "same name. The import then uses its exact speed, loudness and pedal.")
        if hint:
            ttk.Label(body, text=hint, style="Muted.TLabel", wraplength=440, justify="left").grid(
                row=10, column=0, columnspan=3, sticky="w", pady=(12, 0))
        name = tk.StringVar(value=Path(path).stem)
        hand = tk.StringVar(value="both")
        m_from, m_to, bpm = tk.StringVar(), tk.StringVar(), tk.StringVar()
        repeats = tk.BooleanVar(value=False)

        def row(r, label, widget, tip):
            ttk.Label(body, text=label).grid(row=r, column=0, sticky="w", pady=5, padx=(0, 10))
            widget.grid(row=r, column=1, sticky="w", pady=5)
            help_icon(body, tip).grid(row=r, column=2, sticky="w", padx=6)

        row(2, "Name", ttk.Entry(body, textvariable=name, width=30), "What the piece is called in your list.")
        hands = ttk.Frame(body)
        for text, value in (("Both hands", "both"), ("Right hand", "right"), ("Left hand", "left")):
            ttk.Radiobutton(hands, text=text, value=value, variable=hand).pack(side="left", padx=(0, 10))
        row(3, "Hands", hands, "Right hand = top staff, left hand = bottom staff (with more staves: treble clef = "
                               "right, bass clef = left). You can also choose a hand later when you practice.")
        measures = ttk.Frame(body)
        ttk.Entry(measures, textvariable=m_from, width=6).pack(side="left")
        ttk.Label(measures, text="  to  ").pack(side="left")
        ttk.Entry(measures, textvariable=m_to, width=6).pack(side="left")
        ttk.Label(measures, text="   (leave empty for all)", style="Muted.TLabel").pack(side="left")
        row(4, "Measures", measures, "Import only part of the piece. You can also choose measures later when "
                                     "you practice, so usually leave this empty.")
        tempo = ttk.Frame(body)
        ttk.Entry(tempo, textvariable=bpm, width=6).pack(side="left")
        ttk.Label(tempo, text="  BPM   (leave empty to use the score's tempo)", style="Muted.TLabel").pack(side="left")
        row(5, "Tempo", tempo, "The full-speed tempo, in quarter notes per minute. You choose a slower practice "
                               "tempo later.")
        row(6, "Repeats", ttk.Checkbutton(body, text="Play repeats as written", variable=repeats),
            "Follow repeat signs and D.C./D.S., so the coach expects the music in the order you actually play it.")
        status = ttk.Label(body, text="", style="Muted.TLabel", wraplength=440)
        status.grid(row=7, column=0, columnspan=3, sticky="w", pady=(12, 0))
        bar = ttk.Progressbar(body, mode="indeterminate", length=440)
        buttons = ttk.Frame(body)
        buttons.grid(row=11, column=0, columnspan=3, sticky="e", pady=(14, 0))
        ttk.Button(buttons, text="Cancel", command=win.destroy).pack(side="right")
        go = ttk.Button(buttons, text="Import", style="Accent.TButton")
        go.pack(side="right", padx=8)

        def start():
            try:
                lo = int(m_from.get()) if m_from.get().strip() else None
                hi = int(m_to.get()) if m_to.get().strip() else lo
                tempo_value = float(bpm.get()) if bpm.get().strip() else None
            except ValueError:
                messagebox.showwarning("Import", "Measures and tempo must be numbers.", parent=win)
                return
            ref_name = re.sub(r"[^\w\- ]", "", name.get()).strip().replace(" ", "_").lower() or "piece"
            ref_name = ref_name if ref_name.endswith("_ref") else ref_name + "_ref"
            if (RECORDINGS_DIR / f"{ref_name}.json").exists() and not messagebox.askyesno(
                    "Import", f"'{friendly(ref_name)}' already exists. Replace it?", parent=win):
                return
            rng = None if lo is None else f"{min(lo, hi)}-{max(lo, hi)}"
            go.state(["disabled"])
            bar.grid(row=8, column=0, columnspan=3, sticky="w", pady=(8, 0))
            bar.start(12)
            status.config(text="Reading the music... (the first import can take a few seconds)")

            def work():
                out = StringIO()
                with redirect_stdout(out):
                    import sheet_to_reference as s2r  # loaded here: music21 takes a moment to start
                    result = s2r.convert(path, ref_name, None if hand.get() == "both" else hand.get(),
                                         None, rng, tempo_value, repeats.get())
                return result, out.getvalue()

            def done(payload):
                (made, notes, info, _, _), messages = payload
                if win.winfo_exists():
                    win.destroy()
                self.refresh_pieces(select=made)
                bars = info["measures"]
                notes_text = "".join(f"\n\n• {w}" for w in info.get("warnings", []))
                messagebox.showinfo("Imported", f"Added '{friendly(made)}': {len(notes)} notes, "
                                    f"{len(bars)} measures, {info['time_signature']}, about {info['bpm']:g} BPM."
                                    f"{notes_text}\n\nClick Listen on the Pieces tab to check it sounds right.")

            def work_or_close():
                try:
                    return work()
                finally:
                    self.ui(lambda: win.winfo_exists() and (bar.stop(), go.state(["!disabled"])))

            self.run_bg("import", work_or_close, done)

        go.configure(command=start)

    def record_piece(self):
        port = self.require_port()
        if not port:
            return
        base = re.sub(r"[^\w\- ]", "", self.rec_name.get()).strip().replace(" ", "_").lower() or "my_piece"
        name = base if base.endswith("_ref") else base + "_ref"
        if (RECORDINGS_DIR / f"{name}.json").exists() and not messagebox.askyesno(
                "Record", f"'{friendly(name)}' already exists. Replace it?"):
            return
        set_status = lambda text: self.ui(self.rec_status.config, {"text": text})

        def work():
            events = pc.record_free(port, 0, on_status=set_status, stop=self.stop)
            if not any(is_note_on(m) for _, m in events):
                return None
            save_take(events, name, verbose=False)
            return name

        def done(made):
            if not made:
                self.rec_status.config(text="Nothing was played, so nothing was saved.")
                return
            self.rec_status.config(text=f"Saved '{friendly(made)}'. It's now your current piece.")
            self.refresh_pieces(select=made)

        self.run_bg("record", work, done)

    # ------------------------------------------------------------ home
    def build_home(self, tab):
        ttk.Label(tab, text="Welcome to Piano Coach", style="H1.TLabel").pack(anchor="w")
        ttk.Label(tab, text="The coach listens to your keyboard, shows exactly which measures go wrong and why, "
                            "and helps you fix them.", style="Muted.TLabel").pack(anchor="w", pady=(2, 16))
        steps = ttk.Frame(tab)
        steps.pack(fill="x")
        for col in range(3):
            steps.columnconfigure(col, weight=1, uniform="steps")
        self.home_cards = {}
        for col, (key, title, button, command) in enumerate((
                ("kb", "1   Connect your keyboard", "Test keyboard", self.test_keyboard),
                ("piece", "2   Choose a piece", "Browse pieces", lambda: self.nb.select(self.tabs["Pieces"])),
                ("play", "3   Practice", "Start practicing", lambda: self.nb.select(self.tabs["Practice"])))):
            card = self.card(steps, title)
            card.grid(row=0, column=col, sticky="nsew", padx=(0 if col == 0 else 10, 0))
            text = ttk.Label(card, text="", wraplength=300, justify="left")
            text.pack(anchor="w", fill="x")
            b = ttk.Button(card, text=button, command=command, style="Accent.TButton" if key == "play" else "TButton")
            b.pack(anchor="w", pady=(12, 0))
            self.home_cards[key] = text

        tip = self.card(tab, "The coach suggests")
        tip.pack(fill="x", pady=(16, 0))
        self.home_tip = ttk.Label(tip, text="", wraplength=900, justify="left", font=(FONT, 11))
        self.home_tip.pack(anchor="w", fill="x")
        self.home_tip_btn = ttk.Button(tip, text="", style="Accent.TButton")
        self.home_tip_btn.pack(anchor="w", pady=(12, 0))

        help_row = ttk.Frame(tab)
        help_row.pack(fill="x", pady=(16, 0))
        ttk.Button(help_row, text="Take the tour", command=self.start_tour).pack(side="left")
        ttk.Button(help_row, text="Open help", command=lambda: self.nb.select(self.tabs["Help"])).pack(side="left", padx=8)
        ttk.Label(help_row, text="New here? The tour takes about a minute.", style="Muted.TLabel").pack(side="left", padx=8)

    def refresh_home(self):
        if not hasattr(self, "home_cards"):
            return
        port = self.port_var.get()
        self.home_cards["kb"].config(text=f"Connected: {port}" if port else
                                     "No keyboard found yet. Plug it in with USB and turn it on.")
        ref = self.full_ref
        self.home_cards["piece"].config(text=f"Current piece: {friendly(ref['name'])}" if ref else
                                        "No piece yet. Import sheet music, or use a demo.")
        self.home_cards["play"].config(text="Pick the measures, hand and tempo, then play along with the metronome.")
        if ref is None:
            self.home_tip.config(text="Add a piece on the Pieces tab to get started.")
            self.home_tip_btn.config(text="Go to Pieces", command=lambda: self.nb.select(self.tabs["Pieces"]))
            return
        trouble = pc.find_trouble(ref)
        if not trouble["attempts"]:
            self.home_tip.config(text=f"Play {friendly(ref['name'])} through once, so the coach can find your "
                                      "trouble spots. Start slow: about 60 BPM, one hand if it's new to you.")
            self.home_tip_btn.config(text="Practice it now", command=lambda: self.nb.select(self.tabs["Practice"]))
        elif trouble["spots"]:
            worst = trouble["spots"][0]
            lo, hi = worst["range"]
            self.home_tip.config(text=f"Your trickiest spot in {friendly(ref['name'])} is {ref['unit']} "
                                      f"{worst['spot']}. {worst['tips'][0] if worst['tips'] else ''}")
            self.home_tip_btn.config(text=drill_label(ref["unit"], lo, hi),
                                     command=lambda: self.go_drill(lo, hi))
        else:
            self.home_tip.config(text=f"Everything in {friendly(ref['name'])} has been clean lately. "
                                      "Try it a little faster, or move on to a new piece!")
            self.home_tip_btn.config(text="Practice it faster", command=lambda: self.nb.select(self.tabs["Practice"]))

    # ------------------------------------------------------------ shared controls
    def range_controls(self, parent, prefix):
        """Whole piece / from-to spinboxes. Returns (mode var, from var, to var, label widget)."""
        mode, lo, hi = tk.StringVar(value="all"), tk.IntVar(value=1), tk.IntVar(value=1)
        frame = ttk.Frame(parent)
        ttk.Radiobutton(frame, text="Whole piece", value="all", variable=mode).grid(row=0, column=0, sticky="w")
        part = ttk.Frame(frame)
        part.grid(row=1, column=0, sticky="w", pady=(4, 0))
        ttk.Radiobutton(part, text="", value="range", variable=mode).pack(side="left")
        unit_label = ttk.Label(part, text="Measures")
        unit_label.pack(side="left")
        a = ttk.Spinbox(part, from_=0, to=999, textvariable=lo, width=5, command=lambda: mode.set("range"))
        a.pack(side="left", padx=6)
        ttk.Label(part, text="to").pack(side="left")
        b = ttk.Spinbox(part, from_=0, to=999, textvariable=hi, width=5, command=lambda: mode.set("range"))
        b.pack(side="left", padx=6)
        for w in (a, b):
            w.bind("<FocusIn>", lambda e: mode.set("range"))
        setattr(self, f"{prefix}_spin", (a, b))
        return frame, mode, lo, hi, unit_label

    def fill_hands(self, frame, var, hands):
        for child in frame.winfo_children():
            child.destroy()
        hands = sorted(hands, key=lambda h: ({"right": 0, "left": 1}.get(h, 2), h))
        options = [("Both hands" if set(hands) <= {"left", "right"} else "All parts", "all")]
        options += [(f"{h.capitalize()} only" if h in ("left", "right") else h.capitalize(), h) for h in hands]
        if var.get() not in [v for _, v in options]:
            var.set("all")
        for text, value in options:
            ttk.Radiobutton(frame, text=text, value=value, variable=var).pack(side="left", padx=(0, 10))

    def tempo_controls(self, parent, var, score_label_holder):
        frame = ttk.Frame(parent)
        top = ttk.Frame(frame)
        top.pack(fill="x")
        ttk.Spinbox(top, from_=TEMPO_MIN, to=TEMPO_MAX, textvariable=var, width=5).pack(side="left")
        ttk.Label(top, text="BPM").pack(side="left", padx=(4, 10))
        label = ttk.Label(top, text="", style="Muted.TLabel")
        label.pack(side="left")
        score_label_holder.append(label)
        scale = ttk.Scale(frame, from_=TEMPO_MIN, to=TEMPO_MAX, variable=var, command=lambda v: var.set(round(float(v))))
        scale.pack(fill="x", pady=(6, 0))
        return frame

    def set_spin_limits(self, prefix, spots):
        for w in getattr(self, f"{prefix}_spin"):
            w.configure(from_=spots[0], to=spots[-1])

    # ------------------------------------------------------------ learn
    def build_learn(self, tab):
        tab.columnconfigure(1, weight=1)
        tab.rowconfigure(1, weight=1)
        left = ttk.Frame(tab)
        left.grid(row=0, column=0, rowspan=2, sticky="nsw", padx=(0, 14))
        setup = self.card(left, "What to learn", "learn_setup")
        setup.pack(fill="x")
        frame, self.l_mode, self.l_from, self.l_to, self.l_unit = self.range_controls(setup, "l")
        frame.pack(anchor="w")
        ttk.Label(setup, text="Hands", style="H2.TLabel").pack(anchor="w", pady=(12, 4))
        self.l_hand = tk.StringVar(value="all")
        self.l_hands = ttk.Frame(setup)
        self.l_hands.pack(anchor="w")

        how = self.card(left, "How it works")
        how.pack(fill="x", pady=(12, 0))
        ttk.Label(how, text="No metronome and no rush. The coach waits for you: play the lit-up notes, and it "
                            "only moves on when you get them right.", wraplength=320, justify="left").pack(anchor="w")
        ttk.Label(how, text="If I play a wrong note", style="H2.TLabel").pack(anchor="w", pady=(12, 4))
        self.l_redo = tk.StringVar(value=self.settings.get("learn_redo", "note"))
        ttk.Radiobutton(how, text="Play that note again", value="note", variable=self.l_redo).pack(anchor="w")
        ttk.Radiobutton(how, text="Start the measure over", value="measure",
                        variable=self.l_redo).pack(anchor="w", pady=(4, 0))
        row = ttk.Frame(how)
        row.pack(anchor="w", pady=(12, 0))
        self.l_hide = tk.BooleanVar(value=False)
        ttk.Checkbutton(row, text="Test myself: don't light up the keys", variable=self.l_hide).pack(side="left")
        help_icon(row, "Read the notes from the music yourself. The keys only light up after a mistake, as a "
                       "hint. Try this once you know the notes.").pack(side="left", padx=6)

        buttons = ttk.Frame(left)
        buttons.pack(fill="x", pady=(14, 0))
        b = ttk.Button(buttons, text="▶  Start learning", style="Accent.TButton", command=self.start_learn)
        b.pack(side="left")
        self.start_widgets.append(b)
        b = ttk.Button(buttons, text="■  Stop", style="Stop.TButton", command=self.stop.set)
        b.pack(side="left", padx=8)
        self.stop_widgets.append(b)

        now = self.card(tab, "Now")
        now.grid(row=0, column=1, sticky="new")
        head = ttk.Frame(now)
        head.pack(fill="x")
        self.l_main = ttk.Label(head, text="Ready", font=(FONT, 17, "bold"))
        self.l_main.pack(side="left")
        self.l_count = ttk.Label(head, text="", style="Muted.TLabel", font=(FONT, 11))
        self.l_count.pack(side="right")
        self.l_bar = ttk.Progressbar(now, mode="determinate", maximum=1)
        self.l_bar.pack(fill="x", pady=(6, 4))
        row = ttk.Frame(now)
        row.pack(fill="x")
        self.l_sub = ttk.Label(row, text="Choose what to learn, then press Start learning (or the Space bar).",
                               style="Muted.TLabel", justify="left", wraplength=560)
        self.l_sub.pack(side="left", fill="x", expand=True)
        row.bind("<Configure>", lambda e: self.l_sub.configure(wraplength=max(200, e.width - 200)))
        self.l_again = ttk.Button(row, text="", style="Small.TButton")

        music = self.card(tab, "Music")
        music.grid(row=1, column=1, sticky="nsew", pady=(12, 0))
        self.l_music = self.make_panel(music, self.listen_learn)
        self.l_music.pack(fill="both", expand=True)
        for var in (self.l_mode, self.l_from, self.l_to, self.l_hand):
            var.trace_add("write", lambda *a: self.schedule_view("l"))

    def setup_learn_for_piece(self):
        ref = self.full_ref
        self.l_music.set_piece(ref)
        self.l_again.pack_forget()
        if ref is None:
            return
        spots = ref["all_spots"]
        self.l_unit.config(text=f"{ref['unit'].capitalize()}s")
        self.set_spin_limits("l", spots)
        self.l_mode.set("all")
        self.l_from.set(spots[0])
        self.l_to.set(spots[-1])
        self.fill_hands(self.l_hands, self.l_hand, ref["hands"])
        self.l_main.config(text="Ready", foreground=C["ink"])
        self.l_count.config(text="")
        self.l_bar.configure(value=0)
        self.l_sub.config(text="Choose what to learn, then press Start learning (or the Space bar).")
        self.update_view("l")

    def listen_learn(self):
        if self.busy == "listen":
            self.stop.set()
            return
        full = self.require_piece()
        if full is None or self.busy:
            return
        spots, hand = self.practice_choice(self.l_mode, self.l_from, self.l_to, self.l_hand)
        try:
            ref = pc.load_reference(full["name"], spots, hand)
        except SystemExit as e:
            messagebox.showwarning("Listen", str(e))
            return
        self.listen(self.l_music, ref["notes"], 0.75, "Playing at 75% speed. Click Stop to stop.",
                    pedal=ref.get("pedal"))

    def start_learn(self):
        full, port = self.require_piece(), None
        if full is None or self.busy or not (port := self.require_port()):
            return
        spots, hand = self.practice_choice(self.l_mode, self.l_from, self.l_to, self.l_hand)
        try:
            ref = pc.load_reference(full["name"], spots, hand)
        except SystemExit as e:
            messagebox.showwarning("Learn", str(e))
            return
        self.settings["learn_redo"] = self.l_redo.get()
        unit = ref["unit"].capitalize()
        panel = self.l_music
        self.l_result = None
        started = time.time()
        self.l_again.pack_forget()
        self.l_main.config(foreground=C["accent"])
        self.l_sub.config(text="Play the notes that light up. Take your time. A wrong note means you play it again"
                          + (" from the start of the measure." if self.l_redo.get() == "measure" else "."))

        def progress(done, total, measure, mistakes):
            self.l_main.config(text=f"{unit} {measure}" if measure is not None else "Ready")
            self.l_count.config(text=f"{done} of {total} notes   ·   {mistakes} wrong")
            self.l_bar.configure(maximum=max(1, total), value=done)

        def finished(summary):
            self.l_result = summary
            self.stop.set()  # ends the keyboard loop below

        self.update_view("l")
        panel.start_learn(ref, self.l_redo.get() == "measure", self.l_hide.get(), progress, finished)

        def work():
            with mido.open_input(port) as keys:
                for _ in keys.iter_pending():
                    pass
                while not self.stop.is_set():
                    for msg in keys.iter_pending():
                        if msg.type in ("note_on", "note_off"):
                            self.ui(panel.note_event, is_note_on(msg), msg.note)
                    time.sleep(0.002)

        def done(_):
            s = self.l_result
            if s is None:
                panel.stop_learn()
                self.l_main.config(text="Stopped", foreground=C["ink"])
                self.l_sub.config(text="Press Start learning to begin again.")
                return
            minutes = (time.time() - started) / 60
            took = f"{minutes:.0f} min" if minutes >= 1 else "under a minute"
            spots_wrong = sorted(m for m in s["by_measure"] if m is not None)
            if not s["mistakes"]:
                self.l_main.config(text="Perfect!", foreground=C["good"])
                tip = ("Every note right the first time. Try it with Test myself on." if not self.l_hide.get()
                       else "Every note right, reading it yourself. Time to practice it with the metronome!")
            else:
                self.l_main.config(text="Done!", foreground=C["accent"])
                tip = (f"{s['mistakes']} wrong note{'s' * (s['mistakes'] > 1)}, in {ref['unit']}"
                       f"{'s' * (len(spots_wrong) > 1)} {pc.compress(spots_wrong)}. The red notes needed another "
                       "try. Learn them again until they're all green.")
                lo, hi = min(spots_wrong), max(spots_wrong)
                self.l_again.config(text=f"Learn {ref['unit']}{'s' if lo != hi else ''} {pc.range_text(lo, hi)}",
                                    command=lambda: self.learn_range(lo, hi))
                self.l_again.pack(side="right")
            self.l_sub.config(text=f"You played all {s['chords']} notes and chords ({took}). {tip}")

        self.run_bg("learn", work, done)

    def learn_range(self, lo, hi):
        self.l_mode.set("range")
        self.l_from.set(lo)
        self.l_to.set(hi)
        self.update_view("l")
        self.l_again.pack_forget()
        self.l_main.config(text="Ready", foreground=C["ink"])
        self.l_sub.config(text="Press Start learning (or the Space bar) when you're ready.")

    # ------------------------------------------------------------ practice
    def build_practice(self, tab):
        tab.columnconfigure(1, weight=1)
        tab.rowconfigure(1, weight=1)
        left = ttk.Frame(tab, width=360)
        left.grid(row=0, column=0, rowspan=2, sticky="nsw", padx=(0, 14))

        setup = self.card(left, "What to practice", "practice_setup")
        setup.pack(fill="x")
        frame, self.p_mode, self.p_from, self.p_to, self.p_unit = self.range_controls(setup, "p")
        frame.pack(anchor="w")
        ttk.Label(setup, text="Hands", style="H2.TLabel").pack(anchor="w", pady=(12, 4))
        self.p_hand = tk.StringVar(value="all")
        self.p_hands = ttk.Frame(setup)
        self.p_hands.pack(anchor="w")

        tempo = self.card(left, "Tempo and metronome")
        tempo.pack(fill="x", pady=(12, 0))
        self.p_bpm = tk.IntVar(value=60)
        self.p_bpm.trace_add("write", lambda *a: self.practice_tempo_changed())
        self.p_score_labels = []
        self.tempo_controls(tempo, self.p_bpm, self.p_score_labels).pack(fill="x")
        quick = ttk.Frame(tempo)
        quick.pack(anchor="w", pady=(6, 0))
        for pct in (50, 75, 100):
            ttk.Button(quick, text=f"{pct}%", style="Small.TButton",
                       command=lambda p=pct: self.p_bpm.set(round(self.score_bpm() * p / 100))).pack(side="left", padx=(0, 6))
        help_icon(quick, "Percent of the score's tempo. Start at 50 to 75% and speed up once it's clean. "
                         "The tempo you set is remembered for each piece.").pack(side="left")
        self.p_metro = tk.BooleanVar(value=True)
        row = ttk.Frame(tempo)
        row.pack(anchor="w", pady=(12, 0))
        self.p_metro_check = ttk.Checkbutton(row, text="Play along with the metronome", variable=self.p_metro)
        self.p_metro_check.pack(side="left")
        help_icon(row, "On: count-in, clicks, and your timing is checked. Off: play at your own pace; only notes "
                       "and big pauses are checked. Recording then stops 4 s after you finish.").pack(side="left", padx=6)
        self.p_metro_note = ttk.Label(tempo, text="", style="Muted.TLabel", wraplength=300)
        self.p_metro_note.pack(anchor="w")
        row = ttk.Frame(tempo)
        row.pack(anchor="w", pady=(8, 0))
        ttk.Label(row, text="Count-in").pack(side="left")
        self.p_countin = tk.IntVar(value=1)
        ttk.Spinbox(row, from_=1, to=4, textvariable=self.p_countin, width=3).pack(side="left", padx=6)
        ttk.Label(row, text="bar(s)").pack(side="left")
        self.p_sound = tk.BooleanVar(value=self.settings.get("sound", True))
        ttk.Checkbutton(row, text="Click sound", variable=self.p_sound).pack(side="left", padx=(16, 0))

        buttons = ttk.Frame(left)
        buttons.pack(fill="x", pady=(14, 0))
        b = ttk.Button(buttons, text="▶  Start", style="Accent.TButton", command=self.start_practice)
        b.pack(side="left")
        self.start_widgets.append(b)
        b = ttk.Button(buttons, text="■  Stop", style="Stop.TButton", command=self.stop.set)
        b.pack(side="left", padx=8)
        self.stop_widgets.append(b)

        now = self.card(tab, "Now", "practice_now")
        now.grid(row=0, column=1, sticky="new")
        self.p_beat = BeatDisplay(now, compact=True)
        self.p_beat.pack(fill="x")
        self.p_beat.reset("Ready", "Choose your settings on the left, then press Start.")

        main = self.card(tab, "Music and feedback", "practice_result")
        main.grid(row=1, column=1, sticky="nsew", pady=(12, 0))
        self.tour_targets["practice_music"] = main
        top = ttk.Frame(main)
        top.pack(fill="x")
        self.p_page = tk.StringVar(value="music")
        self.page_switch(top, self.p_page, [("Music", "music"), ("Feedback", "feedback")], "p").pack(side="left")
        self.p_last = ttk.Label(top, text="", font=(FONT, 11, "bold"))
        self.p_last.pack(side="right")
        pages = ttk.Frame(main)
        pages.pack(fill="both", expand=True, pady=(10, 0))
        pages.rowconfigure(0, weight=1)
        pages.columnconfigure(0, weight=1)
        self.p_music = self.make_panel(pages, self.listen_practice)
        self.p_music.grid(row=0, column=0, sticky="nsew")
        result = ttk.Frame(pages)
        result.grid(row=0, column=0, sticky="nsew")
        self.p_pages = {"music": self.p_music, "feedback": result}
        self.show_page("p", "music")
        for var in (self.p_mode, self.p_from, self.p_to, self.p_hand):
            var.trace_add("write", lambda *a: self.schedule_view("p"))

        head = ttk.Frame(result)
        head.pack(fill="x")
        self.p_score = ttk.Label(head, text="--", style="Big.TLabel")
        self.p_score.pack(side="left")
        self.p_sub = ttk.Label(head, text="Your score appears here after you play.", style="Muted.TLabel",
                               justify="left")
        self.p_sub.pack(side="left", padx=16)
        strip_head = ttk.Frame(result)
        strip_head.pack(fill="x", pady=(8, 4))
        ttk.Label(strip_head, text="Measures", style="H2.TLabel").pack(side="left")
        ttk.Label(strip_head, text="   click one to drill it", style="Muted.TLabel").pack(side="left")
        legend(strip_head).pack(side="right")
        self.p_strip = HeatStrip(result, on_click=lambda spot: self.go_drill(spot, spot),
                                 empty_text="Each measure gets a colored box after you play.")
        self.p_strip.pack(fill="x")
        self.p_report = ReportView(result, height=8)
        self.p_report.pack(fill="both", expand=True, pady=(10, 0))
        actions = ttk.Frame(result)
        actions.pack(fill="x", pady=(10, 0))
        self.p_listen = ttk.Button(actions, text="Listen to my take", command=self.listen_take)
        self.p_listen.pack(side="left")
        Tooltip(self.p_listen, "Hear your last attempt the way you played it: as loud and soft as you played "
                               "each note, with your pedal.")
        b = ttk.Button(actions, text="Save as video / audio...",
                       command=lambda: self.open_recordings(self.last_take))
        b.pack(side="left", padx=(8, 0))
        Tooltip(b, "Save this attempt (or an earlier one) as a video with falling notes (.mp4), as audio "
                   "(.mp3 / .wav) or as MIDI.")
        ttk.Button(actions, text="See trouble spots",
                   command=lambda: self.nb.select(self.tabs["Trouble spots"])).pack(side="left", padx=8)

    def score_bpm(self):
        return (self.full_ref or {}).get("bpm") or 100

    def practice_tempo_changed(self):
        """Remember the practice tempo for this piece as soon as it's changed (not only when Start is pressed)."""
        bpm = tempo_in(self.p_bpm)
        if self.tempo_loading or self.full_ref is None or bpm is None:
            return
        self.settings.setdefault("tempo", {})[self.full_ref["name"]] = bpm
        self.save_settings_soon()

    def setup_practice_for_piece(self):
        ref = self.full_ref
        self.p_music.set_piece(ref)
        self.p_last.config(text="")
        if ref is None:
            return
        spots = ref["all_spots"]
        self.p_unit.config(text=f"{ref['unit'].capitalize()}s")
        self.set_spin_limits("p", spots)
        self.p_mode.set("all")
        self.p_from.set(spots[0])
        self.p_to.set(spots[-1])
        self.fill_hands(self.p_hands, self.p_hand, ref["hands"])
        tempos = self.settings.setdefault("tempo", {})
        self.tempo_loading = True
        try:
            self.p_bpm.set(tempos.get(ref["name"], round(self.score_bpm() * 0.75)))
        finally:
            self.tempo_loading = False
        for label in self.p_score_labels:
            label.config(text=f"score tempo {self.score_bpm():g}" if ref["has_beats"] else "")
        if ref["has_beats"]:
            self.p_metro_check.state(["!disabled"])
            self.p_metro.set(True)
            self.p_metro_note.config(text="")
        else:
            self.p_metro_check.state(["disabled"])
            self.p_metro.set(False)
            self.p_metro_note.config(text="This piece was recorded, so it has no beats for the metronome. "
                                          "Import sheet music to use it.")
        self.p_strip.set([], {})
        self.update_view("p")

    def practice_choice(self, mode, lo_var, hi_var, hand_var):
        spots = None
        if mode.get() == "range":
            lo, hi = get_int(lo_var, 1), get_int(hi_var, 1)
            spots = (min(lo, hi), max(lo, hi))
        hand = None if hand_var.get() == "all" else hand_var.get()
        return spots, hand

    def start_practice(self):
        full, port = self.require_piece(), None
        if full is None or not (port := self.require_port()):
            return
        spots, hand = self.practice_choice(self.p_mode, self.p_from, self.p_to, self.p_hand)
        try:
            ref = pc.load_reference(full["name"], spots, hand)
        except SystemExit as e:
            messagebox.showwarning("Practice", str(e))
            return
        metronome = self.p_metro.get() and ref["has_beats"]
        bpm = self.read_tempo(self.p_bpm, "Practice")
        if bpm is None:
            return
        self.settings.setdefault("tempo", {})[full["name"]] = bpm
        self.settings["sound"] = self.p_sound.get()
        self.save_settings_soon()
        clicker = pc.Clicker(self.p_sound.get()) if metronome else None
        if metronome:
            self.p_beat.reset("Get ready", f"{bpm} BPM. Listen to the count-in.", beats=ref["beats_per_bar"])
        else:
            self.p_beat.reset("Your turn", "")
        count_in = max(1, get_int(self.p_countin, 1))
        panel = self.p_music
        self.update_view("p")
        self.show_page("p", "music")
        panel.start_live(ref, bpm, metronome, count_in * ref["beats_per_bar"] if metronome else 0)

        def work():
            return pc.run_attempt(ref, port, bpm, metronome, count_in, clicker, "practice",
                                  on_beat=self.beat_callback(self.p_beat, panel),
                                  on_status=self.status_callback(self.p_beat), stop=self.stop,
                                  on_note=self.note_callback(panel))

        def done(result):
            res, take = result
            panel.stop_live()
            if not res:
                self.p_beat.reset("Nothing played", "Press Start and play along after the count-in.")
                return
            self.last_take = take
            self.p_beat.reset("Done!", "The notes are colored by how they went. Feedback has the details. "
                                       "Press Start to go again.")
            self.show_result(ref, res)
            panel.show_results(ref["notes"][:res["total"]], res, pc.describe)
            self.refresh_trouble()
            self.refresh_home()

        self.run_bg("practice", work, done)

    def show_result(self, ref, res):
        color = C["good"] if res["score"] >= 0.9 else C["warn"] if res["score"] >= 0.7 else C["bad"]
        self.p_score.config(text=f"{res['score']:.0%}", foreground=color)
        self.p_last.config(text=f"Last score: {res['score']:.0%}", foreground=color)
        lines = [f"Notes: {res['note_score']:.0%}   ({res['correct']} of {res['total']} right)"]
        if res["timing_score"] is not None:
            lines.append(f"Timing: {res['timing_score']:.0%} on the beat")
        if res["hesitations"]:
            lines.append(f"Pauses: {res['hesitations']}")
        self.p_sub.config(text="\n".join(lines))
        self.p_strip.set(sorted(res["notes_per_spot"]), result_severity(res))

        view = self.p_report
        view.clear()
        if res.get("partial"):
            view.add("You stopped early, so only the part you played was graded.\n", "muted")
        if res["lag"] >= 0.03:
            view.add(f"You play about {res['lag'] * 1000:.0f} ms behind the click overall. Part of that is audio "
                     "delay, so it isn't counted against you.\n", "muted")
        by_spot = {}
        for e in res["events"]:
            by_spot.setdefault(e["spot"], []).append(e)
        problems = 0
        for spot in sorted(res["notes_per_spot"]):
            evs = by_spot.get(spot, [])
            drift = res["spot_offsets"].get(spot, 0)
            if not evs and abs(drift) < pc.DRIFT_MS:
                continue
            problems += 1
            view.add(f"{pc.spot_label(ref, spot)}  ", "h")
            view.add_button("Drill it", lambda s=spot: self.go_drill(s, s))
            view.add("\n")
            main = [e for e in evs if e["kind"] not in ("late", "early")]
            for e in main[:5]:
                view.add(f"•  {pc.describe(e)}\n", "bullet")
            if len(main) > 5:
                view.add(f"•  ... and {len(main) - 5} more\n", "bullet", "muted")
            late = sum(e["kind"] == "late" for e in evs)
            early = sum(e["kind"] == "early" for e in evs)
            if late or early or abs(drift) >= pc.DRIFT_MS:
                feel = "rushing" if drift <= -pc.DRIFT_MS else "dragging" if drift >= pc.DRIFT_MS else "uneven"
                view.add(f"•  timing {feel}: {late} late, {early} early (average {drift:+d} ms)\n", "bullet")
        clean = [s for s in res["notes_per_spot"] if s not in by_spot and abs(res["spot_offsets"].get(s, 0)) < pc.DRIFT_MS]
        if not problems:
            view.add("No problems found. Well played!\n", "good")
            view.add("Try it a bit faster next time.\n", "muted")
        elif clean:
            view.add(f"\nClean {ref['unit']}s: {pc.compress(clean)}\n", "good")
        trouble = pc.find_trouble(self.full_ref) if self.full_ref else None
        if trouble and trouble["spots"]:
            worst = trouble["spots"][0]
            view.add("\nThe coach says\n", "h")
            view.add(f"Over your last {trouble['attempts']} attempts, the trickiest spot is "
                     f"{ref['unit']} {worst['spot']}. {worst['tips'][0] if worst['tips'] else ''}  ")
            lo, hi = worst["range"]
            view.add_button(f"Drill {pc.range_text(lo, hi)}", lambda: self.go_drill(lo, hi))
            view.add("\n")

    # ------------------------------------------------------------ trouble spots
    def build_trouble(self, tab):
        tab.columnconfigure(0, weight=3)
        tab.columnconfigure(1, weight=2)
        tab.rowconfigure(1, weight=1)
        mapc = self.card(tab, "Measure map (your recent attempts)")
        mapc.grid(row=0, column=0, columnspan=2, sticky="ew")
        self.t_strip = HeatStrip(mapc, on_click=lambda spot: self.go_drill(spot, spot),
                                 empty_text="Practice this piece to fill in the map.")
        self.t_strip.pack(fill="x")
        foot = ttk.Frame(mapc)
        foot.pack(fill="x", pady=(8, 0))
        self.t_legends = {"spots": legend(foot),
                          "patterns": legend(foot, ("low risk", "some risk", "likely trouble", ""))}
        self.t_legends["spots"].pack(side="left")
        self.t_map_hint = ttk.Label(foot, text="Click a measure to drill it.", style="Muted.TLabel")
        self.t_map_hint.pack(side="right")

        lst = self.card(tab, "What's going wrong, and how to fix it", "trouble_list")
        lst.grid(row=1, column=0, sticky="nsew", pady=(12, 0), padx=(0, 12))
        self.t_mode = tk.StringVar(value=self.settings.get("trouble_view", "spots"))
        switch = ttk.Frame(lst)
        switch.pack(fill="x", pady=(0, 8))
        for text, value in (("By measure", "spots"), ("Patterns across runs", "patterns")):
            ttk.Radiobutton(switch, text=text, value=value, variable=self.t_mode, style="Small.Toolbutton",
                            takefocus=False, command=self.trouble_mode_changed).pack(side="left", padx=(0, 2))
        help_icon(switch, "By measure: the measures that went wrong in your last 10 attempts, and why.\n\n"
                          "Patterns across runs: compares all your runs (up to 30) to find what kinds of notes "
                          "trip you up (like big jumps, or sharps and flats), where you'll struggle (also in "
                          "measures you haven't practiced much), notes that keep going wrong, places where you "
                          "slow down, and what's getting better.").pack(side="left", padx=(8, 0))
        self.t_report = ReportView(lst, height=14)
        self.t_patterns = ReportView(lst, height=14)
        (self.t_patterns if self.t_mode.get() == "patterns" else self.t_report).pack(fill="both", expand=True)

        prog = self.card(tab, "Progress")
        prog.grid(row=1, column=1, sticky="nsew", pady=(12, 0))
        self.t_chart = ProgressChart(prog)
        self.t_chart.pack(fill="x")
        self.t_summary = ttk.Label(prog, text="", style="Muted.TLabel", justify="left", wraplength=380)
        self.t_summary.pack(anchor="w", pady=(8, 0))
        keys = ttk.Frame(prog)
        keys.pack(anchor="w", pady=(6, 0))
        for color, text in ((C["accent"], "practice run"), (C["downbeat"], "drill run")):
            dot = tk.Canvas(keys, width=10, height=10, bg=C["bg"], highlightthickness=0)
            dot.create_oval(1, 1, 9, 9, fill=color, outline="")
            dot.pack(side="left", padx=(0, 4))
            ttk.Label(keys, text=text, style="Muted.TLabel").pack(side="left", padx=(0, 12))
        ttk.Button(prog, text="Clear history for this piece", command=self.clear_history).pack(anchor="w", pady=(14, 0))

    def refresh_trouble(self):
        if not hasattr(self, "t_report"):
            return
        ref = self.full_ref
        view = self.t_report
        view.clear()
        if ref is None:
            self.t_strip.set([], {})
            self.t_chart.set([])
            view.add("Choose a piece first.", "muted")
            return
        trouble = pc.find_trouble(ref)
        self.t_strip.set(ref["all_spots"], trouble["rates"])
        self.map_key("spots")
        if self.t_mode.get() == "patterns":
            self.show_patterns(ref)
        attempts = pc.load_log().get(ref["name"], [])
        self.t_chart.set(attempts)
        if attempts:
            scores = [a["score"] for a in attempts]
            recent = scores[-5:]
            self.t_summary.config(text=f"{len(attempts)} attempts.  Best {max(scores):.0%}.  "
                                       f"Average of the last {len(recent)}: {sum(recent) / len(recent):.0%}.")
        else:
            self.t_summary.config(text="")
        if not trouble["attempts"]:
            view.add("No practice yet\n", "h")
            view.add(f"Play {friendly(ref['name'])} on the Practice tab. The coach then shows which "
                     f"{ref['unit']}s give you trouble, and why.\n")
            return
        view.add(f"Based on your last {trouble['attempts']} attempt{'s' * (trouble['attempts'] > 1)}.\n", "muted")
        if not trouble["spots"]:
            view.add("\nNo trouble spots! Everything has been clean recently.\n", "good")
            view.add("Try a faster tempo, or move on to the next piece.\n")
        for rank, t in enumerate(trouble["spots"][:8], 1):
            s = t["stats"]
            view.add(f"{rank}.  {pc.spot_label(ref, t['spot'])}", "h")
            view.add(f"   problems in {s['bad_attempts']} of {s['attempts']} attempts   ", "muted")
            lo, hi = t["range"]
            view.add_button(drill_label(ref["unit"], lo, hi), lambda a=lo, b=hi: self.go_drill(a, b))
            view.add("\n")
            for tip in t["tips"] or ["Small slips here. Play it a few more times."]:
                view.add(f"•  {tip}\n", "bullet")
        if trouble["solid"]:
            view.add(f"\nSolid {ref['unit']}s (no problems lately): {pc.compress(trouble['solid'])}\n", "good")

    def trouble_mode_changed(self):
        mode = self.t_mode.get()
        self.settings["trouble_view"] = mode
        self.t_report.pack_forget()
        self.t_patterns.pack_forget()
        (self.t_patterns if mode == "patterns" else self.t_report).pack(fill="both", expand=True)
        self.refresh_trouble()

    def map_key(self, kind):
        """The measure map's key: 'spots' (how your recent attempts went) or 'patterns' (risk)."""
        for legend_frame in self.t_legends.values():
            legend_frame.pack_forget()
        self.t_legends[kind].pack(side="left")
        self.t_map_hint.config(text="Click a measure to drill it." if kind == "spots" else
                               "Risk of trouble, from your runs and the kinds of notes in each measure. "
                               "Click one to drill it.")

    def show_patterns(self, ref):
        """Patterns across all your runs (struggle_finder), and the map colored by risk."""
        view = self.t_patterns
        view.clear()
        try:
            pat = sf.find_patterns(ref)
        except SystemExit as e:
            view.add(str(e) + "\n", "muted")
            return
        if (why := sf.not_enough(pat, friendly(ref["name"]))):
            view.add("Not enough runs yet\n", "h")
            view.add("Patterns compares all your runs of a piece to find what you, in particular, find hard.\n\n")
            view.add(why + "\n")
            return
        line = pat.get("line", 0.12)
        self.t_strip.set(ref["all_spots"], {s: 0.0 if r < 0.5 * line else 0.05 if r < line else 0.5
                                            for s, r in pat["risk"].items()})
        self.map_key("patterns")
        view.add(f"From your last {pat['runs']} runs ({pat['played']:,} notes played).\n", "muted")
        for title, entries in sf.patterns_sections(pat, ref):
            view.add(title + "\n", "h")
            for e in entries:
                view.add_rich("•  " + e["text"] + "  ", "bullet")
                if e["drill"]:
                    lo, hi = e["drill"]
                    view.add_button(drill_label(ref["unit"], lo, hi), lambda a=lo, b=hi: self.go_drill(a, b))
                view.add("\n")
                if e["tip"]:
                    view.add(e["tip"] + "\n", "tip")

    def clear_history(self):
        ref = self.full_ref
        if ref is None or not messagebox.askyesno(
                "Clear history", f"Delete all practice history for '{friendly(ref['name'])}'?\n\n"
                                 "Your recordings are kept. This can't be undone."):
            return
        log = pc.load_log()
        log.pop(ref["name"], None)
        pc.LOG_PATH.write_text(json.dumps(log, indent=1))
        self.refresh_trouble()
        self.refresh_home()

    # ------------------------------------------------------------ drill
    def build_drill(self, tab):
        tab.columnconfigure(1, weight=1)
        tab.rowconfigure(0, weight=1)
        left = ttk.Frame(tab)
        left.grid(row=0, column=0, sticky="nsw", padx=(0, 14))
        setup = self.card(left, "Drill setup", "drill_setup")
        setup.pack(fill="x")
        ttk.Label(setup, text="Spot to drill", style="H2.TLabel").pack(anchor="w")
        row = ttk.Frame(setup)
        row.pack(anchor="w", pady=(4, 0))
        self.d_unit = ttk.Label(row, text="Measures")
        self.d_unit.pack(side="left")
        self.d_from, self.d_to = tk.IntVar(value=1), tk.IntVar(value=1)
        a = ttk.Spinbox(row, from_=0, to=999, textvariable=self.d_from, width=5)
        a.pack(side="left", padx=6)
        ttk.Label(row, text="to").pack(side="left")
        b = ttk.Spinbox(row, from_=0, to=999, textvariable=self.d_to, width=5)
        b.pack(side="left", padx=6)
        self.d_spin = (a, b)
        row = ttk.Frame(setup)
        row.pack(anchor="w", pady=(6, 0))
        ttk.Button(row, text="Use my worst spot", command=self.use_worst).pack(side="left")
        help_icon(row, "Picks the measure that has gone wrong most in your recent attempts (see Trouble spots).").pack(side="left", padx=6)
        self.d_why = ttk.Label(setup, text="", style="Muted.TLabel", wraplength=320, justify="left")
        self.d_why.pack(anchor="w", pady=(4, 0))
        ttk.Label(setup, text="Hands", style="H2.TLabel").pack(anchor="w", pady=(12, 4))
        self.d_hand = tk.StringVar(value="all")
        self.d_hands = ttk.Frame(setup)
        self.d_hands.pack(anchor="w")

        ttk.Label(setup, text="Tempo", style="H2.TLabel").pack(anchor="w", pady=(12, 4))
        grid = ttk.Frame(setup)
        grid.pack(anchor="w")
        self.d_tempo_grid = grid
        self.d_start, self.d_target = tk.IntVar(value=60), tk.IntVar(value=100)
        ttk.Label(grid, text="Start at").grid(row=0, column=0, sticky="w")
        ttk.Spinbox(grid, from_=TEMPO_MIN, to=TEMPO_MAX, textvariable=self.d_start, width=5).grid(row=0, column=1, padx=6)
        ttk.Label(grid, text="BPM").grid(row=0, column=2, sticky="w")
        help_icon(grid, "The drill starts at exactly this tempo. Change it during a drill and the next run "
                        "uses the new tempo. Remembered for each piece.").grid(row=0, column=3, padx=(6, 0))
        ttk.Label(grid, text="Goal").grid(row=1, column=0, sticky="w", pady=(6, 0))
        ttk.Spinbox(grid, from_=TEMPO_MIN, to=TEMPO_MAX, textvariable=self.d_target, width=5).grid(row=1, column=1, padx=6, pady=(6, 0))
        ttk.Label(grid, text="BPM").grid(row=1, column=2, sticky="w", pady=(6, 0))
        for var in (self.d_start, self.d_target):
            var.trace_add("write", lambda *a: self.drill_tempo_changed())
        # shown when you've drilled the chosen spot before (filled in by update_drill_last)
        self.d_last_row = ttk.Frame(setup)
        self.d_last = ttk.Label(self.d_last_row, text="", style="Muted.TLabel")
        self.d_last.pack(side="left")
        self.d_last_btn = ttk.Button(self.d_last_row, text="", style="Small.TButton",
                                     command=lambda: self.d_last_bpm and self.d_start.set(self.d_last_bpm))
        self.d_last_btn.pack(side="left", padx=(8, 0))
        self.d_metro = tk.BooleanVar(value=True)
        self.d_metro_check = ttk.Checkbutton(setup, text="Use the metronome", variable=self.d_metro)
        self.d_metro_check.pack(anchor="w", pady=(6, 0))
        b = ttk.Button(left, text="Start drill", style="Accent.TButton", command=self.start_drill)
        b.pack(anchor="w", pady=(14, 0))
        self.start_widgets.append(b)

        right = ttk.Frame(tab)
        right.grid(row=0, column=1, sticky="nsew")
        right.rowconfigure(1, weight=1)
        right.columnconfigure(0, weight=1)
        status = self.card(right, "Drill")
        status.grid(row=0, column=0, sticky="ew")
        head = ttk.Frame(status)
        head.pack(fill="x")
        self.d_label = ttk.Label(head, text="No drill running", style="H2.TLabel")
        self.d_label.pack(side="left")
        step = pc.TEMPO_STEP
        faster = ttk.Button(head, text=f"+{step}", style="Small.TButton", width=4, takefocus=False,
                            command=lambda: self.nudge_drill(step))
        faster.pack(side="right")
        self.d_tempo = ttk.Label(head, text="", style="Muted.TLabel", font=(FONT, 11))
        self.d_tempo.pack(side="right", padx=8)
        slower = ttk.Button(head, text=f"−{step}", style="Small.TButton", width=4, takefocus=False,
                            command=lambda: self.nudge_drill(-step))
        slower.pack(side="right")
        Tooltip(faster, f"Faster: the next run is {step} BPM faster.")
        Tooltip(slower, f"Slower: the next run is {step} BPM slower.")
        self.d_tempo_btns = (slower, faster)
        streak = ttk.Frame(status)
        streak.pack(fill="x", pady=(8, 0))
        ttk.Label(streak, text="Clean runs in a row:").pack(side="left")
        self.d_streak = tk.Canvas(streak, width=96, height=22, bg=C["bg"], highlightthickness=0)
        self.d_streak.pack(side="left", padx=8)
        help_icon(streak, f"A clean run scores {pc.CLEAN:.0%} or more with no pauses. {pc.CLEAN_RUNS} in a row "
                          f"raise the tempo by {pc.TEMPO_STEP} BPM. Scoring below 60% twice lowers it.").pack(side="left")
        self.d_end = ttk.Button(streak, text="End drill", command=self.end_drill, takefocus=False)
        self.d_end.pack(side="right")
        b = ttk.Button(streak, text="■  Stop", style="Stop.TButton", command=self.stop.set, takefocus=False)
        b.pack(side="right", padx=8)
        self.stop_widgets.append(b)
        self.d_play = ttk.Button(streak, text="▶  Play a run   (Space)", style="Accent.TButton",
                                 command=self.drill_run, takefocus=False)
        self.d_play.pack(side="right")
        self.d_beat = BeatDisplay(status, compact=True)
        self.d_beat.pack(fill="x", pady=(8, 0))
        self.d_beat.reset("Set up a drill", "Choose a spot on the left and press Start drill.")

        main = self.card(right, "Music and runs")
        main.grid(row=1, column=0, sticky="nsew", pady=(12, 0))
        top = ttk.Frame(main)
        top.pack(fill="x")
        self.d_page = tk.StringVar(value="music")
        self.page_switch(top, self.d_page, [("Music", "music"), ("Runs", "runs")], "d").pack(side="left")
        pages = ttk.Frame(main)
        pages.pack(fill="both", expand=True, pady=(10, 0))
        pages.rowconfigure(0, weight=1)
        pages.columnconfigure(0, weight=1)
        self.d_music = self.make_panel(pages, self.listen_drill)
        self.d_music.grid(row=0, column=0, sticky="nsew")
        self.d_log = ReportView(pages, height=8)
        self.d_log.grid(row=0, column=0, sticky="nsew")
        self.d_pages = {"music": self.d_music, "runs": self.d_log}
        self.show_page("d", "music")
        for var in (self.d_from, self.d_to, self.d_hand):
            var.trace_add("write", lambda *a: self.schedule_view("d"))
        self.draw_streak(0)

    def draw_streak(self, streak):
        c = self.d_streak
        c.delete("all")
        for i in range(pc.CLEAN_RUNS):
            x = 4 + i * 28
            c.create_oval(x, 2, x + 18, 20, fill=C["good"] if i < streak else C["dim"], outline="")

    def setup_drill_for_piece(self):
        ref = self.full_ref
        if not hasattr(self, "d_hands"):
            return
        self.d_music.set_piece(ref)
        if ref is None:
            self.d_last_row.pack_forget()
            return
        if self.session:
            self.end_drill()
        spots = ref["all_spots"]
        self.d_unit.config(text=f"{ref['unit'].capitalize()}s")
        for w in self.d_spin:
            w.configure(from_=spots[0], to=spots[-1])
        self.d_from.set(spots[0])
        self.d_to.set(min(spots[0] + 1, spots[-1]))
        self.d_why.config(text="")
        self.fill_hands(self.d_hands, self.d_hand, ref["hands"])
        saved = self.settings.get("drill_tempo", {}).get(ref["name"], {})
        target = saved.get("goal") or round(self.score_bpm())
        start = saved.get("start") or max(pc.MIN_BPM, round(round(self.score_bpm()) * 0.7 / pc.TEMPO_STEP) * pc.TEMPO_STEP)
        self.tempo_loading = True
        try:
            self.d_target.set(target)
            self.d_start.set(start)
        finally:
            self.tempo_loading = False
        if ref["has_beats"]:
            self.d_metro_check.state(["!disabled"])
            self.d_metro.set(True)
        else:
            self.d_metro_check.state(["disabled"])
            self.d_metro.set(False)
        self.update_view("d")

    def go_drill(self, lo, hi):
        if self.full_ref is None or self.busy:
            return
        if self.session:
            self.end_drill()
        self.d_from.set(lo)
        self.d_to.set(hi)
        self.d_why.config(text="")
        self.nb.select(self.tabs["Drill"])

    def use_worst(self):
        ref = self.require_piece()
        if ref is None:
            return
        try:
            (lo, hi), why = pc.worst_range(ref)
        except SystemExit as e:
            messagebox.showinfo("Drill", str(e))
            return
        self.d_from.set(lo)
        self.d_to.set(hi)
        self.d_why.config(text=why)

    def start_drill(self):
        full = self.require_piece()
        if full is None:
            return
        lo, hi = get_int(self.d_from, 1), get_int(self.d_to, 1)
        lo, hi = min(lo, hi), max(lo, hi)
        hand = None if self.d_hand.get() == "all" else self.d_hand.get()
        try:
            ref = pc.load_reference(full["name"], (lo, hi), hand)
        except SystemExit as e:
            messagebox.showwarning("Drill", str(e))
            return
        metronome = self.d_metro.get() and ref["has_beats"]
        start = self.read_tempo(self.d_start, "Drill")
        goal = start and self.read_tempo(self.d_target, "Drill")
        if not start or not goal:
            return
        raised = metronome and start > goal
        if raised:  # the goal can't be below where you start
            goal = start
            self.d_target.set(goal)
        session = pc.DrillSession(full, ref, metronome, start, goal)  # starts at exactly `start`
        self.session = session
        self.d_applied = (start, goal)
        self.settings.setdefault("drill_tempo", {})[full["name"]] = {"start": start, "goal": goal}
        self.save_settings_soon()
        self.d_clicker = pc.Clicker(self.settings.get("sound", True)) if metronome else None
        self.d_runs = 0
        self.d_log.clear()
        self.d_log.add(f"Drilling {session.label}{f', {hand} hand' if hand else ''}.\n", "h")
        if metronome:
            self.d_log.add(f"Starting at {session.bpm} BPM, goal {session.target} BPM."
                           + (" Your start was above the goal, so the goal is now the same." if raised else "")
                           + f" Change the tempo any time with −{pc.TEMPO_STEP} / +{pc.TEMPO_STEP} at the top.\n",
                           "muted")
        self.d_log.add(f"Press Play a run (or the Space bar), listen to the count-in, then play. "
                       f"Get {pc.CLEAN_RUNS} clean runs in a row to move on.\n", "muted")
        self.update_drill_status()
        self.d_beat.reset("Ready", "Press Play a run (or Space) when you're ready. Click Listen to hear it first.",
                          beats=ref["beats_per_bar"])
        self.update_view("d")
        self.show_page("d", "music")
        self.update_controls()

    def update_drill_status(self):
        s = self.session
        if s is None:
            self.d_label.config(text="No drill running")
            self.d_tempo.config(text="")
            self.draw_streak(0)
            return
        self.d_label.config(text=f"{s.label.capitalize()}")
        self.d_tempo.config(text=f"{s.bpm} BPM  →  goal {s.target} BPM" if s.metronome else "your own pace")
        self.draw_streak(s.streak)

    def update_drill_last(self):
        """'Last time on this spot: 55 BPM [Start at 55]' when you've drilled the chosen spot before."""
        full, bpm = self.full_ref, None
        if full is not None and full["has_beats"]:
            lo, hi = get_int(self.d_from, 0), get_int(self.d_to, 0)
            spot = f"{min(lo, hi)}-{max(lo, hi)}"
            hand = None if self.d_hand.get() == "all" else self.d_hand.get()
            try:
                runs = [a for a in pc.load_log().get(full["name"], []) if a.get("mode") == "drill"
                        and a.get("range") == spot and a.get("hand") == hand and a.get("bpm")]
            except SystemExit:
                runs = []
            bpm = round(runs[-1]["bpm"]) if runs else None
        self.d_last_bpm = bpm
        if bpm is None:
            self.d_last_row.pack_forget()
            return
        self.d_last.config(text=f"Last time on this spot: {bpm} BPM")
        self.d_last_btn.config(text=f"Start at {bpm}")
        self.d_last_row.pack(anchor="w", pady=(6, 0), after=self.d_tempo_grid)

    def drill_tempo_changed(self):
        """Start at / Goal edited: remember them for this piece, and use them in a drill that's running."""
        if self.tempo_loading or self.full_ref is None:
            return
        start, goal = tempo_in(self.d_start), tempo_in(self.d_target)
        if start or goal:
            saved = self.settings.setdefault("drill_tempo", {}).setdefault(self.full_ref["name"], {})
            saved.update({k: v for k, v in (("start", start), ("goal", goal)) if v})
            self.save_settings_soon()
        if self.session is not None:  # wait until the typing stops, so "1" of "120" isn't used
            if self.drill_tempo_job:
                self.root.after_cancel(self.drill_tempo_job)
            self.drill_tempo_job = self.root.after(700, self.apply_drill_tempo)

    def apply_drill_tempo(self):
        self.drill_tempo_job = None
        s = self.session
        if s is None or not s.metronome:
            return
        if self.busy:  # a run is being played: change the tempo after it
            self.drill_tempo_job = self.root.after(400, self.apply_drill_tempo)
            return
        start, goal = tempo_in(self.d_start), tempo_in(self.d_target)
        old_start, old_goal = self.d_applied
        self.d_applied = (start or old_start, goal or old_goal)
        if goal and goal != old_goal and goal != s.target:
            s.target = goal
            s.done = s.done and s.bpm >= goal
            self.d_log.add(f"\nGoal changed to {goal} BPM.\n", "muted")
            self.d_log.text.see("end")
            self.update_drill_status()
            self.update_controls()
        if start and start != old_start:
            self.set_drill_bpm(start)

    def nudge_drill(self, delta):
        if self.session is not None and not self.busy:
            self.set_drill_bpm(self.session.bpm + delta)

    def set_drill_bpm(self, bpm):
        """Change the tempo of the running drill. The clean-run count starts again at the new tempo."""
        s = self.session
        bpm = min(TEMPO_MAX, max(TEMPO_MIN, round(bpm)))
        if s is None or not s.metronome or bpm == s.bpm:
            return
        s.bpm, s.streak, s.misses, s.done = bpm, 0, 0, False
        note = ""
        if bpm > s.target:
            s.target = bpm
            self.d_applied = (self.d_applied[0], bpm)  # so setting the box below doesn't count as an edit
            self.d_target.set(bpm)
            note = " That's above the goal, so the goal is now the same."
        self.d_log.add(f"\nTempo changed to {bpm} BPM.{note} The clean-run count starts again.\n", "muted")
        self.d_log.text.see("end")
        self.update_drill_status()
        self.update_controls()
        self.d_beat.reset("Ready", f"{bpm} BPM. Press Play a run (or Space) when you're ready.",
                          beats=s.ref["beats_per_bar"])

    def drill_run(self):
        s = self.session
        if s is None or s.done or self.busy:
            return
        port = self.require_port()
        if not port:
            return
        if s.metronome:
            self.d_beat.reset("Get ready", f"{s.bpm} BPM. Listen to the count-in.", beats=s.ref["beats_per_bar"])
        else:
            self.d_beat.reset("Your turn", "")
        panel = self.d_music
        self.show_page("d", "music")
        panel.start_live(s.ref, s.bpm, s.metronome, s.ref["beats_per_bar"] if s.metronome else 0)

        def work():
            return pc.run_attempt(s.ref, port, s.bpm, s.metronome, 1, self.d_clicker, "drill",
                                  on_beat=self.beat_callback(self.d_beat, panel),
                                  on_status=self.status_callback(self.d_beat), stop=self.stop,
                                  on_note=self.note_callback(panel))

        def done(result):
            res, _ = result
            panel.stop_live()
            if not res:
                self.d_beat.reset("Nothing played", "Press Play a run and play after the count-in.")
                return
            panel.show_results(s.ref["notes"][:res["total"]], res, pc.describe)
            self.update_drill_last()
            self.d_runs += 1
            bpm_used = s.bpm
            if res.get("partial"):
                self.d_log.add(f"\nRun {self.d_runs}: stopped early, so it doesn't count.\n", "muted")
                self.d_log.text.see("end")
                self.d_beat.reset("Stopped", "Press Play a run (or Space) when you're ready.")
                return
            messages = s.after_run(res)
            clean = messages and messages[0] == "Clean!"
            self.d_log.add(f"\nRun {self.d_runs}" + (f" at {bpm_used} BPM" if s.metronome else "") + ":  ", "bold")
            self.d_log.add(f"{res['score']:.0%}  ", "good" if clean else "bad")
            for m in messages:
                tag = "good" if m in ("Clean!",) or m.startswith(("Tempo up", "You've got")) else ""
                self.d_log.add(f"\n•  {m}", "bullet", *([tag] if tag else []))
            self.d_log.add("\n")
            self.d_log.text.see("end")
            self.update_drill_status()
            self.refresh_trouble()
            if s.done:
                self.d_beat.reset("Well done!", f"You've got {s.label}" + (f" at {s.bpm} BPM." if s.metronome else "."))
                self.draw_streak(pc.CLEAN_RUNS)
                nxt = s.next_range()
                if nxt:
                    self.d_log.add("\nNext, connect it to the music around it:  ", "h")
                    self.d_log.add_button(drill_label(s.ref["unit"], *nxt), lambda: self.go_drill(*nxt))
                    self.d_log.add("\n")
                    self.d_log.text.see("end")
            else:
                tempo = [m for m in messages if m.startswith(("Tempo up", "Let's slow"))]
                hint = "" if clean else "The colored notes show what went wrong. "
                self.d_beat.reset("Clean!" if clean else "Again", f"{res['score']:.0%}. " + "".join(t + ". " for t in tempo)
                                  + hint + "Press Play a run (or Space) for the next run.")
            self.update_controls()

        self.run_bg("drill", work, done)

    def end_drill(self):
        self.session = None
        self.update_drill_status()
        self.d_beat.reset("Set up a drill", "Choose a spot on the left and press Start drill.")
        self.update_controls()

    # ------------------------------------------------------------ metronome
    def build_metronome(self, tab):
        box = self.card(tab, "Metronome", "metronome")
        box.pack(fill="x")
        top = ttk.Frame(box)
        top.pack()
        self.m_bpm = tk.IntVar(value=self.settings.get("metronome_bpm", 80))
        self.m_bpm.trace_add("write", lambda *a: self.metro_changed())
        for delta in (-5, -1):
            ttk.Button(top, text=f"{delta:+d}", width=4, command=lambda d=delta: self.nudge(d)).pack(side="left", padx=3)
        self.m_label = ttk.Label(top, text="80", style="Huge.TLabel", width=4, anchor="center")
        self.m_label.pack(side="left", padx=14)
        for delta in (1, 5):
            ttk.Button(top, text=f"{delta:+d}", width=4, command=lambda d=delta: self.nudge(d)).pack(side="left", padx=3)
        self.m_name = ttk.Label(box, text="", style="Muted.TLabel", font=(FONT, 11))
        self.m_name.pack()
        ttk.Scale(box, from_=30, to=240, variable=self.m_bpm,
                  command=lambda v: self.m_bpm.set(round(float(v)))).pack(fill="x", padx=40, pady=(10, 0))
        row = ttk.Frame(box)
        row.pack(pady=(14, 0))
        ttk.Label(row, text="Beats per bar:").pack(side="left", padx=(0, 8))
        self.m_beats = tk.IntVar(value=4)
        for n in (2, 3, 4, 6):
            ttk.Radiobutton(row, text=str(n), value=n, variable=self.m_beats,
                            command=self.metro_changed).pack(side="left", padx=4)
        self.m_sound = tk.BooleanVar(value=True)
        ttk.Checkbutton(row, text="Click sound", variable=self.m_sound).pack(side="left", padx=(20, 0))
        self.m_display = BeatDisplay(box, show_text=False)
        self.m_display.pack(fill="x", pady=(16, 0))
        row = ttk.Frame(box)
        row.pack(pady=(10, 0))
        self.m_toggle = ttk.Button(row, text="Start", style="Accent.TButton", command=self.toggle_metronome, width=10)
        self.m_toggle.pack(side="left", padx=6)
        tap = ttk.Button(row, text="Tap", command=self.tap, width=8)
        tap.pack(side="left", padx=6)
        Tooltip(tap, "Click Tap 4 or more times in the rhythm you want. The tempo follows your taps.")
        self.metro_changed()

    def nudge(self, delta):
        self.m_bpm.set(min(240, max(30, get_int(self.m_bpm, 80) + delta)))

    def metro_changed(self):
        bpm = min(240, max(30, get_int(self.m_bpm, 80)))
        self.metro_bpm, self.metro_beats = bpm, get_int(self.m_beats, 4) if hasattr(self, "m_beats") else 4
        self.m_label.config(text=str(bpm))
        self.m_name.config(text=tempo_name(bpm))
        self.settings["metronome_bpm"] = bpm
        if hasattr(self, "m_display") and self.busy != "metronome":
            self.m_display.reset(beats=self.metro_beats)

    def tap(self):
        now = time.perf_counter()
        self.taps = [t for t in self.taps if now - t < 3] + [now]
        if len(self.taps) >= 3:
            gaps = [b - a for a, b in zip(self.taps, self.taps[1:])]
            self.m_bpm.set(min(240, max(30, round(60 / (sum(gaps) / len(gaps))))))

    def toggle_metronome(self):
        if self.busy == "metronome":
            self.stop.set()
            return
        clicker = pc.Clicker(self.m_sound.get())

        def work():
            k, next_t = 0, time.perf_counter()
            while not self.stop.is_set():
                pc.wait_until(next_t)
                if self.stop.is_set():
                    break
                beats = self.metro_beats
                beat = k % beats
                clicker.click(beat == 0)
                self.ui(self.m_display.show_beat, beat + 1, beats)
                k += 1
                next_t += 60 / self.metro_bpm
            return None

        self.run_bg("metronome", work, lambda _: self.m_display.reset(beats=self.metro_beats))

    # ------------------------------------------------------------ help + tour
    def build_help(self, tab):
        tab.columnconfigure(1, weight=1)
        tab.rowconfigure(0, weight=1)
        left = ttk.Frame(tab)
        left.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        topics = self.card(left, "Help topics", "help")
        topics.pack(fill="both", expand=True)
        self.h_list = tk.Listbox(topics, height=len(HELP_TOPICS), activestyle="none", font=(FONT, 11),
                                 bg=C["panel"], fg=C["ink"], selectbackground=C["accent"], selectforeground="white",
                                 relief="flat", highlightthickness=1, highlightbackground=C["line"], width=24)
        for title, _ in HELP_TOPICS:
            self.h_list.insert("end", f"  {title}")
        self.h_list.pack(fill="both", expand=True)
        self.h_list.bind("<<ListboxSelect>>", lambda e: self.show_help())
        ttk.Button(left, text="Take the tour", style="Accent.TButton", command=self.start_tour).pack(fill="x", pady=(12, 0))
        ttk.Button(left, text="Restore demo pieces", command=self.restore_demos).pack(fill="x", pady=(8, 0))
        self.h_view = ReportView(tab)
        self.h_view.grid(row=0, column=1, sticky="nsew")
        self.h_list.selection_set(0)
        self.show_help()

    def show_help(self):
        sel = self.h_list.curselection()
        if not sel:
            return
        self.h_view.clear()
        self.h_view.markdown(HELP_TOPICS[sel[0]][1])

    def welcome(self):
        self.settings["tour_done"] = True
        self.save_settings()
        if messagebox.askyesno("Welcome to Piano Coach",
                               "Welcome! Would you like a quick tour of the app? It takes about a minute.\n\n"
                               "(You can start it later from the Home or Help tab.)"):
            self.start_tour()

    def start_tour(self):
        if self.tour is None:
            self.tour = Tour(self)
        else:
            self.tour.win.lift()


def make_icon(root):
    """A tiny piano keyboard for the window icon."""
    img = tk.PhotoImage(width=32, height=32)
    img.put(C["accent"], to=(0, 0, 32, 32))
    img.put("#ffffff", to=(3, 8, 29, 27))
    for x in (7, 11, 15, 19, 23):
        img.put(C["accent"], to=(x, 8, x + 1, 27))
    for x in (6, 10, 18, 22):
        img.put("#1d2433", to=(x, 8, x + 3, 19))
    root.iconphoto(True, img)
    return img


def main():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)  # sharp text on high-resolution screens
    except (AttributeError, OSError):
        pass
    root = tk.Tk()
    root._icon = make_icon(root)
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
