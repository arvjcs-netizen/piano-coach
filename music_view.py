"""
Sheet music, an on-screen piano keyboard and in-app playback for Piano Coach.

    SheetView     draws a piece as sheet music (treble and bass staff) on a canvas
    KeyboardView  a piano keyboard that lights up the keys to press
    FallingView   the other way to see the music: notes falling onto the keyboard, each reaching its key
                  when it's time to play it
    MusicPanel    the music (sheet or falling notes) and the keyboard, with Listen and step buttons; it
                  follows along while you play or listen
    play_notes    plays notes, with the pedal: through a SoundFont piano (if installed), the computer's
                  built-in sound, or your keyboard

The music is drawn from the piece's own notes, so it works for every piece. Imported pieces also show
their dynamics, hairpins, pedal marks and slurs. Pieces you recorded yourself have no written note
lengths, so they're drawn as noteheads only.

Better piano sound: pip install pyfluidsynth, unzip FluidSynth for Windows (github.com/FluidSynth/fluidsynth
releases) into sound/fluidsynth, and put a piano SoundFont (.sf2 or .sf3) in the "sound" folder next to
this file. It then shows up as "Piano (built-in)" in the Sound list. (tinysoundfont works too, where it
installs.)
"""

import importlib
import math
import re
import time
import tkinter as tk
from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import lru_cache
from tkinter import ttk

from pathlib import Path

import mido

SOUND_DIR = Path(__file__).parent / "sound"
BUILTIN = "builtin:piano"   # the SoundFont piano, listed with the MIDI outputs
FONT = "Segoe UI"
GLYPH_FONT = "Segoe UI Symbol"  # has the music symbols (clefs, sharps, flats, rests)
BG, PAPER, LINE = "#f7f5f0", "#ffffff", "#ddd8cc"
INK, MUTED, FAINT, STAFF = "#1d2433", "#6b7280", "#c2c6cd", "#8e939c"
GOOD, BAD, TIMING, NEUTRAL = "#2e9a62", "#d1495b", "#e08a1e", "#2f6f5e"
BAND, PLAYHEAD = "#e3edfa", "#2f6f5e"
HAND_COLORS = {"right": ("#2f74c9", "#80a9e0", "#d4e3f7"),   # strong, medium, light
               "left": ("#8a55c4", "#b591dd", "#e8dcf6")}
STATUS_COLORS = {"good": GOOD, "bad": BAD, "timing": TIMING}
CHORD_WINDOW = 0.05

LETTERS = "CDEFGAB"
SHARP_SPELLING = [("C", 0), ("C", 1), ("D", 0), ("D", 1), ("E", 0), ("F", 0),
                  ("F", 1), ("G", 0), ("G", 1), ("A", 0), ("A", 1), ("B", 0)]
FLAT_SPELLING = [("C", 0), ("D", -1), ("D", 0), ("E", -1), ("E", 0), ("F", 0),
                 ("G", -1), ("G", 0), ("A", -1), ("A", 0), ("B", -1), ("B", 0)]
ACC_LABEL = {0: "", 1: "♯", -1: "♭", 2: "\U0001D12A", -2: "\U0001D12B"}
# A glyph's ink sits off-center from its anchor point; these shifts (in font sizes) were measured.
ACC_SHIFT = {1: -0.056, 0: -0.056, -1: -0.19, -2: -0.19, 2: 0.17}
# Written lengths in quarter notes: (length, note type, dots). Type 4 = whole, 2 = half, 1 = quarter...
VALUES = [(4.0, 4.0, 0), (3.0, 2.0, 1), (2.0, 2.0, 0), (1.5, 1.0, 1), (1.0, 1.0, 0), (0.75, 0.5, 1),
          (0.5, 0.5, 0), (0.375, 0.25, 1), (0.25, 0.25, 0), (0.125, 0.125, 0)]
FLAGS = {0.5: 1, 0.25: 2, 0.125: 3}
# Staff positions count diatonic steps: C4 = 28, D4 = 29 ... (octave * 7 + letter).
BOTTOM_LINE = {"treble": 30, "bass": 18}   # E4, G2
MIDDLE_LINE = {"treble": 34, "bass": 22}   # B4, D3
KEY_STEPS = {("treble", 1): [38, 35, 39, 36, 33, 37, 34], ("bass", 1): [24, 21, 25, 22, 19, 23, 20],
             ("treble", -1): [34, 37, 33, 36, 32, 35, 31], ("bass", -1): [20, 23, 19, 22, 18, 21, 17]}
WHITE = {0, 2, 4, 5, 7, 9, 11}
ZOOMS = [0.75, 0.9, 1.0, 1.2, 1.45, 1.75]
# Falling notes: a dark stage so the colored notes stand out. FALL_ZOOMS = seconds of music shown
# above the keys; "+" shows fewer seconds, so the notes are taller and further apart.
FALL_BG, FALL_LANE, FALL_OCTAVE, FALL_BAR = "#232934", "#1b2029", "#363e4c", "#3b4453"
FALL_TEXT, FALL_DIM, FALL_HIT = "#8d96a6", "#3e4553", "#7fd1b9"
FALL_ZOOMS = [6.0, 5.0, 4.0, 3.2, 2.5, 2.0, 1.5]


# ================================================================ notes

def note_key(n):
    """Identifies a note of a piece across copies of it (start time, key, hand)."""
    return round(n["start"], 3), n["pitch"], n.get("hand")


def spell(n, key_sharps=0):
    """(letter, alteration, octave) for a note, e.g. ('B', -1, 4) for B flat 4."""
    m = re.fullmatch(r"([A-G])(#{1,2}|b{1,2})?(-?\d+)", n.get("spelled") or "")
    if m:
        acc = m.group(2) or ""
        return m.group(1), (len(acc) if acc.startswith("#") else -len(acc)), int(m.group(3))
    p = n["pitch"]
    letter, alter = (FLAT_SPELLING if (key_sharps or 0) < 0 else SHARP_SPELLING)[p % 12]
    return letter, alter, p // 12 - 1


def written_value(quarters):
    """Nearest note value we can draw: (note type, dots)."""
    q = min(max(quarters, 0.1), 4.0)
    _, kind, dots = min(VALUES, key=lambda v: abs(math.log(q / v[0])))
    return kind, dots


def hand_of(n):
    return n.get("hand") or ("left" if n["pitch"] < 60 else "right")


def hand_color(hand, level=0):
    return HAND_COLORS.get(hand, HAND_COLORS["left" if hand == "left" else "right"])[level]


def staff_for(hand, steps, pitch):
    if hand == "right":
        return "bass" if steps < 22 else "treble"    # very low right-hand notes go on the bass staff
    if hand == "left":
        return "treble" if steps > 34 else "bass"    # very high left-hand notes go on the treble staff
    return "treble" if pitch >= 60 else "bass"


def key_alterations(key_sharps):
    order = "FCGDAEB" if key_sharps > 0 else "BEADGCF"
    return {letter: (1 if key_sharps > 0 else -1) for letter in order[:abs(key_sharps)]}


def build_music(ref, spots=None, hand=None):
    """Turn a piece (from practice_coach.load_reference) into bars, columns and chords to draw.

    spots = (first, last) measure to show (None = all); notes of the other hand are drawn faint.
    """
    key_sharps = int(ref.get("key_sharps") or 0)
    bpm = ref.get("bpm") or 100
    beats = bool(ref.get("has_beats"))
    notes = []
    for n in ref["notes"]:
        letter, alter, octave = spell(n, key_sharps)
        steps = octave * 7 + LETTERS.index(letter)
        q = n.get("quarters") or max(0.1, n.get("duration", 0.5) * bpm / 60)
        kind, dots = written_value(q)
        notes.append({"key": note_key(n), "src": n, "pitch": n["pitch"], "hand": hand_of(n), "letter": letter,
                      "alter": alter, "octave": octave, "steps": steps, "q": q, "type": kind, "dots": dots,
                      "staff": staff_for(hand_of(n), steps, n["pitch"]), "beat": n.get("beat"),
                      "sec": n["start"], "measure": n.get("measure"), "art": n.get("art") or [],
                      "dim": hand is not None and hand_of(n) != hand})
    staves = [s for s in ("treble", "bass") if any(m["staff"] == s for m in notes)] or ["treble"]
    time_sig, group = None, 1.0
    if beats:
        bars = _beat_bars(ref, notes, staves, spots)
        ts = re.fullmatch(r"(\d+)/(\d+)", ref.get("time_signature") or "4/4")
        if ts:
            time_sig = (int(ts.group(1)), int(ts.group(2)))
            if time_sig[1] == 8 and time_sig[0] % 3 == 0:
                group = 1.5  # 6/8, 9/8, 12/8: beam eighths in threes
    else:
        bars = _loose_bars(notes, spots)
    music = {"bars": bars, "staves": staves, "key_sharps": key_sharps, "time_sig": time_sig, "beats": beats,
             "stemless": not beats, "markings": list(ref.get("markings") or []) if beats else [],
             "dim_hand": None if hand is None else ("left" if hand == "right" else "right")}
    _prepare_bars(music, group)
    return music


def _first_run(items, spots, number):
    """Indices of the first stretch of items whose number is inside spots."""
    if spots is None:
        return list(range(len(items)))
    lo, hi = spots
    run = []
    for i, item in enumerate(items):
        if lo <= number(item) <= hi:
            run.append(i)
        elif run:
            break
    return run


def _beat_bars(ref, notes, staves, spots):
    measures = ref["measures"]
    starts = [b["beat"] for b in measures]
    by_bar = defaultdict(list)
    for m in notes:
        by_bar[max(0, bisect_right(starts, m["beat"] + 1e-6) - 1)].append(m)
    spans = {}
    for st in staves:
        s = sorted((m["beat"], m["beat"] + m["q"]) for m in notes if m["staff"] == st)
        spans[st] = (s, [a for a, _ in s], max((b - a for a, b in s), default=0))
    bars = []
    for i in _first_run(measures, spots, lambda b: b["number"]):
        b = measures[i]
        start, length = b["beat"], b["length"]
        cols = {}

        def col(off):
            off = round(off, 3)
            return cols.setdefault(off, {"off": off, "beat": start + off, "sec": None, "chords": {}, "rests": {}})

        for m in by_bar[i]:
            c = col(m["beat"] - start)
            c["chords"].setdefault(m["staff"], {"notes": []})["notes"].append(m)
            c["sec"] = m["sec"] if c["sec"] is None else min(c["sec"], m["sec"])
        full_rest = []
        for st in staves:
            s, s_starts, longest = spans[st]
            k = bisect_left(s_starts, start - longest - 1e-6)
            gaps, cur, end, sounding = [], start, start + length, False
            while k < len(s) and s[k][0] < end - 1e-6:
                a, z = s[k]
                if z > start + 1e-6:
                    sounding = True
                    if a > cur + 0.12:
                        gaps.append((cur, a))
                    cur = max(cur, z)
                k += 1
            if not sounding:
                full_rest.append(st)
                continue
            if end - cur > 0.12:
                gaps.append((cur, end))
            for a, z in gaps:
                for off, v in _split_rest(a - start, z - start):
                    col(off)["rests"][st] = v
        bars.append({"number": b["number"], "beat": start, "length": length, "full_rest": full_rest,
                     "cols": sorted(cols.values(), key=lambda c: c["off"])})
    return bars


def _split_rest(a, z):
    out = []
    while z - a >= 0.24:
        for v in (2.0, 1.0, 0.5, 0.25):
            if v <= z - a + 0.01 and (v < 1 or abs(a / v - round(a / v)) < 0.01):
                out.append((a, v))
                a += v
                break
        else:
            break
    return out


def _loose_bars(notes, spots):
    """Recorded pieces: no written rhythm, so each section of chords is one 'bar' of evenly spaced notes."""
    bars = []
    for m in notes:
        if not bars or bars[-1]["number"] != m["measure"]:
            bars.append({"number": m["measure"], "beat": None, "length": None, "full_rest": [], "cols": []})
        cols = bars[-1]["cols"]
        if cols and m["sec"] - cols[-1]["sec"] <= CHORD_WINDOW:
            c = cols[-1]
        else:
            c = {"off": len(cols), "beat": None, "sec": m["sec"], "chords": {}, "rests": {}}
            cols.append(c)
        c["chords"].setdefault(m["staff"], {"notes": []})["notes"].append(m)
    return [bars[i] for i in _first_run(bars, spots, lambda b: b["number"])]


def _prepare_bars(music, group):
    """Work out accidentals, chord note values and beamed groups."""
    key_alter = key_alterations(music["key_sharps"])
    next_beam = 0
    for bar in music["bars"]:
        state = {}
        for col in bar["cols"]:
            for st, ch in col["chords"].items():
                for n in ch["notes"]:
                    shown = state.get((st, n["letter"], n["octave"]), key_alter.get(n["letter"], 0))
                    n["acc"] = n["alter"] if n["alter"] != shown else None
                for n in ch["notes"]:
                    state[(st, n["letter"], n["octave"])] = n["alter"]
                shortest = min(ch["notes"], key=lambda n: n["q"])
                ch["type"], ch["dots"] = (1.0, 0) if music["stemless"] else (shortest["type"], shortest["dots"])
                ch["beam"] = None
        if music["stemless"]:
            continue
        for st in music["staves"]:
            run, last = [], None
            for col in bar["cols"]:
                ch, rest = col["chords"].get(st), col["rests"].get(st)
                if ch is None and rest is None:
                    continue
                g = math.floor((col["off"] + 1e-6) / group)
                beamable = ch is not None and ch["type"] <= 0.5
                if beamable and run and g == last:
                    run.append(ch)
                else:
                    if len(run) > 1:
                        next_beam += 1
                        for c in run:
                            c["beam"] = next_beam
                    run = [ch] if beamable else []
                last = g
            if len(run) > 1:
                next_beam += 1
                for c in run:
                    c["beam"] = next_beam


def make_chords(notes, key_sharps=0):
    """Group notes that start together. Each chord knows its keys, hands and note names."""
    chords = []
    for n in sorted(notes, key=lambda n: (n["start"], n["pitch"])):
        if chords and n["start"] - chords[-1]["start"] <= CHORD_WINDOW:
            chords[-1]["notes"].append(n)
        else:
            chords.append({"start": n["start"], "pos": n.get("_pos", ""), "notes": [n]})
    for c in chords:
        c["keys"] = [note_key(n) for n in c["notes"]]
        c["pitches"] = {}
        for n in c["notes"]:
            letter, alter, octave = spell(n, key_sharps)
            c["pitches"][n["pitch"]] = (hand_of(n), letter + ACC_LABEL[alter], f"{letter}{ACC_LABEL[alter]}{octave}")
        found = [n["beat"] for n in c["notes"] if n.get("beat") is not None]
        c["beat"] = min(found) if found else None
    return chords


def chord_text(c):
    by_hand = defaultdict(list)
    for p in sorted(c["pitches"], reverse=True):
        hand, _, name = c["pitches"][p]
        by_hand[hand].append(name)
    parts = [f"{h} hand {' '.join(v)}" if h in ("right", "left") else f"{h} {' '.join(v)}"
             for h, v in sorted(by_hand.items(), key=lambda kv: kv[0] != "right")]
    return "  ·  ".join(p[:1].upper() + p[1:] for p in parts)


# ================================================================ sheet music

class SheetView(ttk.Frame):
    """Sheet music on a scrollable canvas. Notes can be highlighted and colored by result."""
    MARGIN = 10

    def __init__(self, parent, scale=1.0, on_pick=None, on_hover=None):
        super().__init__(parent)
        self.canvas = c = tk.Canvas(self, bg=PAPER, highlightthickness=1, highlightbackground=LINE,
                                    yscrollincrement=12, takefocus=1, height=120, width=300)
        bar = ttk.Scrollbar(self, orient="vertical", command=c.yview)
        c.configure(yscrollcommand=bar.set)
        bar.pack(side="right", fill="y")
        c.pack(side="left", fill="both", expand=True)
        self.scale, self.zoom = scale, 1.0
        self.on_pick, self.on_hover = on_pick, on_hover
        self.music, self.message = None, "Choose a piece to see its music."
        self.status, self.marks = {}, {}
        self.lit, self.band_key = {}, None
        self.heads, self.item_key, self.note_by_key, self.col_of = {}, {}, {}, {}
        self.systems, self.cols, self.beat_marks, self.sec_marks = [], [], [], []
        self.height = 0
        self._width, self._job, self._last_sys = 0, None, None
        c.bind("<Configure>", self._resized)
        c.bind("<Button-1>", self._click)
        c.bind("<MouseWheel>", lambda e: c.yview_scroll(-3 if e.delta > 0 else 3, "units"))
        c.tag_bind("head", "<Enter>", self._enter)
        c.tag_bind("head", "<Leave>", lambda e: self.on_hover and self.on_hover(None))

    @property
    def s(self):
        """Distance between two staff lines, in pixels."""
        return max(5.0, round(8 * self.scale * self.zoom, 1))

    # ------------------------------------------------------------ public
    def set_music(self, music, message=None):
        self.music = music
        if message:
            self.message = message
        self.status, self.marks, self.lit, self.band_key = {}, {}, {}, None
        self.redraw()
        self.canvas.yview_moveto(0)

    def set_results(self, status, marks):
        self.status, self.marks = status, marks
        self.redraw()

    def clear_results(self):
        if self.status or self.marks:
            self.status, self.marks = {}, {}
            self.redraw()

    def highlight(self, colors):
        """colors = {note key: (strong color, light color)}. Replaces the previous highlight."""
        for key in [k for k in self.lit if k not in colors]:
            self._paint(key, None)
        for key, pair in colors.items():
            self._paint(key, pair)
        self.lit = dict(colors)

    def show_band(self, key, scroll=True):
        """A soft band behind the column of this note (the chord you're on)."""
        self.band_key = key
        c, s = self.canvas, self.s
        c.delete("band")
        rec = self.col_of.get(key)
        if rec is None:
            return
        sy = self.systems[rec["sys"]]
        c.create_rectangle(rec["x"] - 1.3 * s, sy["staff_top"] - 1.6 * s, rec["x"] + 1.3 * s,
                           sy["staff_bottom"] + 1.6 * s, fill=BAND, outline="", tags="band")
        c.tag_lower("band")
        if scroll:
            self.see(rec["sys"])

    def set_playhead(self, value, kind="beat"):
        """Move the playhead to a beat (quarters from the start) or a time in seconds."""
        found = self._locate(value, self.beat_marks if kind == "beat" else self.sec_marks)
        c, s = self.canvas, self.s
        c.delete("playhead")
        if found is None:
            return
        si, x = found
        sy = self.systems[si]
        c.create_line(x, sy["staff_top"] - 1.4 * s, x, sy["staff_bottom"] + 1.4 * s, fill=PLAYHEAD,
                      width=max(2, round(s / 4)), tags="playhead")
        if si != self._last_sys:
            self._last_sys = si
            self.see(si)

    def hide_playhead(self):
        self.canvas.delete("playhead")
        self._last_sys = None

    def see(self, si):
        """Scroll so that system si is in view."""
        if not (0 <= si < len(self.systems)) or not self.height:
            return
        c, sy = self.canvas, self.systems[si]
        top, view = c.canvasy(0), c.winfo_height()
        if sy["top"] < top or sy["bottom"] > top + view:
            c.yview_moveto(max(0.0, sy["top"] - self.s) / self.height)

    # ------------------------------------------------------------ events
    def _resized(self, event):
        if abs(event.width - self._width) > 4:
            self._width = event.width
            if self._job:
                self.after_cancel(self._job)
            self._job = self.after(80, self.redraw)

    def _click(self, event):
        c = self.canvas
        c.focus_set()
        x, y = c.canvasx(event.x), c.canvasy(event.y)
        si = next((i for i, sy in enumerate(self.systems) if sy["top"] - 6 <= y <= sy["bottom"] + 6), None)
        if si is None or not self.on_pick:
            return
        cands = [r for r in self.cols if r["sys"] == si and r["live"]]
        best = min(cands, key=lambda r: abs(r["x"] - x), default=None)
        if best and abs(best["x"] - x) < 5 * self.s:
            self.on_pick(best["live"][0])

    def _enter(self, event):
        items = self.canvas.find_withtag("current")
        if items and self.on_hover:
            self.on_hover(self.item_key.get(items[0]))

    # ------------------------------------------------------------ drawing
    def redraw(self):
        self._job = None
        c, s, m = self.canvas, self.s, self.music
        c.delete("all")
        self.heads, self.item_key, self.note_by_key, self.col_of = {}, {}, {}, {}
        self.systems, self.cols, self.beat_marks, self.sec_marks = [], [], [], []
        self._last_sys = None
        width = max(c.winfo_width(), 240)
        if not m or not m["bars"]:
            c.create_text(width / 2, 40, text=self.message, fill=MUTED, font=(FONT, 11))
            self.height = 80
            c.configure(scrollregion=(0, 0, width, self.height))
            return
        left = self.MARGIN + 0.8 * s
        usable = width - left - self.MARGIN
        nk = abs(m["key_sharps"])
        head_other = 3.9 * s + nk * s + 0.9 * s
        head_first = head_other + (2.6 * s if m["time_sig"] else 0)
        widths = [self.bar_width(b) for b in m["bars"]]
        systems, cur, used = [], [], head_first
        for bar, w in zip(m["bars"], widths):
            if cur and used + w[0] > usable:
                systems.append(cur)
                cur, used = [], head_other
            cur.append((bar, w))
            used += w[0]
        systems.append(cur)

        y = self.MARGIN + 0.6 * s
        for i, bars in enumerate(systems):
            header = head_first if i == 0 else head_other
            natural = sum(w[0] for _, w in bars)
            stretch = (usable - header) / natural if natural else 1.0
            if i == len(systems) - 1 and len(systems) > 1 and natural < 0.7 * (usable - header):
                stretch = 1.0  # a short last line isn't stretched across the page
            elif len(systems) == 1 and stretch > 1.6:
                stretch = 1.6
            self.draw_system(i, bars, left, header, head_other, stretch, i == len(systems) - 1)
            x0, y0, x1, y1 = c.bbox(f"sys{i}")
            dy = y - y0
            c.move(f"sys{i}", 0, dy)
            sy = self.systems[i]
            for k in ("staff_top", "staff_bottom"):
                sy[k] += dy
            sy["top"], sy["bottom"] = y, y1 + dy
            y = y1 + dy + 1.4 * s
        self.beat_marks.sort()
        self.sec_marks.sort()
        self.height = y + s
        c.configure(scrollregion=(0, 0, width, self.height))
        if self.lit:
            self.highlight(self.lit)
        if self.band_key is not None:
            self.show_band(self.band_key, scroll=False)

    def bar_width(self, bar):
        s, m = self.s, self.music
        widths, rooms, cols = [], [], bar["cols"]
        for k, col in enumerate(cols):
            room = self.col_room(col)
            if m["beats"]:
                nxt = cols[k + 1]["off"] if k + 1 < len(cols) else bar["length"]
                body = s * (1.6 + 2.5 * max(0.125, nxt - col["off"]) ** 0.6)
            else:
                body = 3.2 * s
            widths.append(room + body)
            rooms.append(room)
        total = 1.2 * s + sum(widths) + 0.4 * s if cols else 9 * s
        return total, widths, rooms

    def col_room(self, col):
        """Extra room to the left of a column for accidentals and side-by-side noteheads."""
        s, room = self.s, 0.0
        for ch in col["chords"].values():
            n_acc = sum(1 for n in ch["notes"] if n.get("acc") is not None)
            r = (0.4 + 1.1 * min(n_acc, 3)) * s if n_acc else 0.0
            steps = sorted(n["steps"] for n in ch["notes"])
            if any(b - a == 1 for a, b in zip(steps, steps[1:])):
                r += 1.2 * s
            room = max(room, r)
        return room

    def y_of(self, staff, tops, steps):
        return tops[staff] + 4 * self.s - (steps - BOTTOM_LINE[staff]) * self.s / 2

    def glyph(self, tag, x, y, text, size, color=INK):
        return self.canvas.create_text(x, y, text=text, font=(GLYPH_FONT, -max(6, round(size))), fill=color,
                                       anchor="center", tags=tag)

    def accidental(self, tag, x, y, alter, color):
        size = 3.9 * self.s
        self.glyph(tag, x, y + ACC_SHIFT.get(alter, 0) * size, ACC_LABEL.get(alter, "") or "♮", size, color)

    def draw_system(self, si, bars, left, header, head_other, stretch, last):
        c, s, m = self.canvas, self.s, self.music
        tag = f"sys{si}"
        staves = m["staves"]
        gap = 11.0 if m["markings"] else 9.5  # a little more room between the staves for dynamics
        tops = {st: k * gap * s for k, st in enumerate(staves)}
        self._heads_here = {}
        staff_bottom = tops[staves[-1]] + 4 * s
        x_end = left + header + sum(w[0] for _, w in bars) * stretch
        for st in staves:
            for j in range(5):
                c.create_line(left, tops[st] + j * s, x_end, tops[st] + j * s, fill=STAFF, tags=tag)
        c.create_line(left, 0, left, staff_bottom, fill=INK, tags=tag)
        if len(staves) == 2:
            c.create_line(left - 0.55 * s, 0, left - 0.55 * s, staff_bottom, fill=INK, width=max(2, round(s / 3)),
                          tags=tag)
        for st in staves:
            if st == "treble":
                self.glyph(tag, left + 1.8 * s, tops[st] + 1.03 * s, "\U0001D11E", 7.3 * s)
            else:
                self.glyph(tag, left + 1.8 * s, tops[st] + 1.55 * s, "\U0001D122", 5.3 * s)
        ks = m["key_sharps"]
        if ks:
            sign = 1 if ks > 0 else -1
            for st in staves:
                for j in range(abs(ks)):
                    self.accidental(tag, left + 3.9 * s + j * s, self.y_of(st, tops, KEY_STEPS[(st, sign)][j]), sign, INK)
        if si == 0 and m["time_sig"]:
            num, den = m["time_sig"]
            x = left + head_other + 1.0 * s
            for st in staves:
                for text, dy in ((num, 1), (den, 3)):
                    c.create_text(x, tops[st] + dy * s, text=str(text), fill=INK, tags=tag,
                                  font=("Times New Roman", -round(2.6 * s), "bold"))
        self.systems.append({"staff_top": 0.0, "staff_bottom": staff_bottom, "x_end": x_end, "top": 0, "bottom": 0})
        x = left + header
        for k, (bar, w) in enumerate(bars):
            bw = w[0] * stretch
            self.draw_bar(tag, si, bar, w, x, stretch, tops)
            xb = x + bw
            if last and k == len(bars) - 1:
                c.create_line(xb - 0.55 * s, 0, xb - 0.55 * s, staff_bottom, fill=INK, tags=tag)
                c.create_line(xb - 0.15 * s, 0, xb - 0.15 * s, staff_bottom, fill=INK, width=max(3, round(s / 2.2)),
                              tags=tag)
            else:
                c.create_line(xb, 0, xb, staff_bottom, fill=INK, tags=tag)
            x = xb
        if m["markings"]:
            self.draw_markings(tag, si, bars, tops, left + header, x_end)

    def draw_bar(self, tag, si, bar, w, x, stretch, tops):
        c, s, m = self.canvas, self.s, self.music
        total, widths, rooms = w
        c.create_text(x + 0.3 * s, -0.9 * s, text=str(bar["number"]), anchor="sw", fill=MUTED, tags=tag,
                      font=(FONT, -max(9, round(1.25 * s))))
        pad = 1.2 * s * stretch
        positions, cx = [], x + pad
        for cw, room in zip(widths, rooms):
            positions.append(cx + room)
            cx += cw * stretch
        bar_end = x + total * stretch
        if bar["beat"] is not None:
            self.beat_marks.append((bar["beat"], si, x + 0.5 * pad))
            self.beat_marks.append((bar["beat"] + bar["length"] - 1e-3, si, bar_end - 0.3 * s))
        for col, px in zip(bar["cols"], positions):
            live = [n["key"] for ch in col["chords"].values() for n in ch["notes"] if not n["dim"]]
            rec = {"sys": si, "x": px, "live": live}
            self.cols.append(rec)
            for ch in col["chords"].values():
                for n in ch["notes"]:
                    self.col_of[n["key"]] = rec
            if col["beat"] is not None:
                self.beat_marks.append((col["beat"], si, px))
            if col["sec"] is not None and col["chords"]:
                self.sec_marks.append((col["sec"], si, px))
        for st in bar["full_rest"]:
            self.rest(tag, (x + bar_end) / 2, tops[st], 4.0)
        for col, px in zip(bar["cols"], positions):
            for st, v in col["rests"].items():
                self.rest(tag, px, tops[st], v)
        for st in m["staves"]:
            items = [(px, col["chords"][st]) for col, px in zip(bar["cols"], positions) if st in col["chords"]]
            self.draw_staff(tag, st, tops, items)

    def rest(self, tag, x, top, v):
        c, s = self.canvas, self.s
        if v >= 4:
            c.create_rectangle(x - 0.65 * s, top + s, x + 0.65 * s, top + 1.5 * s, fill=INK, outline=INK, tags=tag)
        elif v >= 2:
            c.create_rectangle(x - 0.65 * s, top + 1.5 * s, x + 0.65 * s, top + 2 * s, fill=INK, outline=INK, tags=tag)
        else:
            size = 4.2 * s
            glyph, shift = {1.0: ("\U0001D13D", -0.056), 0.5: ("\U0001D13E", 0.11)}.get(v, ("\U0001D13F", 0.02))
            self.glyph(tag, x, top + 2 * s + shift * size, glyph, size)

    def draw_staff(self, tag, staff, tops, items):
        i = 0
        while i < len(items):
            gid = items[i][1].get("beam")
            j = i + 1
            if gid is not None:
                while j < len(items) and items[j][1].get("beam") == gid:
                    j += 1
            group = items[i:j]
            if len(group) > 1:
                self.draw_beamed(tag, staff, tops, group)
            else:
                x, ch = group[0]
                self.draw_chord(tag, staff, tops, self.chord_geom(staff, tops, x, ch), beamed=False)
            i = j

    def chord_geom(self, staff, tops, x, ch, direction=None):
        s = self.s
        notes = sorted(ch["notes"], key=lambda n: n["steps"])
        mid = MIDDLE_LINE[staff]
        if direction is None:
            direction = "down" if notes[-1]["steps"] - mid > mid - notes[0]["steps"] else "up"
        heads, prev, prev_shift = [], None, False
        for n in (notes if direction == "up" else notes[::-1]):
            shift = prev is not None and abs(n["steps"] - prev) == 1 and not prev_shift
            hx = x + ((1.3 * s - 1) if direction == "up" else -(1.3 * s - 1)) if shift else x
            heads.append((n, hx, self.y_of(staff, tops, n["steps"])))
            prev, prev_shift = n["steps"], shift
        ys = [y for _, _, y in heads]
        mid_y = tops[staff] + 2 * s
        if direction == "up":
            sx, start, end = x + 0.65 * s - 0.6, max(ys), min(min(ys) - 3.4 * s, mid_y)
        else:
            sx, start, end = x - 0.65 * s + 0.6, min(ys), max(max(ys) + 3.4 * s, mid_y)
        return {"x": x, "heads": heads, "dir": direction, "sx": sx, "start": start, "end": end, "ch": ch}

    def color_of(self, n):
        status = self.status.get(n["key"])
        if status:
            return STATUS_COLORS[status]
        return FAINT if n["dim"] else INK

    def draw_chord(self, tag, staff, tops, g, beamed):
        c, s = self.canvas, self.s
        ch = g["ch"]
        ink = FAINT if all(n["dim"] for n in ch["notes"]) else INK
        bottom, top_line = BOTTOM_LINE[staff], BOTTOM_LINE[staff] + 8
        for n, hx, y in g["heads"]:
            st = n["steps"]
            ledgers = range(bottom - 2, st - 1, -2) if st <= bottom - 2 else range(top_line + 2, st + 1, 2) \
                if st >= top_line + 2 else ()
            for ls in ledgers:
                ly = self.y_of(staff, tops, ls)
                c.create_line(hx - 1.05 * s, ly, hx + 1.05 * s, ly, fill=ink, tags=tag)
        right_edge = max(hx for _, hx, _ in g["heads"]) + 0.8 * s
        for n, hx, y in g["heads"]:
            color = self.color_of(n)
            hollow = n["type"] >= 2
            half_w = 0.8 * s if n["type"] >= 4 else 0.65 * s
            item = c.create_oval(hx - half_w, y - 0.5 * s, hx + half_w, y + 0.5 * s, outline=color,
                                 fill=PAPER if hollow else color, width=max(1.5, s / 5) if hollow else 1,
                                 tags=(tag, "head"))
            self.heads.setdefault(n["key"], []).append((item, hollow))
            self.item_key[item] = n["key"]
            self.note_by_key[n["key"]] = n
            if n["dots"]:
                dy = -0.5 * s if n["steps"] % 2 == 0 else 0  # a note on a line gets its dot in the space above
                c.create_oval(right_edge + 0.25 * s, y + dy - 0.17 * s, right_edge + 0.6 * s, y + dy + 0.17 * s,
                              fill=color, outline=color, tags=tag)
            self.draw_marks(tag, n, hx, y, tops)
        self.draw_articulations(tag, g, ink)
        accs = sorted(((n, y) for n, _, y in g["heads"] if n.get("acc") is not None), key=lambda a: -a[0]["steps"])
        if accs:
            columns = []
            leftmost = min(hx for _, hx, _ in g["heads"]) - 0.65 * s
            for n, y in accs:
                k = next((k for k, col in enumerate(columns) if all(abs(n["steps"] - o) >= 6 for o in col)),
                         len(columns))
                if k == len(columns):
                    columns.append([])
                columns[k].append(n["steps"])
                self.accidental(tag, leftmost - 0.8 * s - k * 1.1 * s, y, n["acc"], self.color_of(n))
        if self.music["stemless"] or ch["type"] >= 4:
            return
        c.create_line(g["sx"], g["start"], g["sx"], g["end"], fill=ink, width=max(1, round(s / 8)), tags=tag)
        if not beamed:
            for f in range(FLAGS.get(ch["type"], 0)):
                sign = 1 if g["dir"] == "up" else -1
                y0 = g["end"] + sign * f * 0.9 * s
                c.create_line(g["sx"], y0, g["sx"] + 0.15 * s, y0 + sign * 0.9 * s, g["sx"] + 1.1 * s,
                              y0 + sign * 1.6 * s, g["sx"] + 0.85 * s, y0 + sign * 2.8 * s, smooth=True,
                              fill=ink, width=max(1.5, s / 4.5), tags=tag)

    def draw_beamed(self, tag, staff, tops, group):
        s, c = self.s, self.canvas
        mid = MIDDLE_LINE[staff]
        everything = [n for _, ch in group for n in ch["notes"]]
        direction = "down" if sum(n["steps"] - mid for n in everything) > 0 else "up"
        geoms = [self.chord_geom(staff, tops, x, ch, direction) for x, ch in group]
        x0, x1 = geoms[0]["sx"], geoms[-1]["sx"]
        rise = max(-s, min(s, geoms[-1]["end"] - geoms[0]["end"]))
        slope = rise / (x1 - x0) if x1 > x0 else 0.0
        offsets = [g["end"] - slope * g["sx"] for g in geoms]
        b = min(offsets) if direction == "up" else max(offsets)
        sign = 1 if direction == "up" else -1  # beams stack toward the noteheads
        ink = FAINT if all(n["dim"] for n in everything) else INK
        for g in geoms:
            g["end"] = slope * g["sx"] + b
            self.draw_chord(tag, staff, tops, g, beamed=True)
        thick = 0.48 * s

        def beam(xa, xb, level):
            ya, yb = slope * xa + b + sign * level * 0.8 * s, slope * xb + b + sign * level * 0.8 * s
            c.create_polygon(xa, ya, xb, yb, xb, yb + sign * thick, xa, ya + sign * thick, fill=ink, outline=ink,
                             tags=tag)

        beam(x0, x1, 0)
        levels = [FLAGS.get(g["ch"]["type"], 1) for g in geoms]
        for level in (2, 3):
            for k, g in enumerate(geoms):
                if levels[k] < level:
                    continue
                if k + 1 < len(geoms) and levels[k + 1] >= level:
                    beam(g["sx"], geoms[k + 1]["sx"], level - 1)
                elif not (k > 0 and levels[k - 1] >= level):
                    toward = 1 if k + 1 < len(geoms) else -1
                    beam(g["sx"], g["sx"] + toward * 1.1 * s, level - 1)

    def draw_articulations(self, tag, g, ink):
        """Staccato dots, accents, fermatas... and remember where the chord is, for slurs."""
        c, s = self.canvas, self.s
        notes = g["ch"]["notes"]
        ys = [y for _, _, y in g["heads"]]
        xs = [hx for _, hx, _ in g["heads"]]
        x = sum(xs) / len(xs)
        stemmed = not self.music["stemless"] and g["ch"]["type"] < 4
        top = min(ys + ([g["end"]] if stemmed and g["dir"] == "up" else []))
        bottom = max(ys + ([g["end"]] if stemmed and g["dir"] == "down" else []))
        for n in notes:
            if n.get("beat") is not None:
                self._heads_here[(round(n["beat"], 3), n["hand"])] = (x, top, bottom, ink)
        art = {a for n in notes for a in n.get("art", [])}
        if not art:
            return
        # Marks go on the notehead side (opposite the stem); fermatas and trills always go above.
        below = stemmed and g["dir"] == "up"
        edge = max(ys) + 1.25 * s if below else min(ys) - 1.25 * s
        sign = 1 if below else -1
        w = max(1.2, s / 6)
        for a in ("staccato", "tenuto", "accent", "marcato"):
            if a not in art:
                continue
            if a == "staccato":
                c.create_oval(x - 0.2 * s, edge - 0.2 * s, x + 0.2 * s, edge + 0.2 * s, fill=ink, outline=ink, tags=tag)
            elif a == "tenuto":
                c.create_line(x - 0.6 * s, edge, x + 0.6 * s, edge, fill=ink, width=w, tags=tag)
            elif a == "accent":
                c.create_line(x - 0.6 * s, edge - 0.35 * s, x + 0.6 * s, edge, x - 0.6 * s, edge + 0.35 * s,
                              fill=ink, width=w, tags=tag)
            else:
                tip = edge + sign * 0.5 * s
                c.create_line(x - 0.45 * s, edge - sign * 0.4 * s, x, tip - sign * 0.9 * s, x + 0.45 * s,
                              edge - sign * 0.4 * s, fill=ink, width=w, tags=tag)
            edge += sign * 0.9 * s
        above = min(ys + [top]) - 1.5 * s
        if "fermata" in art:
            if any(n["hand"] == "left" for n in notes):  # under the bass staff, upside down
                self.glyph(tag, x, max(ys + [bottom]) + 1.5 * s, "\U0001D111", 3.6 * s, ink)
            else:
                self.glyph(tag, x, above, "\U0001D110", 3.6 * s, ink)
                above -= 2.0 * s
        if "trill" in art:
            c.create_text(x, above + 0.6 * s, text="tr", anchor="s", fill=ink, tags=tag,
                          font=("Times New Roman", -round(1.6 * s), "bold italic"))
        if "arpeggio" in art:
            ax, y0, y1 = min(xs) - 1.5 * s - (1.2 * s if any(n.get("acc") is not None for n in notes) else 0), \
                max(ys) + 0.6 * s, min(ys) - 0.6 * s
            pts, y, k = [], y0, 0
            while y > y1:
                pts += [ax + (0.3 * s if k % 2 else -0.3 * s), y]
                y -= 0.5 * s
                k += 1
            if len(pts) >= 4:
                c.create_line(*pts, fill=ink, width=max(1, s / 7), smooth=True, tags=tag)

    def draw_markings(self, tag, si, bars, tops, x_start, x_end):
        """Dynamics, hairpins, words, pedal marks and slurs for one line of music."""
        c, s, m = self.canvas, self.s, self.music
        lo, hi = bars[0][0]["beat"], bars[-1][0]["beat"] + bars[-1][0]["length"]
        marks = sorted((b, x) for b, i, x in self.beat_marks if i == si)
        beats = [b for b, _ in marks]

        def x_at(beat):
            if beat >= hi - 1e-6:
                return x_end - 0.4 * s
            i = bisect_right(beats, beat + 1e-6) - 1
            if i < 0:
                return marks[0][1]
            if i >= len(marks) - 1:
                return marks[-1][1]
            (a, xa), (b, xb) = marks[i], marks[i + 1]
            return xa + (beat - a) / (b - a) * (xb - xa) if b > a else xa

        staves = m["staves"]
        _, top0, _, bot0 = c.bbox(tag)
        staff_bottom = tops[staves[-1]] + 4 * s
        top_y = min(top0, -2.0 * s) - 0.5 * s
        if len(staves) == 2:
            mid_y = (tops[staves[0]] + 4 * s + tops[staves[1]]) / 2
        else:
            mid_y = max(bot0, staff_bottom + 1.2 * s) + 1.1 * s
        bottom_y = max(bot0, staff_bottom + 1.4 * s, mid_y + 1.8 * s) + 1.1 * s
        two = len(staves) == 2

        gap_top = tops[staves[0]] + 4 * s
        gap_bottom = tops[staves[1]] if two else gap_top + 4 * s
        tall = 6 * s
        crowd = []  # (x0, x1, y0, y1) of notes, stems and ledger lines poking into the gap
        if two:
            for item in c.find_overlapping(x_start, gap_top + 1, x_end, gap_bottom - 1):
                if tag not in c.gettags(item):
                    continue
                bx0, by0, bx1, by1 = c.bbox(item)
                if by1 - by0 < tall:
                    crowd.append((bx0, bx1, by0, by1))

        def free_y(xa, xb, need=1.8):
            """The middle of the free space between the staves from xa to xb (None if it's full)."""
            if not two:
                return mid_y
            hi_edge, lo_edge = gap_top, gap_bottom
            for bx0, bx1, by0, by1 in crowd:
                if bx1 < xa or bx0 > xb:
                    continue
                if (by0 + by1) / 2 < mid_y:
                    hi_edge = max(hi_edge, by1)
                else:
                    lo_edge = min(lo_edge, by0)
            return (hi_edge + lo_edge) / 2 if lo_edge - hi_edge > need * s else None

        wedge_spans = []

        def zone(mk):
            if mk["type"] == "pedal":
                return "bottom"
            place = mk.get("place") or ("above" if mk["type"] == "text" else "below")
            if mk["hand"] == "left":
                return "mid" if place == "above" and two else "bottom"
            return "top" if place == "above" else "mid"

        rows = defaultdict(list)  # zone -> [right edge of the last text in each row]
        expr_font = ("Times New Roman", -round(1.5 * s), "italic")
        tempo_font = ("Times New Roman", -round(1.6 * s), "bold")
        dyn_font = ("Times New Roman", -round(2.1 * s), "bold italic")
        small = ("Times New Roman", -round(1.3 * s), "italic")

        def put_text(z, x, text, font):
            """Place text without overlapping earlier text: in between the staves it moves right,
            above or below the music it goes on a new row."""
            width = c.tk.call("font", "measure", font, text)
            y = free_y(x, x + width, 2.5 if font is dyn_font else 2.0) if z == "mid" else None
            if z == "mid" and y is None:
                z = "bottom"  # no room between the staves here: put it under the music
            edges = rows[z]
            if z == "mid":
                x = max(x, edges[0] + 0.6 * s) if edges else x
                edges[:] = [x + width]
                row = 0
            else:
                row = next((r for r, e in enumerate(edges) if x >= e + 0.6 * s), len(edges))
                if row == len(edges):
                    edges.append(0)
                edges[row] = x + width
            if z == "mid":
                for a, b, wy in wedge_spans:
                    if wy is not None and a < x + width and x < b and abs(y - wy) < 1.3 * s:
                        y = wy - 1.4 * s  # words above a hairpin, not on it
            else:
                y = {"top": top_y - row * 1.9 * s, "bottom": bottom_y + row * 1.9 * s}[z]
            c.create_text(x, y, text=text, anchor="w" if z == "mid" else ("sw" if z == "top" else "nw"),
                          font=font, fill=INK, tags=tag)

        spans = [mk for mk in m["markings"] if "end" in mk and mk["beat"] < hi and mk["end"] > lo - 1e-6]
        points = [mk for mk in m["markings"] if "end" not in mk and lo - 1e-6 <= mk["beat"] < hi]
        for mk in spans:
            if mk["type"] == "wedge":
                a = x_at(mk["beat"]) if mk["beat"] >= lo - 1e-6 else x_start
                b = x_at(mk["end"]) if mk["end"] <= hi + 1e-6 else x_end
                wedge_spans.append((a, b, free_y(a, b - s)))  # its end stops short of the next note
        for mk in points:
            z = zone(mk)
            x = x_at(mk["beat"])
            if mk["type"] == "dynamic":
                put_text(z, x - 0.6 * s, mk["text"], dyn_font)
            else:
                put_text(z, x - 0.6 * s, mk["text"], tempo_font if mk.get("style") == "tempo" else expr_font)
        w = max(1, round(s / 8))
        low = bottom_y + len(rows["bottom"]) * 1.9 * s  # under the music, below any words there
        low_wedges = any(wy is None for _, _, wy in wedge_spans)
        pedal_y = low + 0.7 * s + (2.0 * s if low_wedges else 0)
        for mk in spans:
            starts_here, ends_here = mk["beat"] >= lo - 1e-6, mk["end"] <= hi + 1e-6
            x0 = x_at(mk["beat"]) if starts_here else x_start - 0.5 * s
            x1 = x_at(mk["end"]) if ends_here else x_end
            if mk["type"] == "wedge":
                y, h = free_y(x0, x1 - s), 0.8 * s
                if y is None:
                    y = low + 0.9 * s
                if starts_here and rows["mid"]:
                    x0 = max(x0, rows["mid"][0] + 0.4 * s) if rows["mid"][0] < x0 + 2 * s else x0
                x1 = max(x0 + 1.5 * s, x1 - 0.5 * s)
                # A hairpin cut by the end of the line is drawn part-way open.
                full = (mk["end"] - mk["beat"]) or 1
                f0 = max(0.0, (lo - mk["beat"]) / full)
                f1 = min(1.0, (hi - mk["beat"]) / full)
                if mk["wedge"] == "cresc":
                    a, b = h * f0, h * f1
                else:
                    a, b = h * (1 - f0), h * (1 - f1)
                c.create_line(x0, y - a, x1, y - b, fill=INK, width=w, tags=tag)
                c.create_line(x0, y + a, x1, y + b, fill=INK, width=w, tags=tag)
            elif mk["type"] == "pedal":
                y = pedal_y
                xs = x0
                if starts_here:
                    c.create_text(x0 - 0.3 * s, y, text="Ped.", anchor="w", font=small, fill=INK, tags=tag)
                    xs = x0 - 0.3 * s + c.tk.call("font", "measure", small, "Ped.") + 0.3 * s
                if mk.get("line"):
                    if x1 > xs:
                        c.create_line(xs, y + 0.4 * s, x1, y + 0.4 * s, fill=INK, width=w, tags=tag)
                    if ends_here:
                        c.create_line(x1, y + 0.4 * s, x1, y - 0.6 * s, fill=INK, width=w, tags=tag)
                elif ends_here:
                    c.create_text(x1, y, text="*", anchor="w", font=small, fill=INK, tags=tag)
            elif mk["type"] == "slur":
                self.draw_slur(tag, mk, starts_here, ends_here, x0, x1)

    def draw_slur(self, tag, mk, starts_here, ends_here, x0, x1):
        c, s = self.canvas, self.s
        a = self._heads_here.get((round(mk["beat"], 3), mk["hand"])) if starts_here else None
        b = self._heads_here.get((round(mk["end"], 3), mk["hand"])) if ends_here else None
        if (starts_here and a is None) or (ends_here and b is None) or (a is None and b is None):
            return
        up = mk["hand"] != "left"  # right-hand slurs over the notes, left-hand slurs under
        sign = -1 if up else 1

        def end_y(info):
            return (info[1] - 0.7 * s) if up else (info[2] + 0.7 * s)

        if a:
            x0 = a[0] + 0.3 * s
        if b:
            x1 = b[0] - 0.3 * s
        if x1 - x0 < s:
            return
        ya = end_y(a) if a else end_y(b)
        yb = end_y(b) if b else end_y(a)
        rise = min(2.2 * s, 0.6 * s + 0.08 * (x1 - x0))
        mid_y = (min(ya, yb) if up else max(ya, yb)) + sign * rise
        ink = FAINT if mk["hand"] == self.music.get("dim_hand") else INK
        xa, xb, t = x0 + 0.15 * (x1 - x0), x1 - 0.15 * (x1 - x0), 0.28 * s
        # A slur is thick in the middle and thin at the ends: a curved shape between two arcs.
        c.create_polygon(x0, ya, xa, mid_y, xb, mid_y, x1, yb, xb, mid_y - sign * t, xa, mid_y - sign * t,
                         smooth=True, fill=ink, outline=ink, width=1, tags=tag)

    def draw_marks(self, tag, n, hx, y, tops):
        """Result notes on the music: what you played instead, extra notes, pauses."""
        c, s = self.canvas, self.s
        small = (FONT, -max(9, round(1.15 * s)), "bold")
        for kind, text in self.marks.get(n["key"], []):
            if kind == "played":
                c.create_text(hx + 0.9 * s, y - 0.7 * s, text=text, anchor="sw", fill=BAD, font=small, tags=tag)
            elif kind == "extra":
                c.create_text(hx + 0.9 * s, y + 0.7 * s, text=text, anchor="nw", fill=BAD, font=small, tags=tag)
            elif kind == "pause":
                for dx in (-1.9 * s, -1.5 * s):
                    c.create_line(hx + dx, y - 1.4 * s, hx + dx, y + 0.2 * s, fill=TIMING, width=2, tags=tag)

    def _paint(self, key, pair):
        n = self.note_by_key.get(key)
        if n is None:
            return
        base = self.color_of(n)
        for item, hollow in self.heads.get(key, []):
            if pair is None:
                self.canvas.itemconfigure(item, outline=base, fill=PAPER if hollow else base)
            else:
                self.canvas.itemconfigure(item, outline=pair[0], fill=pair[1] if hollow else pair[0])

    def _locate(self, value, marks):
        if not marks:
            return None
        values = [mk[0] for mk in marks]
        i = bisect_right(values, value) - 1
        if i < 0:
            return marks[0][1], marks[0][2]
        if i >= len(marks) - 1:
            return marks[-1][1], marks[-1][2]
        (a, sa, xa), (b, sb, xb) = marks[i], marks[i + 1]
        f = (value - a) / (b - a) if b > a else 0.0
        if sa == sb:
            return sa, xa + f * (xb - xa)
        return sa, xa + f * (self.systems[sa]["x_end"] - xa)


# ================================================================ keyboard

class KeyboardView(tk.Canvas):
    """A piano keyboard. Keys to press light up in the hand's color; pressed keys turn green or red."""

    def __init__(self, parent, height=88):
        super().__init__(parent, height=height, bg=BG, highlightthickness=0)
        self.low, self.high = 48, 83
        self.keys = {}
        self.targets, self.upcoming, self.pressed = {}, {}, {}
        self.bind("<Configure>", lambda e: self.draw())

    def fit(self, pitches):
        """Show at least 3 octaves, covering these notes."""
        lo, hi = (min(pitches), max(pitches)) if pitches else (60, 71)
        lo, hi = lo - 2, hi + 2
        lo, hi = lo - lo % 12, hi + 11 - hi % 12
        while hi - lo + 1 < 36:
            if (lo + hi) / 2 > 60 and lo - 12 >= 21:
                lo -= 12
            elif hi + 12 <= 108:
                hi += 12
            else:
                lo -= 12
        self.low, self.high = max(21, lo), min(108, hi)
        self.draw()

    def spans(self, width=None):
        """{key: (left x, right x, is white)} for a canvas this wide (the keyboard's own width by default).
        The falling notes use this too, so they land exactly on their keys."""
        w = max(width or self.winfo_width(), 200)
        whites = [p for p in range(self.low, self.high + 1) if p % 12 in WHITE]
        ww = (w - 1) / len(whites)
        out = {p: (i * ww, (i + 1) * ww, True) for i, p in enumerate(whites)}
        bw = ww * 0.6
        for p in range(self.low, self.high + 1):
            if p % 12 not in WHITE and p - 1 in out:
                xc = out[p - 1][1]
                out[p] = (xc - bw / 2, xc + bw / 2, False)
        return out

    def draw(self):
        self.delete("all")
        self.keys = {}
        w, h = max(self.winfo_width(), 200), max(self.winfo_height(), 40)
        spans = self.spans(w)
        ww = next(x1 - x0 for x0, x1, white in spans.values() if white)
        size = -max(8, min(14, round(ww * 0.45)))
        bh = h * 0.62
        for p, (x0, x1, white) in sorted(spans.items(), key=lambda kv: not kv[1][2]):  # white keys first
            if white:
                r = self.create_rectangle(x0, 0, x1, h - 1, fill="white", outline="#a8a296")
                t = self.create_text((x0 + x1) / 2, h - 5, anchor="s", text="", font=(FONT, size, "bold"))
            else:
                r = self.create_rectangle(x0, 0, x1, bh, fill="#23272f", outline="#23272f")
                t = self.create_text((x0 + x1) / 2, bh - 3, anchor="s", text="", font=(FONT, max(size, -11), "bold"))
            self.keys[p] = (r, t, white)
        self.create_rectangle(0, 0, w, 3, fill="#5b5146", outline="", tags="strip")
        for p in self.keys:
            self.paint(p)

    def paint(self, p):
        if p not in self.keys:
            return
        r, t, white = self.keys[p]
        strong = True
        pressed = self.pressed.get(p)
        outline, width = ("#a8a296" if white else "#23272f"), 1
        # The key to play now always shows on top (in blue/purple), even over green or light blue,
        # so a repeated note is easy to see. Only a wrong key (red) shows over it.
        if pressed == "bad":
            fill = BAD
        elif p in self.targets:
            fill = hand_color(self.targets[p][0], 0)
            if pressed:  # being held right now: a green rim shows it was the right key
                outline, width = GOOD, 3
        elif pressed:
            fill = GOOD if pressed == "good" else NEUTRAL
        elif p in self.upcoming:
            fill, strong = hand_color(self.upcoming[p], 2 if white else 1), False
        else:
            fill, strong = ("white" if white else "#23272f"), False
        label, label_color = "", "white"
        if p in self.targets:
            label = self.targets[p][1]
        elif white and p % 12 == 0:
            label = f"C{p // 12 - 1}"
            label_color = "white" if strong else (INK if p == 60 else MUTED)
        self.itemconfigure(r, fill=fill, outline=outline, width=width)
        if width > 1:
            self.tag_raise(r)  # so the rim isn't hidden under the black keys next to it
            self.tag_raise(t)
            if white:
                for q in (p - 1, p + 1):
                    if q in self.keys and not self.keys[q][2]:
                        self.tag_raise(self.keys[q][0])
                        self.tag_raise(self.keys[q][1])
            self.tag_raise("strip")
        self.itemconfigure(t, text=label, fill=label_color)

    def show(self, targets, upcoming):
        """targets = {key: (hand, label)} to press now; upcoming = {key: hand} coming next."""
        self.targets, self.upcoming = targets, upcoming
        for p in self.keys:
            self.paint(p)

    def press(self, p, state):
        self.pressed[p] = state
        self.paint(p)

    def release(self, p):
        self.pressed.pop(p, None)
        self.paint(p)

    def clear_pressed(self):
        self.pressed = {}
        for p in self.keys:
            self.paint(p)


# ================================================================ falling notes

@lru_cache(maxsize=None)
def mix(color, other, amount):
    """A color part-way (0..1) toward another color."""
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * amount):02x}" for x, y in zip(a, b))


def velocity_shade(color, velocity, bg=FALL_BG):
    """A recorded note's color by how hard it was played: soft notes deeper and darker, loud ones brighter."""
    f = max(0.0, min(1.0, (velocity - 25) / 85))
    return mix(mix(color, bg, 0.5), mix(color, "#ffffff", 0.22), round(f, 2))


def rounded_box(x0, y0, x1, y1, r):
    """Corner points of a box with its corners cut off (it reads as rounded at this size)."""
    r = max(0.0, min(r, (x1 - x0) / 2, (y1 - y0) / 2))
    return (x0 + r, y0, x1 - r, y0, x1, y0 + r, x1, y1 - r, x1 - r, y1, x0 + r, y1, x0, y1 - r, x0, y0 + r)


class FallingView(tk.Canvas):
    """Falling notes above the keyboard: every note drops toward its key and reaches it at the moment it's
    played. A note's height is how long it's held. Notes of the other hand (when you practice one hand)
    are grey, and after playing, notes take the colors of how they went.

    The notes are drawn once, on a tall canvas (later notes higher up), and the view scrolls down it.
    Items tagged "fixed" (key lanes, the line above the keys) move with the view, so they stay put.
    """

    def __init__(self, parent, keyboard, on_pick=None, on_hover=None, on_wheel=None, status_of=None):
        super().__init__(parent, bg=FALL_BG, highlightthickness=0, confine=False, height=160, width=300)
        self.keyboard = keyboard
        self.on_pick, self.on_hover, self.on_wheel = on_pick, on_hover, on_wheel
        self.status_of = status_of or (lambda key: None)
        self.notes, self.dim, self.key_sharps, self.measures = [], set(), 0, []
        self.signature, self.shade = None, False
        self.message = "Choose a piece to see its music."
        self.beats, self.secs = [], []    # beat -> seconds, from the notes
        self.lit = set()
        self.seconds = 3.2                # seconds of music above the keys
        self.time, self.goal = 0.0, None  # the moment at the keys (in the piece's seconds); gliding to goal
        self.size, self.pps = (0, 0), 50.0
        self.top, self.fixed_top, self.region = None, 0, (0, 1)
        self.shapes, self.item_note, self.by_key = [], {}, defaultdict(list)
        self.hover_i = None
        self.dirty = True                 # needs drawing once it can be seen
        self._glide_job = self._layout_job = None
        self.bind("<Configure>", self._resized)
        self.bind("<Map>", lambda e: self.dirty and self._schedule_layout(0))
        self.bind("<Button-1>", self._click)
        self.bind("<Motion>", self._motion)
        self.bind("<Leave>", lambda e: self._set_hover(None))
        self.bind("<MouseWheel>", lambda e: self.on_wheel and self.on_wheel(1 if e.delta > 0 else -1))

    # ------------------------------------------------------------ public
    def set_notes(self, notes, key_sharps=0, measures=(), dim=(), message=None, shade=False):
        """notes to show; dim = keys of notes to show grey; measures = the piece's [{number, beat}];
        shade = color each note by how hard it was played (a recording of you)."""
        notes = sorted(notes or [], key=lambda n: (n["start"], n["pitch"]))
        dim = set(dim)
        if message:
            self.message = message
        signature = ([note_key(n) for n in notes], dim, key_sharps, len(measures or ()), shade)
        if signature == self.signature:
            self.repaint()
            return
        self.signature = signature
        self.notes, self.dim, self.key_sharps, self.shade = notes, dim, key_sharps, shade
        self.lit = set()
        pairs = sorted({(n["beat"], n["start"]) for n in notes if n.get("beat") is not None})
        self.beats, self.secs = [], []
        for b, s in pairs:
            if self.beats and (b - self.beats[-1] < 1e-6 or s <= self.secs[-1]):
                continue  # a chord (same beat) or a rolled note: keep the first
            self.beats.append(b)
            self.secs.append(s)
        self.measures = []
        if self.beats and measures:
            for m in measures:
                t = self.time_at(m["beat"])
                if notes[0]["start"] - 0.01 <= t <= notes[-1]["end"] + 0.01:
                    self.measures.append((t, m["number"]))
        elif notes and notes[0].get("measure") is not None:  # recorded pieces: where each section starts
            seen = set()
            for n in notes:
                if n.get("measure") not in seen:
                    seen.add(n.get("measure"))
                    self.measures.append((n["start"], n["measure"]))
        self.time, self.goal = (notes[0]["start"] if notes else 0.0), None
        self.layout()

    def set_zoom(self, seconds):
        self.seconds = seconds
        self.layout()

    def time_at(self, beat):
        """Seconds (in the notes' time) of a beat; before the first or after the last note it goes on at
        the speed of the nearest few beats."""
        b, s = self.beats, self.secs
        if not b:
            return None
        if len(b) == 1:
            return s[0] + (beat - b[0]) * 0.6

        def rate(i, j):
            return (s[j] - s[i]) / (b[j] - b[i])

        if beat <= b[0]:
            j = min(bisect_left(b, b[0] + 4), len(b) - 1)
            return s[0] + (beat - b[0]) * rate(0, j)
        if beat >= b[-1]:
            i = max(bisect_right(b, b[-1] - 4) - 1, 0)
            i = min(i, len(b) - 2)
            return s[-1] + (beat - b[-1]) * rate(i, len(b) - 1)
        i = bisect_right(b, beat) - 1
        return s[i] + (beat - b[i]) * rate(i, i + 1)

    def jump(self, t):
        """Show moment t at the keys right away (while listening or playing along)."""
        self.goal = None
        self.set_time(t)

    def glide_to(self, t):
        """Move smoothly to moment t (stepping through the music)."""
        self.goal = t
        if self._glide_job is None:
            self._glide()

    def light(self, keys):
        """Notes (by key) that sound or are to be played now: brighter, with a glow on the line."""
        keys = set(keys)
        changed, self.lit = self.lit ^ keys, keys
        for k in changed:
            for i in self.by_key.get(k, ()):
                self.paint(i)
        self.delete("glow")
        w, h = self.size
        if not w or not keys:
            return
        spans = self.keyboard.spans(w)
        done = set()
        for k in keys:
            for i in self.by_key.get(k, ()):
                n = self.notes[i]
                if n["pitch"] in done or n["pitch"] not in spans or k in self.dim:
                    continue
                done.add(n["pitch"])
                x0, x1, _ = spans[n["pitch"]]
                y = self.fixed_top + h
                self.create_rectangle(x0 + 1, y - 6, x1 - 1, y, fill=mix(self.color_of(n), "#ffffff", 0.55),
                                      outline="", tags=("fixed", "glow"))
        self.tag_raise("hit")

    def repaint(self, keys=None):
        """Paint notes again (after results change)."""
        if keys is None:
            for i in range(len(self.shapes)):
                self.paint(i)
            return
        for k in keys:
            for i in self.by_key.get(k, ()):
                self.paint(i)

    # ------------------------------------------------------------ drawing
    def y(self, t):
        return -t * self.pps

    def color_of(self, n):
        status = self.status_of(note_key(n))
        if status in STATUS_COLORS:
            return STATUS_COLORS[status]
        if self.shade and n.get("velocity"):
            return velocity_shade(hand_color(hand_of(n)), n["velocity"])
        return hand_color(hand_of(n))

    def layout(self):
        self._layout_job = None
        self.delete("all")
        self.shapes, self.item_note, self.by_key = [], {}, defaultdict(list)
        self.hover_i = None
        w, h = self.winfo_width(), self.winfo_height()
        # Draw whenever the falling notes are in use, also on a tab that isn't showing (Tk gives no
        # signal when that tab comes back at the same size). Not while sheet music is shown instead.
        if w < 60 or h < 30 or not self.winfo_manager():
            self.size, self.dirty = (0, 0), True
            return
        self.dirty = False
        # At least 50 pixels a second: a short view shows fewer seconds rather than squashing the notes.
        self.size, self.pps = (w, h), max(h / self.seconds, 50.0)
        y = self.y
        spans = self.keyboard.spans(w)
        notes = self.notes
        t0 = notes[0]["start"] if notes else 0.0
        t1 = max((n["end"] for n in notes), default=0.0)
        self.region = (round(y(t1 + 600)) - h, round(y(t0 - 600)) + h)
        self.configure(scrollregion=(0, self.region[0], w, self.region[1]))
        self.top, self.fixed_top = None, 0

        # Key lanes and the line above the keys stay where they are (drawn for a view whose top is y=0).
        for p, (x0, x1, white) in spans.items():
            if not white:
                self.create_rectangle(x0, -4, x1, h + 4, fill=FALL_LANE, outline="", tags=("fixed", "lane"))
            elif p % 12 in (0, 5) and p != self.keyboard.low:  # between B and C, and E and F
                self.create_line(x0, -4, x0, h + 4, fill=FALL_OCTAVE if p % 12 == 0 else FALL_LANE,
                                 tags=("fixed", "lane"))
        if not notes:
            self.create_text(w / 2, h / 2, text=self.message, fill=FALL_TEXT, font=(FONT, 11),
                             tags=("fixed", "lane"))
        for t, number in self.measures:
            self.create_line(0, y(t), w, y(t), fill=FALL_BAR)
            self.create_text(4, y(t) - 2, anchor="sw", text=str(number), fill=FALL_TEXT, font=(FONT, 8))

        ww = next((x1 - x0 for x0, x1, white in spans.values() if white), 20)
        size = max(7, min(12, round(ww * 0.42)))
        self.shapes = [None] * len(notes)
        # White-key notes first, so the narrower black-key notes are drawn on top of them.
        for i in sorted(range(len(notes)), key=lambda i: notes[i]["pitch"] % 12 not in WHITE):
            n = notes[i]
            span = spans.get(n["pitch"])
            if span is None:
                continue
            x0, x1, white = span
            x0, x1 = (x0 + 1.5, x1 - 1.5) if white else (x0 + 0.5, x1 - 0.5)
            bottom = y(n["start"])
            top = min(y(n["end"]) + 1.5, bottom - 5)  # a small gap between repeated notes
            shape = self.create_polygon(rounded_box(x0, top, x1, bottom, 3.5), width=1)
            label = None
            key = note_key(n)
            if key not in self.dim and bottom - top >= size + 7:
                letter, alter, _ = spell(n, self.key_sharps)
                text = letter + ACC_LABEL[alter]
                fs = size if white else max(7, size - 1)
                if x1 - x0 >= fs * 0.62 * len(text) + 2:
                    label = self.create_text((x0 + x1) / 2, bottom - 3, anchor="s", text=text,
                                             font=(FONT, -fs, "bold"))
                    self.item_note[label] = i
            self.shapes[i] = (shape, label, white)
            self.item_note[shape] = i
            self.by_key[key].append(i)
            self.paint(i)
        self.tag_lower("lane")
        self.create_line(0, h - 1, w, h - 1, fill=FALL_HIT, width=2, tags=("fixed", "hit"))
        self.set_time(self.goal if self.goal is not None else self.time)
        if self.lit:
            lit, self.lit = self.lit, set()
            self.light(lit)

    def paint(self, i):
        d = self.shapes[i] if i < len(self.shapes) else None
        if not d:
            return
        shape, label, white = d
        n = self.notes[i]
        key = note_key(n)
        if key in self.dim:
            self.itemconfigure(shape, fill=FALL_DIM, outline=mix(FALL_DIM, "#ffffff", 0.12), width=1)
            return
        base = self.color_of(n)
        if key in self.lit:
            fill, edge, width = mix(base, "#ffffff", 0.45), "#ffffff", 2
        else:
            fill = base if white else mix(base, "#000000", 0.22)
            edge, width = mix(base, "#ffffff", 0.35), 1
        self.itemconfigure(shape, fill=fill, outline=edge, width=width)
        if label:
            self.itemconfigure(label, fill=INK if key in self.lit else "white")

    def set_time(self, t):
        self.time = t
        w, h = self.size
        if not w:
            return
        top = round(self.y(t)) - h
        if top == self.top:
            return
        self.top = top
        y1, y2 = self.region
        self.yview_moveto((top - y1) / (y2 - y1))
        actual = round(self.canvasy(0))
        if actual != self.fixed_top:
            self.move("fixed", 0, actual - self.fixed_top)
            self.fixed_top = actual

    def _glide(self):
        self._glide_job = None
        if self.goal is None:
            return
        d = self.goal - self.time
        if not self.size[0] or abs(d) * self.pps < 0.75:
            self.set_time(self.goal)
            self.goal = None
            return
        self.set_time(self.time + d * 0.3)
        self._glide_job = self.after(16, self._glide)

    # ------------------------------------------------------------ events
    def _resized(self, event):
        if (event.width, event.height) != self.size:
            self._schedule_layout(60)

    def _schedule_layout(self, delay):
        if self._layout_job:
            self.after_cancel(self._layout_job)
        self._layout_job = self.after(delay, self.layout)

    def _note_at(self):
        items = self.find_withtag("current")
        return self.item_note.get(items[0]) if items else None

    def _click(self, event):
        i = self._note_at()
        if i is not None and self.on_pick:
            self.on_pick(note_key(self.notes[i]))

    def _motion(self, event):
        self._set_hover(self._note_at())

    def _set_hover(self, i):
        if i != self.hover_i:
            self.hover_i = i
            if self.on_hover:
                self.on_hover(self.notes[i] if i is not None else None)


# ================================================================ sound

def soundfont_file():
    for pattern in ("*.sf2", "*.sf3", "*.SF2", "*.SF3"):
        found = sorted(SOUND_DIR.glob(pattern))
        if found:
            return found[0]
    return None


def _fluidsynth_dlls():
    """Let pyfluidsynth find a FluidSynth unzipped into sound/fluidsynth (no system install needed)."""
    import os
    for dll in sorted(SOUND_DIR.glob("fluidsynth*/**/libfluidsynth*.dll")):
        folder = str(dll.parent)
        if folder not in os.environ.get("PATH", ""):
            os.environ["PATH"] = folder + os.pathsep + os.environ.get("PATH", "")
            try:
                os.add_dll_directory(folder)
            except (AttributeError, OSError):
                pass
        return


def synth_module():
    """A SoundFont synth that plays straight to the speakers, if one is installed."""
    _fluidsynth_dlls()
    for name in ("tinysoundfont", "fluidsynth"):
        try:
            return importlib.import_module(name)
        except Exception:
            continue
    return None


def output_ports():
    ports = []
    if soundfont_file() is not None and synth_module() is not None:
        ports.append(BUILTIN)
    try:
        ports += list(mido.get_output_names())
    except Exception:
        pass
    return ports


def output_label(name):
    if name == BUILTIN:
        return "Piano (built-in)"
    if "wavetable" in name.lower() or name.lower().startswith("microsoft"):
        return "Computer speakers"
    return "Keyboard: " + re.sub(r"\s+\d+$", "", name)


def output_kind(name):
    if name == BUILTIN:
        return "soundfont"
    return "speakers" if output_label(name) == "Computer speakers" else "keyboard"


class SoundFontOut:
    """Plays MIDI messages through a SoundFont piano (tinysoundfont or FluidSynth)."""

    def __init__(self):
        mod, path = synth_module(), soundfont_file()
        if mod is None or path is None:
            raise RuntimeError("no SoundFont synth installed")
        self.fluid = mod.__name__ == "fluidsynth"
        if self.fluid:
            # gain 1.1: the loudest bars of Un Sospiro / Liebestraum peak near 92% without clipping
            # (FluidSynth's default 0.2 is very quiet). 4 x 512-sample buffers keep the sound ~46 ms
            # behind the keyboard picture; the default 8 is ~93 ms.
            self.synth = mod.Synth(gain=1.1, **{"audio.periods": 4})
            sfid = self.synth.sfload(str(path))
            self.synth.program_select(0, sfid, 0, 0)
            # Open only the audio output. Synth.start() also opens a MIDI input, and Windows lets one
            # program use a MIDI input at a time, so it could take the keyboard away from the recorder.
            self.synth.audio_driver = mod.new_fluid_audio_driver(self.synth.settings, self.synth.synth)
            if not self.synth.audio_driver:
                self.synth.delete()
                raise RuntimeError("FluidSynth couldn't open the speakers")
        else:
            self.synth = mod.Synth()
            sfid = self.synth.sfload(str(path))
            self.synth.program_select(0, sfid, 0, 0)
            self.synth.start()
        self.cc = getattr(self.synth, "control_change", None) or getattr(self.synth, "cc")

    def send(self, msg):
        if msg.type == "note_on" and msg.velocity > 0:
            self.synth.noteon(0, msg.note, msg.velocity)
        elif msg.type in ("note_on", "note_off"):
            self.synth.noteoff(0, msg.note)
        elif msg.type == "control_change":
            self.cc(0, msg.control, msg.value)

    def close(self):
        try:
            time.sleep(0.3)  # let the last notes ring out
            (self.synth.delete if self.fluid else self.synth.stop)()
        except Exception:
            pass

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def open_output(port_name):
    """(output, kind). Falls back to the computer's own sound if the SoundFont piano won't start."""
    if port_name == BUILTIN:
        try:
            return SoundFontOut(), "soundfont"
        except Exception:
            port_name = next((p for p in mido.get_output_names() if output_kind(p) == "speakers"), None)
            if port_name is None:
                raise
    return mido.open_output(port_name), output_kind(port_name)


def loud(velocity, kind="speakers"):
    """Velocity to send. The Windows synth is quiet, so it gets a boost that keeps soft and loud apart:
    pp (33) -> 63, p (49) -> 74, mf (80) -> 96, f (96) -> 107, ff (112) -> 118.
    A keyboard or the SoundFont piano gets the real velocity (they have their own volume)."""
    v = max(1, min(127, int(velocity)))
    return max(1, min(127, round(40 + v * 0.7))) if kind == "speakers" else v


def play_notes(port_name, notes, speed=1.0, stop=None, on_start=None, on_note=None, lead=0.35, pedal=None,
               controls=None):
    """Play notes ({pitch, start, end, velocity}) through a sound output. Blocks until done or `stop` is set.

    Notes may have play_start/play_end (rolled chords, staccato, a MIDI file's timing); pedal is
    [[down, up], ...] in the same seconds as the notes. controls = [(seconds, control, value)] is sent
    exactly as given instead (a recording of you: the pedals as you moved them). on_start(t0, first) is
    called with the perf_counter time the first note sounds and its start time in the piece;
    on_note(is_on, note) for every note as it starts and ends.
    """
    if not notes:
        return False
    first = min(min(n["start"], n.get("play_start", n["start"])) for n in notes)
    events = []  # (time, order, kind, note): at the same moment release, lift pedal, press, pedal down
    for n in notes:
        on = (n.get("play_start", n["start"]) - first) / speed
        off = max(on + 0.04, (n.get("play_end", n["end"]) - first) / speed - 0.01)
        events += [(on, 2, "on", n), (off, 0, "off", n)]
    last = max(e[0] for e in events)
    for down, up in pedal or []:
        a, b = (down - first) / speed, (up - first) / speed
        if b <= 0 or a >= last:
            continue
        a, b = max(0.0, a), min(b, last + 0.6)
        # Press just after the notes it should hold (so the old harmony is let go first).
        events += [(a + min(0.04, (b - a) / 2), 3, "down", None), (b, 1, "up", None)]
    for t, control, value in controls or []:
        # Before the first note: sent straight away (in order, so each pedal ends up where it was).
        # After the last one: for 3 seconds, so a pedal held at the end still rings out, then let go.
        if (t - first) / speed <= last + 3.0:
            events.append(((t - first) / speed, 1, "cc", (control, value)))
    events.sort(key=lambda e: (e[0], e[1]))
    held = defaultdict(int)
    out, kind = open_output(port_name)
    with out:
        out.send(mido.Message("program_change", program=0))  # acoustic grand piano
        out.send(mido.Message("control_change", control=7, value=127))   # channel volume all the way up
        out.send(mido.Message("control_change", control=11, value=127))  # expression all the way up
        out.send(mido.Message("control_change", control=64, value=0))    # pedal up to start with
        t0 = time.perf_counter() + lead
        if on_start:
            on_start(t0, first)
        try:
            for t, _, what, n in events:
                while (left := t0 + t - time.perf_counter()) > 0:
                    if stop is not None and stop.is_set():
                        return False
                    time.sleep(min(left, 0.01))
                if stop is not None and stop.is_set():
                    return False
                if what == "down":
                    out.send(mido.Message("control_change", control=64, value=127))
                    continue
                if what == "up":
                    out.send(mido.Message("control_change", control=64, value=0))
                    continue
                if what == "cc":
                    out.send(mido.Message("control_change", control=n[0], value=n[1]))
                    continue
                p = n["pitch"]
                if what == "on":
                    if held[p]:
                        out.send(mido.Message("note_off", note=p))  # strike it again
                    out.send(mido.Message("note_on", note=p, velocity=loud(n.get("velocity", 72), kind)))
                    held[p] += 1
                elif held[p]:
                    held[p] -= 1
                    if not held[p]:
                        out.send(mido.Message("note_off", note=p))
                if on_note:
                    on_note(what == "on", n)
            time.sleep(0.4)
            return True
        finally:
            out.send(mido.Message("control_change", control=64, value=0))
            for control in sorted({c for _, c, _ in controls or ()} - {64}):  # sostenuto / soft pedal up too
                out.send(mido.Message("control_change", control=control, value=0))
            for p, count in held.items():
                if count:
                    out.send(mido.Message("note_off", note=p))
            out.send(mido.Message("control_change", control=123, value=0))  # all notes off


# ================================================================ the panel

class MusicPanel(ttk.Frame):
    """Sheet music + keyboard with Listen and step buttons. Follows along while you play or listen.

    Modes: "idle" (click notes / step through), "live" (you're playing), "listen" (the app is playing).
    """

    panels = []  # every panel, so a change of Sheet music / Falling notes applies to all of them

    def __init__(self, parent, scale=1.0, settings=None, on_listen=None, sound_var=None, on_sound=None,
                 refresh_sounds=None, tooltip=None):
        super().__init__(parent)
        MusicPanel.panels.append(self)
        self.settings = settings if settings is not None else {}
        tip = tooltip or (lambda widget, text: None)
        self.bar = bar = ttk.Frame(self)
        bar.pack(fill="x")
        self.listen_btn = ttk.Button(bar, text="▶  Listen", width=11, command=on_listen, takefocus=False)
        self.listen_btn.pack(side="left")
        tip(self.listen_btn, "Hear the music at your practice tempo, without opening another app. "
                             "The keys light up as each note plays.")
        for text, step, hint in (("◀", -1, "Step back one note (or press the ← key)."),
                                 ("▶", 1, "Step forward one note (or press the → key).")):
            b = ttk.Button(bar, text=text, width=3, style="Small.TButton", takefocus=False,
                           command=lambda d=step: self.step(d))
            b.pack(side="left", padx=(10 if step < 0 else 2, 0))
            tip(b, hint)
        self.display = tk.StringVar(value=self.settings.get("music_view", "sheet"))
        switch = ttk.Frame(bar)
        switch.pack(side="left", padx=(14, 0))
        for text, value, hint in (
                ("Sheet music", "sheet", "Show the music as sheet music."),
                ("Falling notes", "falling", "Show the notes falling onto the keyboard. Each note reaches its "
                                             "key when it's time to play it, and taller notes are held longer.")):
            b = ttk.Radiobutton(switch, text=text, value=value, variable=self.display, style="Small.Toolbutton",
                                takefocus=False, command=self.display_changed)
            b.pack(side="left")
            tip(b, hint)
        for text, d, hint in (("+", 1, "Bigger music (falling notes: taller)"),
                              ("−", -1, "Smaller music (falling notes: see further ahead)")):
            b = ttk.Button(bar, text=text, width=3, style="Small.TButton", takefocus=False,
                           command=lambda d=d: self.zoom_by(d))
            b.pack(side="right", padx=(2, 0))
            tip(b, hint)
        self.sound_box = ttk.Combobox(bar, textvariable=sound_var, state="readonly", width=22,
                                      postcommand=refresh_sounds, takefocus=False)
        self.sound_box.pack(side="right", padx=(4, 14))
        self.sound_box.bind("<<ComboboxSelected>>", lambda e: on_sound and on_sound())
        tip(self.sound_box, "Where Listen plays: your computer's speakers (a built-in piano sound), or your "
                            "keyboard's own speakers if it accepts notes from the computer.")
        ttk.Label(bar, text="Sound").pack(side="right")

        # Keyboard and info line are packed first (at the bottom) so that, in a small window, the
        # sheet music shrinks instead of the keyboard.
        self.keyboard = KeyboardView(self, height=round(86 * scale))
        self.keyboard.pack(side="bottom", fill="x")
        self.row = row = ttk.Frame(self)
        row.pack(side="bottom", fill="x", pady=(5, 5))
        self.info = ttk.Label(row, text="", style="Muted.TLabel")
        self.info.pack(side="left")
        self.legend = ttk.Frame(row)
        self.legend.pack(side="right")
        self.sheet = SheetView(self, scale, on_pick=self.pick, on_hover=self.hover)
        self.sheet.zoom = float(self.settings.get("sheet_zoom", 1.0))
        self.sheet.pack(fill="both", expand=True, pady=(8, 0))
        self.falling = FallingView(self, self.keyboard, on_pick=self.pick, on_hover=self.fall_hover,
                                   on_wheel=self.fall_wheel, status_of=lambda key: self.sheet.status.get(key))
        self.falling.seconds = float(self.settings.get("fall_zoom", 3.2))
        self.shown, self.force_sheet = "sheet", False

        self.ref, self.view, self.music = None, None, None
        self.chords, self.key_chord, self.pos = [], {}, None
        self.mode, self.pending, self.info_text = "idle", False, ""
        self.result_notes = {}
        self.remaining = set()
        self.metronome, self.bpm, self.count_in, self.start_beat = False, 60, 0, 0.0
        self.clicks, self.last_click = 0, None
        self.listen_t0 = self.listen_first = None
        self.listen_speed, self.listen_map, self.sounding = 1.0, False, {}
        self._job = None
        self.set_info("Choose a piece to see its music.")
        self.show_display()

    # ------------------------------------------------------------ sheet music or falling notes
    def display_changed(self):
        value = self.display.get()
        self.settings["music_view"] = value
        for p in MusicPanel.panels:
            if p.winfo_exists():
                if p is not self:
                    p.display.set(value)
                p.show_display()

    def show_display(self):
        """Show the sheet music or the falling notes (Test myself in Learn always uses the sheet music)."""
        mode = "sheet" if self.force_sheet else self.display.get()
        if mode == self.shown:
            return
        self.shown = mode
        self.row.pack_forget()
        if mode == "falling":
            # The notes fall straight onto the keyboard, so the info line moves to the top.
            self.sheet.pack_forget()
            self.row.pack(side="top", fill="x", pady=(6, 4), after=self.bar)
            self.falling.pack(side="bottom", fill="both", expand=True, after=self.keyboard)
        else:
            self.falling.pack_forget()
            self.row.pack(side="bottom", fill="x", pady=(5, 5), after=self.keyboard)
            self.sheet.pack(fill="both", expand=True, pady=(8, 0))

    def fall_notes(self, notes, dim=()):
        self.falling.set_notes(notes, self.key_sharps(), (self.ref or {}).get("measures") or (), dim)

    def fall_view(self):
        """Falling notes for the measures and hand being viewed (the other hand grey)."""
        src = [(m["src"], m["dim"]) for bar in (self.music or {}).get("bars", []) for col in bar["cols"]
               for ch in col["chords"].values() for m in ch["notes"]]
        self.fall_notes([n for n, _ in src], {note_key(n) for n, d in src if d})

    def fall_hover(self, n):
        if n is None:
            self.info.config(text=self.info_text)
            return
        letter, alter, octave = spell(n, self.key_sharps())
        where = n.get("_pos") or (f"measure {n['measure']}" if n.get("measure") is not None else "")
        text = f"{letter}{ACC_LABEL[alter]}{octave}" + (f", {where}" if where else "")
        if n.get("hand") in ("right", "left"):
            text += f", {n['hand']} hand"
        notes = self.result_notes.get(note_key(n))
        if notes:
            text += ":  " + ";  ".join(notes)
        self.info.config(text=text)

    def fall_wheel(self, d):
        """Mouse wheel over the falling notes: move through the music (up = later)."""
        if self.mode != "idle" or not self.chords:
            return
        f = self.falling
        t = (f.goal if f.goal is not None else f.time) + d * f.seconds / 5
        starts = [c["start"] for c in self.chords]
        i = bisect_left(starts, t - 1e-6) if d > 0 else bisect_right(starts, t + 1e-6) - 1
        if self.pos is not None and i == self.pos:
            i += d
        self.select(max(0, min(i, len(self.chords) - 1)))

    # ------------------------------------------------------------ setup
    def set_piece(self, ref):
        self.ref, self.view = ref, None
        self.result_notes = {}
        self.keyboard.fit([n["pitch"] for n in ref["notes"]] if ref else [])
        self.falling.set_notes([])
        if ref is None:
            self.sheet.set_music(None, "Choose a piece to see its music.")
            self.chords, self.pos = [], None
            self.keyboard.show({}, {})

    def set_view(self, spots, hand, force=False):
        """Show measures spots = (first, last) or None for all, for one hand or None for all."""
        if self.ref is None or (not force and self.view == (spots, hand)):
            return
        self.view = (spots, hand)
        if self.mode != "idle":
            self.pending = True  # applied when playing/listening ends
            return
        self.apply_view()

    def apply_view(self):
        self.pending = False
        spots, hand = self.view
        self.music = build_music(self.ref, spots, hand)
        unit = "measures" if self.ref.get("unit") == "measure" else "sections"
        empty = f"This piece has no {unit} {spots[0]}-{spots[1]}." if spots else "This piece has no notes."
        self.sheet.set_music(self.music, empty)
        self.result_notes = {}
        self.legend_hands()
        self.load_idle_chords()
        self.select(0)

    def load_idle_chords(self):
        live = [n["src"] for bar in (self.music or {}).get("bars", []) for col in bar["cols"]
                for ch in col["chords"].values() for n in ch["notes"] if not n["dim"]]
        self.set_chords(make_chords(live, self.key_sharps()))
        self.fall_view()

    def set_chords(self, chords):
        self.chords = chords
        self.key_chord = {k: i for i, c in enumerate(chords) for k in c["keys"]}

    def key_sharps(self):
        return int((self.ref or {}).get("key_sharps") or 0)

    def zoom_by(self, d):
        if self.shown == "falling":
            f = self.falling
            i = min(range(len(FALL_ZOOMS)), key=lambda k: abs(FALL_ZOOMS[k] - f.seconds))
            f.set_zoom(FALL_ZOOMS[max(0, min(len(FALL_ZOOMS) - 1, i + d))])
            self.settings["fall_zoom"] = f.seconds
            return
        z = self.sheet.zoom
        i = min(range(len(ZOOMS)), key=lambda k: abs(ZOOMS[k] - z))
        z = ZOOMS[max(0, min(len(ZOOMS) - 1, i + d))]
        self.sheet.zoom = self.settings["sheet_zoom"] = z
        self.sheet.redraw()
        if self.pos is not None and self.pos < len(self.chords):
            self.sheet.show_band(self.chords[self.pos]["keys"][0])

    # ------------------------------------------------------------ info line + legend
    def set_info(self, text):
        self.info_text = text
        self.info.config(text=text)

    def hover(self, key):
        if key is None:
            self.info.config(text=self.info_text)
            return
        n = self.sheet.note_by_key.get(key)
        if n is None:
            return
        src = n["src"]
        text = f"{n['letter']}{ACC_LABEL[n['alter']]}{n['octave']}, {src.get('_pos') or ''}".rstrip(", ")
        if n["hand"] in ("right", "left"):
            text += f", {n['hand']} hand"
        notes = self.result_notes.get(key)
        if notes:
            text += ":  " + ";  ".join(notes)
        elif key in self.sheet.status:
            text += ":  right!" if self.sheet.status[key] == "good" else ""
        self.info.config(text=text)

    def _legend(self, items):
        for w in self.legend.winfo_children():
            w.destroy()
        for color, text in items:
            sw = tk.Canvas(self.legend, width=11, height=11, bg=BG, highlightthickness=0)
            sw.create_rectangle(0, 0, 11, 11, fill=color, outline="")
            sw.pack(side="left", padx=(12, 4))
            ttk.Label(self.legend, text=text, style="Muted.TLabel").pack(side="left")

    def legend_hands(self):
        hands = (self.ref or {}).get("hands") or []
        items = [(hand_color(h), f"{h} hand") for h in ("right", "left") if h in hands]
        if not items:
            items = [(hand_color("right"), "play now")]
        self._legend(items + [(hand_color("right", 2), "next")])

    def legend_results(self):
        self._legend([(GOOD, "right"), (BAD, "wrong or missed"), (TIMING, "early, late or a pause")])

    # ------------------------------------------------------------ idle: step through the music
    def select(self, i, scroll=True):
        if not self.chords or i is None:
            self.pos = None
            self.keyboard.show({}, {})
            self.sheet.highlight({})
            self.sheet.canvas.delete("band")
            self.sheet.band_key = None
            self.falling.light(())
            if not self.chords:
                self.set_info("")
            return
        self.pos = max(0, min(i, len(self.chords) - 1))
        self.show_pos(scroll)
        c = self.chords[self.pos]
        where = (c["pos"][:1].upper() + c["pos"][1:]) if c["pos"] else ""
        self.set_info(f"{where}:  {chord_text(c)}" if where else chord_text(c))

    def step(self, d):
        if self.mode != "idle" or not self.chords:
            return
        self.select((self.pos if self.pos is not None else -1 if d > 0 else len(self.chords)) + d)

    def pick(self, key):
        if self.mode == "idle" and key in self.key_chord:
            self.select(self.key_chord[key], scroll=False)

    def show_pos(self, scroll=True):
        """Light up the current chord (and the next one, lighter) on the keyboard and the music."""
        ch = self.chords[self.pos] if self.pos is not None and self.pos < len(self.chords) else None
        nxt = self.chords[self.pos + 1] if self.pos is not None and self.pos + 1 < len(self.chords) else None
        targets = {p: (hand, short) for p, (hand, short, _) in ch["pitches"].items()} if ch else {}
        upcoming = {p: hand for p, (hand, _, _) in nxt["pitches"].items() if p not in targets} if nxt else {}
        self.keyboard.show(targets, upcoming)
        self.falling.light(ch["keys"] if ch else ())
        if ch:
            self.sheet.highlight({k: (hand_color(k[2]), hand_color(k[2], 2)) for k in ch["keys"]})
            self.sheet.show_band(ch["keys"][0], scroll)
            if not (self.mode == "live" and self.metronome):
                self.falling.glide_to(ch["start"])
        else:
            self.sheet.highlight({})
            self.sheet.canvas.delete("band")
            self.sheet.band_key = None

    # ------------------------------------------------------------ live: you're playing
    def start_live(self, ref, bpm, metronome, count_in_beats):
        self.stop_mode()
        if self.view is not None and self.pending:
            self.apply_view()
        self.mode = "live"
        self.sheet.clear_results()
        self.falling.repaint()
        self.result_notes = {}
        self.legend_hands()
        self.set_chords(make_chords(ref["notes"], self.key_sharps()))
        self.metronome, self.bpm = metronome, bpm or 60
        self.count_in, self.start_beat = count_in_beats, ref.get("start_beat", 0.0)
        self.clicks, self.last_click = 0, None
        self.keyboard.clear_pressed()
        self.fall_notes(ref["notes"])
        if metronome:  # the notes come down during the count-in
            t = self.falling.time_at(self.start_beat - self.count_in)
            if t is not None:
                self.falling.jump(t)
        self.set_pos(0)
        self._run()

    def click(self, t):
        """A metronome click happened at time t (time.perf_counter)."""
        self.last_click = (self.start_beat + self.clicks - self.count_in, t)
        self.clicks += 1

    def set_pos(self, j):
        self.pos = j
        self.remaining = set(self.chords[j]["pitches"]) if j < len(self.chords) else set()
        self.show_pos(scroll=True)
        if j < len(self.chords):
            c = self.chords[j]
            self.set_info(f"Play:  {chord_text(c)}" + (f"   ({c['pos']})" if c["pos"] else ""))
        else:
            self.set_info("That's the end. Your result is coming...")

    def note_event(self, on, pitch):
        """A key went down or up on your keyboard."""
        if self.mode == "listen":
            return
        if self.mode == "learn":
            self.learn_note(on, pitch)
            return
        if not on:
            self.keyboard.release(pitch)
            return
        self.keyboard.press(pitch, self.follow(pitch) if self.mode == "live" else "neutral")

    def follow(self, pitch):
        """Move along the music as you play. Returns 'good' or 'bad' for the key you pressed."""
        i, chords = self.pos, self.chords
        if i is None or i >= len(chords):
            return "bad" if chords else "neutral"
        if pitch in self.remaining:
            self.remaining.discard(pitch)
            if not self.remaining:
                self.set_pos(i + 1)
            return "good"
        for j in range(i + 1, min(i + 4, len(chords))):  # skipped a note or two: catch up
            if pitch in chords[j]["pitches"]:
                self.set_pos(j)
                self.remaining.discard(pitch)
                if not self.remaining:
                    self.set_pos(j + 1)
                return "good"
        if pitch in chords[i]["pitches"] or (i > 0 and pitch in chords[i - 1]["pitches"]):
            return "good"  # played again
        return "bad"

    def stop_live(self):
        if self.mode != "live":
            return
        self.mode = "idle"
        self.keyboard.clear_pressed()
        self.sheet.hide_playhead()
        if self.pending and self.view is not None:
            self.apply_view()
        else:
            self.load_idle_chords()
            self.select(0)

    def show_results(self, graded_notes, res, describe):
        """Color the notes: green = right, red = wrong or missed, orange = early, late or a pause."""
        status = {note_key(n): "good" for n in graded_notes}
        marks, notes = defaultdict(list), defaultdict(list)
        for e in res["events"]:
            if "ref_start" not in e:
                continue
            k = (round(e["ref_start"], 3), e["ref_pitch"], e["hand"])
            kind = e["kind"]
            notes[k].append(describe(e).split("  (")[0])
            if kind in ("missed", "wrong"):
                status[k] = "bad"
                if kind == "wrong":
                    marks[k].append(("played", e["played"]))
            elif kind in ("late", "early", "hesitation"):
                if status.get(k) != "bad":
                    status[k] = "timing"
                if kind == "hesitation":
                    marks[k].append(("pause", ""))
            elif kind == "extra":
                marks[k].append(("extra", "+" + e["note"]))
        self.result_notes = dict(notes)
        self.sheet.set_results(status, dict(marks))
        self.falling.repaint()
        self.legend_results()
        self.select(None)
        self.set_info("Hover over a note to see what happened. Click a note to see its keys.")

    # ------------------------------------------------------------ listen: the app is playing
    def start_listen(self, notes=None, text="Listening...", shown=None):
        """notes = the piece's notes (followed on the music), or None for a recording of you.
        shown = the notes to show falling (a recording of you, say); notes by default."""
        self.stop_mode()
        self.mode = "listen"
        self.listen_map = notes is not None
        if notes is not None:
            self.set_chords(make_chords(notes, self.key_sharps()))
            self.pos = None
        shown = shown if shown is not None else notes
        if notes is None and shown:  # a recording of you: no measures to line up with; brighter = louder
            self.falling.set_notes(shown, self.key_sharps(), shade=True)
        else:
            self.fall_notes(shown or [])
        self.falling.light(())
        if shown:  # the first notes start a little above the keys (playing starts a moment from now)
            self.falling.jump(min(n["start"] for n in shown) - 0.3)
        self.sounding = {}
        self.listen_t0 = None
        self.keyboard.clear_pressed()
        self.keyboard.show({}, {})
        self.set_info(text)
        self._run()

    def listen_started(self, t0, first, speed):
        self.listen_t0, self.listen_first, self.listen_speed = t0, first, speed

    def listen_note(self, on, n):
        if self.mode != "listen":
            return
        p, key = n["pitch"], note_key(n)
        if on:
            entry = self.sounding.setdefault(p, [hand_of(n), 0, set()])
            entry[1] += 1
            entry[2].add(key)
            i = self.key_chord.get(key) if self.listen_map else None
            if i is not None and i != self.pos:
                self.pos = i
                self.sheet.show_band(self.chords[i]["keys"][0], scroll=False)
        elif p in self.sounding:
            entry = self.sounding[p]
            entry[1] -= 1
            entry[2].discard(key)
            if entry[1] <= 0:
                del self.sounding[p]
        names = {}
        if self.listen_map:
            for c in (self.chords[self.pos],) if self.pos is not None else ():
                names.update({q: short for q, (_, short, _) in c["pitches"].items()})
        targets = {q: (e[0], names.get(q, "")) for q, e in self.sounding.items()}
        nxt = self.chords[self.pos + 1] if self.listen_map and self.pos is not None \
            and self.pos + 1 < len(self.chords) else None
        upcoming = {q: h for q, (h, _, _) in nxt["pitches"].items() if q not in targets} if nxt else {}
        self.keyboard.show(targets, upcoming)
        keys = {k for e in self.sounding.values() for k in e[2]}
        self.falling.light(keys)
        if self.listen_map:
            self.sheet.highlight({k: (hand_color(k[2]), hand_color(k[2], 2)) for k in keys})

    def stop_listen(self):
        if self.mode != "listen":
            return
        self.mode = "idle"
        self.sheet.hide_playhead()
        self.keyboard.show({}, {})
        if self.pending and self.view is not None:
            self.apply_view()
            return
        stopped_at = self.pos
        if self.listen_map:
            self.load_idle_chords()
        else:
            self.fall_view()
        if self.sheet.status:  # results are showing: keep them, nothing selected
            self.select(None)
            self.set_info("Hover over a note to see what happened. Click a note to see its keys.")
        else:
            self.select(stopped_at or 0, scroll=False)

    # ------------------------------------------------------------ learn: wait until you play the right notes
    def start_learn(self, ref, redo_measure=False, hide_keys=False, on_progress=None, on_finish=None):
        """Step through the music at your own pace. A wrong note means playing that chord (or the
        whole measure) again. on_progress(done, total, measure, mistakes); on_finish(summary)."""
        self.stop_mode()
        if self.view is not None and self.pending:
            self.apply_view()
        self.mode = "learn"
        self.sheet.clear_results()
        self.falling.repaint()
        self.result_notes = {}
        self._legend([(GOOD, "right first time"), (BAD, "needed another try"), (hand_color("right"), "play now")])
        self.set_chords(make_chords(ref["notes"], self.key_sharps()))
        self.redo_measure, self.hide_keys = redo_measure, hide_keys
        self.force_sheet = hide_keys  # falling notes would give away the keys
        self.show_display()
        self.fall_notes(ref["notes"])
        self.on_progress, self.on_finish = on_progress, on_finish
        self.slips, self.wrong_notes = {}, 0
        self.keyboard.clear_pressed()
        self.learn_goto(0)

    def learn_goto(self, j, hint=False):
        self.pos = j
        c = self.chords[j]
        self.remaining = set(c["pitches"])
        self.hint = hint
        self.show_pos(scroll=True)
        if self.hide_keys and not hint:
            self.keyboard.show({}, {})  # test yourself: read it from the music
            self.set_info("Find the highlighted note" + ("s" if len(c["pitches"]) > 1 else "") +
                          " in the music on your keyboard" + (f"   ({c['pos']})" if c["pos"] else ""))
        else:
            self.set_info(f"Play:  {chord_text(c)}" + (f"   ({c['pos']})" if c["pos"] else ""))
        self._progress()

    def _progress(self):
        if self.on_progress and self.chords:
            c = self.chords[min(self.pos, len(self.chords) - 1)]
            self.on_progress(self.pos, len(self.chords), c["notes"][0].get("measure"), self.wrong_notes)

    def _mark(self, i, status):
        for key in self.chords[i]["keys"]:
            if status:
                self.sheet.status[key] = status
            else:
                self.sheet.status.pop(key, None)
            self.sheet._paint(key, None)
        self.falling.repaint(self.chords[i]["keys"])

    def learn_note(self, on, pitch):
        if not on:
            self.keyboard.release(pitch)
            return
        if self.pos is None or self.pos >= len(self.chords):
            return
        i, c = self.pos, self.chords[self.pos]
        if pitch in self.remaining:
            self.remaining.discard(pitch)
            self.keyboard.press(pitch, "good")
            if self.remaining:
                return
            self._mark(i, "bad" if self.slips.get(i) else "good")
            if i + 1 < len(self.chords):
                self.learn_goto(i + 1)
            else:
                self.finish_learn()
            return
        if pitch in c["pitches"]:
            self.keyboard.press(pitch, "good")  # pressed again: no harm
            return
        # A wrong note: count it and redo.
        self.keyboard.press(pitch, "bad")
        self.slips[i] = self.slips.get(i, 0) + 1
        self.wrong_notes += 1
        letter, alter, octave = spell({"pitch": pitch}, self.key_sharps())
        played = f"{letter}{ACC_LABEL[alter]}{octave}"
        start = i
        if self.redo_measure:
            measure = c["notes"][0].get("measure")
            while start > 0 and self.chords[start - 1]["notes"][0].get("measure") == measure:
                start -= 1
            for k in range(start, i + 1):
                self._mark(k, None)
        self.learn_goto(start, hint=True)
        again = "Start the measure again" if start < i else "Try again"
        self.set_info(f"You played {played}.  {again}:  {chord_text(self.chords[start])}")

    def finish_learn(self):
        by_measure = defaultdict(int)
        for i, count in self.slips.items():
            by_measure[self.chords[i]["notes"][0].get("measure")] += count
        summary = {"chords": len(self.chords), "mistakes": self.wrong_notes, "by_measure": dict(by_measure)}
        self.pos = len(self.chords)
        self._progress()
        self.stop_learn()
        if self.on_finish:
            self.on_finish(summary)

    def stop_learn(self):
        if self.mode != "learn":
            return
        self.mode = "idle"
        self.force_sheet = False
        self.show_display()
        self.keyboard.clear_pressed()
        if self.pending and self.view is not None:
            self.apply_view()
            return
        self.load_idle_chords()
        if self.sheet.status:
            self.select(None)
            self.set_info("Green: right first time. Red: needed another try. Click a note to see its keys.")
        else:
            self.select(0)

    def stop_mode(self):
        """End live, listen or learn mode (e.g. after an error)."""
        if self.mode == "live":
            self.stop_live()
        elif self.mode == "listen":
            self.stop_listen()
        elif self.mode == "learn":
            self.stop_learn()

    # ------------------------------------------------------------ animation
    def _run(self):
        if self._job is None:
            self._tick()

    def _tick(self):
        self._job = None
        if self.mode not in ("live", "listen"):
            return
        now = time.perf_counter()
        falling = self.shown == "falling"
        if self.mode == "live" and self.metronome and self.last_click:
            b0, t0 = self.last_click
            beat = b0 + min(1.05, (now - t0) * self.bpm / 60)
            if falling and (t := self.falling.time_at(beat)) is not None:
                self.falling.jump(t)
            if beat >= self.start_beat - 1e-3:
                self.sheet.set_playhead(beat, "beat")
                j = self.pos if self.pos is not None else 0
                while j < len(self.chords) and self.chords[j]["beat"] is not None and self.chords[j]["beat"] < beat - 0.5:
                    j += 1  # the music has moved on without you
                if j != self.pos:
                    self.set_pos(j)
        elif self.mode == "listen" and self.listen_t0 is not None:
            at = self.listen_first + (now - self.listen_t0) * self.listen_speed
            if falling:
                self.falling.jump(at)  # also before the first note: the notes slide in from above
            if self.listen_map and now >= self.listen_t0:
                self.sheet.set_playhead(at, "sec")
        self._job = self.after(16 if falling else 30, self._tick)
