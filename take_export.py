"""
take_export.py - your recordings, the way you played them.

Every attempt is saved as recordings/<take>.json (the notes, with how hard you hit each key) and
recordings/<take>.mid (everything the keyboard sent, including how far down the pedal was, many times a
second). This module:

  load_take(take)      the notes and the pedal of a recording, and which hand played each note
                       (matched to the music, so the colors are right even where the hands cross)
  render_audio(...)    your playing through the SoundFont piano (FluidSynth), with your loudness and your
                       pedal, rendered offline (much faster than real time)
  export(take, path)   save it as a video with falling notes (.mp4), audio (.mp3 / .wav) or MIDI (.mid)

Video and MP3 use PyAV (FFmpeg inside: pip install av). The piano sound needs pyfluidsynth, FluidSynth
and a .sf2 SoundFont, like the app's "Piano (built-in)" sound (see Help > Better piano sound).

Run:   python take_export.py <take name or .json path> <file.mp4|.mp3|.wav|.mid>
"""

import argparse
import json
import math
import re
import shutil
import sys
import wave
from bisect import bisect_right
from datetime import datetime
from difflib import SequenceMatcher
from pathlib import Path

import mido
import numpy as np

import music_view as mv
import practice_coach as pc
from analyze_recordings import group_onsets
from midi_recorder import RECORDINGS_DIR

RATE = 44100
PEDALS = {64: "sustain", 66: "sostenuto", 67: "soft"}   # the controls a piano's pedals send
FORMATS = [(".mp4", "Video with falling notes (.mp4)"), (".mp3", "Audio (.mp3)"),
           (".wav", "Audio, best quality (.wav)"), (".mid", "MIDI file (.mid)")]
VIDEO_SIZE, FPS = (1280, 720), 60
VIDEO_LEAD = 2.0    # seconds of falling notes before the first note reaches the keys
AUDIO_LEAD = 0.4    # silence before the first note in an audio file
FONT_DIR = Path("C:/Windows/Fonts")


class ExportError(Exception):
    """Something the player can fix (no piano sound installed, an empty recording...)."""


class Cancelled(Exception):
    pass


# ================================================================ loading a take

def take_path(take):
    """recordings/<take> (no extension) for a take's name, or its .json / .mid file anywhere."""
    p = Path(take)
    if p.suffix.lower() in (".json", ".mid"):
        p = p.with_suffix("")
    return p if p.parent != Path(".") else RECORDINGS_DIR / p.name


def take_file(base, ext):
    return base.parent / (base.name + ext)  # not with_suffix: a piece's name may have a dot in it


def take_info(take):
    """{"piece", "mode", "time"} from a take's name, e.g. 'maybe_-_yiruma_practice_20261220_113918'."""
    m = re.fullmatch(r"(.+)_(practice|drill)_(\d{8}_\d{6})", take_path(take).name)
    if not m:
        return {"piece": None, "mode": None, "time": None}
    return {"piece": m[1] + "_ref", "mode": m[2], "time": datetime.strptime(m[3], "%Y%m%d_%H%M%S")}


def log_entry(take, log=None):
    """The practice-log entry of a take (its score, measures and hand), if it was logged."""
    info = take_info(take)
    if info["piece"] is None:
        return None
    try:
        log = pc.load_log() if log is None else log
    except SystemExit:
        return None
    name = take_path(take).name
    return next((a for a in reversed(log.get(info["piece"], [])) if a.get("take") == name), None)


def list_takes(piece, log=None):
    """The recordings of a piece, newest first: [{"take", "mode", "time", "entry", "length"}]."""
    stem = piece.removesuffix("_ref")
    try:
        log = pc.load_log() if log is None else log
    except SystemExit:
        log = {}
    entries = {a.get("take"): a for a in log.get(piece, [])}
    out = []
    for p in RECORDINGS_DIR.glob(f"{glob_escape(stem)}_*.json"):
        info = take_info(p.stem)
        if info["piece"] != piece:
            continue  # another piece whose name starts the same way
        try:
            notes = json.loads(p.read_text()).get("notes", [])
        except (OSError, json.JSONDecodeError):
            continue
        if not notes:
            continue
        length = max(n["end"] for n in notes) - min(n["start"] for n in notes)
        out.append({"take": p.stem, **info, "entry": entries.get(p.stem), "length": length, "notes": len(notes)})
    out.sort(key=lambda t: t["time"], reverse=True)
    return out


def glob_escape(text):
    return re.sub(r"([\[\]*?])", r"[\1]", text)


def mid_controls(path):
    """[(seconds, control, value)] for the pedals in a take's .mid file, or None if there's no file."""
    try:
        mid = mido.MidiFile(path)
    except (OSError, ValueError, EOFError):
        return None
    t, out = 0.0, []
    for msg in mid:  # iterating a MidiFile gives the time in seconds
        t += msg.time
        if msg.type == "control_change" and msg.control in PEDALS:
            out.append((round(t, 4), msg.control, msg.value))
    return out


def load_take(take, with_hands=True):
    """{"name", "notes", "controls", "info", "entry"}. notes: [{pitch, start, end, velocity, hand}];
    controls: [(seconds, control, value)] for the pedals, exactly as you moved them."""
    base = take_path(take)
    try:
        data = json.loads(take_file(base, ".json").read_text())
    except FileNotFoundError:
        raise ExportError(f"Couldn't find the recording {base.name}.")
    except json.JSONDecodeError:
        raise ExportError(f"The recording {base.name} is damaged.")
    notes = [dict(n) for n in data.get("notes", [])]
    controls = mid_controls(take_file(base, ".mid"))
    if not controls:  # no .mid (or no pedal in it): the pedal as the .json saved it, down / up only
        controls = sorted([(d, 64, 127) for d, _ in data.get("pedal", [])] +
                          [(u, 64, 0) for _, u in data.get("pedal", [])])
    info, entry = take_info(base.name), log_entry(base.name)
    if with_hands:
        assign_hands(notes, info["piece"], entry)
    return {"name": base.name, "notes": notes, "controls": controls, "info": info, "entry": entry}


def assign_hands(notes, piece=None, entry=None):
    """Set n["hand"] on a recording's notes: from the music where the notes line up with it, otherwise
    like the nearest notes around it. Without the music: below middle C is the left hand."""
    if not notes:
        return notes
    if entry and entry.get("hand") in ("left", "right"):  # a one-hand attempt
        for n in notes:
            n["hand"] = entry["hand"]
        return notes
    ref = None
    if piece:
        try:
            spots = pc.parse_range(entry["range"]) if entry and entry.get("range") else None
            ref = pc.load_reference(piece, spots)
        except (SystemExit, Exception):
            ref = None
    for n in notes:
        n.pop("hand", None)
    if ref is not None:
        # Same order as the grading: chords low to high.
        rflat = [n for g in group_onsets(ref["notes"]) for n in g]
        tflat = [n for g in group_onsets(notes) for n in g]
        sm = SequenceMatcher(None, [n["pitch"] for n in rflat], [n["pitch"] for n in tflat], autojunk=False)
        for a, b, size in sm.get_matching_blocks():
            for k in range(size):
                tflat[b + k]["hand"] = rflat[a + k]["hand"]
    matched = sorted((n["start"], n["pitch"], n["hand"]) for n in notes if n.get("hand"))
    starts = [m[0] for m in matched]
    for n in notes:
        if n.get("hand"):
            continue
        lo, hi = bisect_right(starts, n["start"] - 1.0), bisect_right(starts, n["start"] + 1.0)
        near = {}
        for _, p, h in matched[lo:hi]:  # the hand playing closest to this key around this moment
            near[h] = min(near.get(h, 999), abs(p - n["pitch"]))
        n["hand"] = min(near, key=near.get) if near else ("left" if n["pitch"] < 60 else "right")
    return notes


# ================================================================ sound

def render_audio(notes, controls, start, rate=RATE, stop=None, progress=None):
    """Your playing through the SoundFont piano, from `start` (seconds, in the take's time) until the sound
    has died away. Returns float32 samples, shape (n, 2), peaking just below full scale."""
    mod, font = mv.synth_module(), mv.soundfont_file()
    if mod is None or font is None or mod.__name__ != "fluidsynth":
        raise ExportError("Exporting the sound needs the app's piano sound (FluidSynth and a SoundFont). "
                          "See Help > Problems & questions > Better piano sound.")
    # A low gain so even loud, pedalled chords don't clip; the result is scaled up at the end.
    synth = mod.Synth(gain=0.3, samplerate=float(rate))
    try:
        sfid = synth.sfload(str(font))
        synth.program_select(0, sfid, 0, 0)
        cc = getattr(synth, "cc", None) or synth.control_change
        cc(0, 7, 127)   # like the app's live playback: channel volume and expression all the way up
        cc(0, 11, 127)
        events = []  # (time, order, kind, a, b): at the same moment release, pedal, then press
        for n in notes:
            events.append((n["start"], 2, "on", n["pitch"], max(1, min(127, int(n.get("velocity", 72))))))
            events.append((max(n["end"], n["start"] + 0.02), 0, "off", n["pitch"], 0))
        before = {}
        for t, control, value in controls:
            if t < start:
                before[control] = value  # where each pedal was when the sound starts
            else:
                events.append((t, 1, "cc", control, value))
        events += [(start, 1, "cc", c, v) for c, v in before.items()]
        events.sort(key=lambda e: (e[0], e[1]))
        chunks, pos, held = [], 0, {}
        total = max(1, len(events))
        for k, (t, _, kind, a, b) in enumerate(events):
            target = max(0, round((t - start) * rate))
            if target > pos:
                chunks.append(synth.get_samples(target - pos))
                pos = target
            if kind == "on":
                if held.get(a):
                    synth.noteoff(0, a)  # struck again while still down
                synth.noteon(0, a, b)
                held[a] = held.get(a, 0) + 1
            elif kind == "off":
                if held.get(a):
                    held[a] -= 1
                    if not held[a]:
                        synth.noteoff(0, a)
            else:
                cc(0, a, b)
            if k % 500 == 0:
                if stop is not None and stop.is_set():
                    raise Cancelled
                if progress:
                    progress(k / total)
        # Let it ring out (pedal still down at the end too), up to 6 seconds, then fade.
        quiet, step = 0, rate // 4
        for i in range(24):
            block = synth.get_samples(step)
            chunks.append(block)
            if np.abs(block).max() < 8:  # about -72 dB
                quiet += 1
                if quiet >= 2:
                    break
            else:
                quiet = 0
    finally:
        synth.delete()
    audio = np.concatenate(chunks).astype(np.float32).reshape(-1, 2) / 32768.0
    fade = min(len(audio), rate // 2)
    audio[-fade:] *= np.linspace(1.0, 0.0, fade, dtype=np.float32)[:, None]
    peak = float(np.abs(audio).max()) if len(audio) else 0.0
    if peak > 0:
        # Up to just below full scale. Soft playing stays soft-sounding (its loud notes set the level), and a
        # nearly silent take isn't blown up to full volume.
        audio *= min(0.89 / peak, 12.0)
    return audio


def write_wav(path, audio, rate=RATE):
    data = (np.clip(audio, -1.0, 1.0) * 32767).astype("<i2")
    with wave.open(str(path), "wb") as w:
        w.setnchannels(2)
        w.setsampwidth(2)
        w.setframerate(rate)
        w.writeframes(data.tobytes())


def _pyav():
    try:
        import av
        return av
    except ImportError:
        raise ExportError("Saving .mp4 and .mp3 files needs PyAV. In a terminal run:  pip install av\n"
                          "(Or save as .wav, which needs nothing extra.)")


class _AudioWriter:
    """Feeds samples to an audio stream in the encoder's frame size."""

    def __init__(self, container, stream, audio, rate):
        self.av, self.out, self.stream, self.rate = _pyav(), container, stream, rate
        self.planar = np.ascontiguousarray(audio.T, dtype=np.float32)
        self.pos, self.size = 0, 1152 if stream.codec_context.name in ("mp3", "libmp3lame") else 1024

    def write_until(self, end):
        n = self.planar.shape[1]
        end = min(end, n)
        while self.pos < end and (self.pos + self.size <= end or end == n):
            chunk = self.planar[:, self.pos:self.pos + self.size]
            if chunk.shape[1] < self.size:  # the last frame: pad with silence
                chunk = np.pad(chunk, ((0, 0), (0, self.size - chunk.shape[1])))
            frame = self.av.AudioFrame.from_ndarray(np.ascontiguousarray(chunk), format="fltp", layout="stereo")
            frame.sample_rate = self.rate
            frame.pts = self.pos
            for packet in self.stream.encode(frame):
                self.out.mux(packet)
            self.pos += self.size

    def flush(self):
        self.write_until(self.planar.shape[1])
        for packet in self.stream.encode(None):
            self.out.mux(packet)


def write_mp3(path, audio, rate=RATE, stop=None, progress=None):
    av = _pyav()
    with av.open(str(path), "w", format="mp3") as out:
        stream = out.add_stream("libmp3lame", rate=rate, layout="stereo")
        stream.codec_context.bit_rate = 256000
        writer = _AudioWriter(out, stream, audio, rate)
        n = len(audio)
        step = rate * 10
        for end in range(step, n + step, step):
            if stop is not None and stop.is_set():
                raise Cancelled
            writer.write_until(min(end, n))
            if progress:
                progress(min(end, n) / max(1, n))
        writer.flush()


# ================================================================ video

def rgb(color):
    return tuple(int(color[i:i + 2], 16) for i in (1, 3, 5))


def key_range(notes):
    """Keys to show: whole octaves (C to C) around the notes, at least 4 octaves; the full 88 for big pieces."""
    if not notes:
        return 48, 96
    lo, hi = min(n["pitch"] for n in notes) - 2, max(n["pitch"] for n in notes) + 2
    lo, hi = lo - lo % 12, hi + (12 - hi % 12) % 12
    while hi - lo < 48:
        if (lo + hi) / 2 > 66 and lo - 12 >= 21:
            lo -= 12
        else:
            hi += 12
    if hi - lo >= 72 or lo < 21 or hi > 108:
        return 21, 108
    return lo, hi


def key_spans(low, high, width):
    """{key: (left x, right x, is white)}, like the app's keyboard."""
    whites = [p for p in range(low, high + 1) if p % 12 in mv.WHITE]
    ww = width / len(whites)
    out = {p: (i * ww, (i + 1) * ww, True) for i, p in enumerate(whites)}
    bw = ww * 0.6
    for p in range(low, high + 1):
        if p % 12 not in mv.WHITE and p - 1 in out:
            xc = out[p - 1][1]
            out[p] = (xc - bw / 2, xc + bw / 2, False)
    return out, ww


def font(size, bold=False):
    from PIL import ImageFont
    for name in (("seguisb.ttf", "segoeuib.ttf") if bold else ("segoeui.ttf",)):
        try:
            return ImageFont.truetype(str(FONT_DIR / name), size)
        except OSError:
            continue
    return ImageFont.load_default(size=size)


class FallingVideo:
    """Draws the frames of a falling-notes video: notes drop onto a piano keyboard and reach it as they're
    played. A note's height is how long you held it; its brightness is how hard you played it, and keys you
    hit harder flash brighter. Right hand blue, left hand purple, like the app."""

    def __init__(self, notes, controls, size=VIDEO_SIZE, seconds=3.0, title="", subtitle="", start=0.0):
        from PIL import Image, ImageDraw
        self.Image, self.ImageDraw = Image, ImageDraw
        self.W, self.H = W, H = size
        self.kb_h = round(H * 0.18)
        self.hit = H - self.kb_h
        self.pps = self.hit / seconds
        self.seconds, self.start = seconds, start
        self.low, self.high = key_range(notes)
        self.spans, self.ww = key_spans(self.low, self.high, W)
        self.strip = max(3, round(self.kb_h * 0.035))
        self.black_h = round(self.kb_h * 0.62)
        self.notes = sorted((n for n in notes if self.low <= n["pitch"] <= self.high),
                            key=lambda n: (n["start"], n["pitch"]))
        self.starts = [n["start"] for n in self.notes]
        self.looks = [self._look(n) for n in self.notes]
        self.pedal = [(t, v) for t, c, v in controls if c == 64]
        self.pedal_t = [t for t, _ in self.pedal]
        self.soft = [(t, v) for t, c, v in controls if c == 67]
        self.soft_t = [t for t, _ in self.soft]
        self.active, self.next_i = [], 0
        self.small = font(max(11, round(H * 0.022)))
        self.glows = {}
        self._background()
        self._title(title, subtitle)

    # ---------------------------------------------------------------- prepared once
    def _look(self, n):
        x0, x1, white = self.spans[n["pitch"]]
        hand = n.get("hand") or mv.hand_of(n)
        base = mv.hand_color(hand)
        fill = mv.velocity_shade(base, n.get("velocity", 72))  # how hard you played: louder is brighter
        if not white:
            fill = mv.mix(fill, "#000000", 0.18)
        return {"x0": x0 + 1, "x1": x1 - 1, "white": white, "hand": hand, "fill": rgb(fill),
                "edge": rgb(mv.mix(fill, "#ffffff", 0.35)), "lit": rgb(mv.mix(fill, "#ffffff", 0.45)),
                "key": rgb(mv.mix(base, "#ffffff", 0.25) if white else mv.mix(base, "#000000", 0.05)),
                "velocity": n.get("velocity", 72)}

    def _background(self):
        Image, ImageDraw = self.Image, self.ImageDraw
        W, H, hit = self.W, self.H, self.hit
        img = Image.new("RGB", (W, H), rgb(mv.FALL_BG))
        d = ImageDraw.Draw(img)
        for p, (x0, x1, white) in self.spans.items():
            if not white:
                d.rectangle((round(x0), 0, round(x1) - 1, hit), fill=rgb(mv.FALL_LANE))
            elif p % 12 in (0, 5):  # C and F lines, like the app
                d.line((round(x0), 0, round(x0), hit), fill=rgb(mv.FALL_OCTAVE if p % 12 == 0 else mv.FALL_BAR),
                       width=1)
        # the keyboard
        d.rectangle((0, hit, W, H), fill=(26, 29, 35))
        for p, (x0, x1, white) in self.spans.items():
            if white:
                self._white_key(d, x0, x1, (247, 247, 244))
        self.black = Image.new("RGBA", (W, self.kb_h), (0, 0, 0, 0))
        bd = ImageDraw.Draw(self.black)
        for p, (x0, x1, white) in self.spans.items():
            if not white:
                self._black_key(bd, x0, x1, (35, 39, 47), 0)
        img.paste(self.black, (0, hit), self.black)
        d.rectangle((0, hit, W, hit + self.strip - 1), fill=rgb("#5b5146"))   # the felt strip, as in the app
        d.line((0, hit - 1, W, hit - 1), fill=rgb(mv.FALL_HIT), width=2)
        self.base = img

    def _white_key(self, d, x0, x1, color, top=None):
        top = self.hit + self.strip if top is None else top
        d.rounded_rectangle((round(x0), top, round(x1) - 1, self.H - 2), radius=max(2, round(self.ww * 0.12)),
                            fill=color, outline=(168, 162, 150))

    def _black_key(self, d, x0, x1, color, top):
        y1 = top + self.black_h
        d.rounded_rectangle((round(x0), top - 4, round(x1) - 1, y1), radius=max(2, round(self.ww * 0.1)), fill=color)
        bevel = tuple(min(255, c + 28) for c in color)
        d.rectangle((round(x0) + 2, y1 - max(3, round(self.kb_h * 0.04)), round(x1) - 3, y1 - 2), fill=bevel)

    def _title(self, title, subtitle):
        Image, ImageDraw = self.Image, self.ImageDraw
        self.title = None
        if not title:
            return
        big, small = font(round(self.H * 0.05), bold=True), font(round(self.H * 0.028))
        pad = round(self.H * 0.04)
        layer = Image.new("RGBA", (self.W, round(self.H * 0.2)), (0, 0, 0, 0))
        d = ImageDraw.Draw(layer)
        d.text((pad, pad), title, font=big, fill=(255, 255, 255, 255))
        if subtitle:
            y = pad + big.getbbox(title)[3] + round(self.H * 0.012)
            d.text((pad, y), subtitle, font=small, fill=rgb(mv.FALL_TEXT) + (255,))
        self.title = (layer.convert("RGB"), layer.getchannel("A"))
        self.title_fades = {}

    def _glow(self, hand, level):
        """A soft light rising from a key that's just been hit (brighter the harder it was hit)."""
        key = (hand, level)
        if key not in self.glows:
            Image = self.Image
            w, h = max(8, round(self.ww * 3.2)), max(8, round(self.hit * 0.16))
            xs = (np.arange(w) - (w - 1) / 2) / (w / 2)
            ys = (h - 1 - np.arange(h)) / h
            alpha = np.exp(-(xs[None, :] ** 2) * 4.5 - (ys[:, None] ** 2) * 5.0) * (level / 8) * 200
            mask = Image.fromarray(alpha.clip(0, 255).astype(np.uint8), "L")
            color = Image.new("RGB", (w, h), rgb(mv.mix(mv.hand_color(hand), "#ffffff", 0.55)))
            self.glows[key] = (color, mask)
        return self.glows[key]

    # ---------------------------------------------------------------- every frame
    def _visible(self, t):
        end = t + self.seconds + 0.05
        while self.next_i < len(self.notes) and self.notes[self.next_i]["start"] < end:
            self.active.append(self.next_i)
            self.next_i += 1
        self.active = [i for i in self.active if self.notes[i]["end"] > t - 0.01]
        return self.active

    def _value(self, times, pairs, t):
        i = bisect_right(times, t) - 1
        return pairs[i][1] if i >= 0 else 0

    def frame(self, t):
        img = self.base.copy()
        d = self.ImageDraw.Draw(img)
        hit, pps = self.hit, self.pps
        sounding = []
        visible = self._visible(t)
        for pass_white in (True, False):  # black-key notes on top
            for i in visible:
                look = self.looks[i]
                if look["white"] != pass_white:
                    continue
                n = self.notes[i]
                y1 = hit - 1 - (n["start"] - t) * pps
                y0 = hit - 1 - (n["end"] - t) * pps
                if y1 <= 0 or y0 >= hit - 1:
                    if n["start"] <= t < n["end"]:
                        sounding.append(i)
                    continue
                y1 = min(y1, hit - 2)
                y0 = max(y0, -6)
                if y1 - y0 < 4:
                    y0 = y1 - 4
                on = n["start"] <= t < n["end"]
                if on:
                    sounding.append(i)
                r = max(1, min(round(self.ww * 0.18), (y1 - y0) / 2))
                d.rounded_rectangle((look["x0"], y0, look["x1"], y1), radius=r,
                                    fill=look["lit"] if on else look["fill"], outline=look["edge"])
        if sounding:
            top = hit + self.strip
            whites = [i for i in sounding if self.looks[i]["white"]]
            for i in whites:
                look = self.looks[i]
                self._white_key(d, look["x0"] - 1, look["x1"] + 1, look["key"], top)
            if whites:
                img.paste(self.black, (0, hit), self.black)
            for i in sounding:
                look = self.looks[i]
                if not look["white"]:
                    self._black_key(d, look["x0"] - 1, look["x1"] + 1, look["key"], top)
            if whites:
                d.rectangle((0, hit, self.W, hit + self.strip - 1), fill=rgb("#5b5146"))
            for i in sounding:  # the light where the note meets the keys
                look, n = self.looks[i], self.notes[i]
                flash = max(0.0, 1.0 - (t - n["start"]) / 0.3)
                level = round(8 * (look["velocity"] / 127) * (0.45 + 0.55 * flash))
                if level <= 0:
                    continue
                color, mask = self._glow(look["hand"], min(8, level))
                xc = (look["x0"] + look["x1"]) / 2
                img.paste(color, (round(xc - mask.width / 2), hit - mask.height), mask)
        self._overlays(img, d, t)
        return img

    def _overlays(self, img, d, t):
        # Pedals, top right: how far down (a pianist's half pedal shows as a half bar).
        bars = []
        if self.pedal:
            bars.append(("Pedal", self._value(self.pedal_t, self.pedal, t)))
        if self.soft and any(v >= 64 for _, v in self.soft):
            bars.append(("Soft pedal", self._value(self.soft_t, self.soft, t)))
        pad, bw, bh = round(self.H * 0.035), round(self.W * 0.09), max(4, round(self.H * 0.008))
        y = pad
        for label, value in bars:
            x1 = self.W - pad
            x0 = x1 - bw
            down = value >= 64
            tw = d.textlength(label, font=self.small)
            d.text((x0 - tw - 10, y - 2), label, font=self.small, fill=rgb(mv.FALL_HIT if down else mv.FALL_TEXT))
            cy = y + self.small.size // 2
            d.rounded_rectangle((x0, cy - bh // 2, x1, cy + bh // 2), radius=bh // 2, fill=rgb(mv.FALL_DIM))
            if value > 0:
                d.rounded_rectangle((x0, cy - bh // 2, x0 + max(bh, round(bw * value / 127)), cy + bh // 2),
                                    radius=bh // 2, fill=rgb(mv.FALL_HIT if down else mv.FALL_TEXT))
            y += self.small.size + round(self.H * 0.02)
        # The title for the first few seconds, then it fades away.
        if self.title:
            age = t - self.start
            a = 1.0 if age < 3.5 else max(0.0, 1.0 - (age - 3.5))
            if a > 0:
                color, mask = self.title
                if a < 1.0:
                    level = round(a * 20)
                    if level not in self.title_fades:
                        self.title_fades[level] = mask.point(lambda v, f=level / 20: round(v * f))
                    mask = self.title_fades[level]
                img.paste(color, (0, 0), mask)


def write_video(path, painter, audio, start, rate=RATE, fps=FPS, stop=None, progress=None):
    av = _pyav()
    frames = max(1, math.ceil(len(audio) / rate * fps))
    with av.open(str(path), "w", options={"movflags": "+faststart"}) as out:
        video = out.add_stream("libx264", rate=fps, options={"crf": "19", "preset": "veryfast"})
        ctx = video.codec_context
        ctx.width, ctx.height, ctx.pix_fmt = painter.W, painter.H, "yuv420p"
        sound = out.add_stream("aac", rate=rate, layout="stereo")
        sound.codec_context.bit_rate = 192000
        writer = _AudioWriter(out, sound, audio, rate)
        for i in range(frames):
            if stop is not None and stop.is_set():
                raise Cancelled
            img = painter.frame(start + i / fps)
            frame = av.VideoFrame.from_ndarray(np.asarray(img), format="rgb24")
            frame.pts = i
            for packet in video.encode(frame):
                out.mux(packet)
            writer.write_until(round((i + 1) / fps * rate))
            if progress and i % 15 == 0:
                progress(i / frames)
        for packet in video.encode(None):
            out.mux(packet)
        writer.flush()


# ================================================================ export

def pretty(piece):
    words = (piece or "").removesuffix("_ref").replace("_", " ").split()
    return " ".join(w[:1].upper() + w[1:] if w.islower() else w for w in words)


def subtitle_for(info, entry):
    parts = []
    if info.get("time"):
        t = info["time"]
        parts.append(f"{t.day} {t:%B %Y}")
    if entry and entry.get("range"):
        lo, hi = pc.parse_range(entry["range"])
        parts.append(f"measures {lo}-{hi}" if lo != hi else f"measure {lo}")
    if entry and entry.get("bpm"):
        parts.append(f"{entry['bpm']} BPM")
    return "  \u00b7  ".join(parts)


def export(take, path, progress=None, stop=None, title=None, size=VIDEO_SIZE, fps=FPS):
    """Save a take as .mp4 (falling notes video), .mp3, .wav or .mid. progress(fraction, text) is called
    along the way; setting `stop` cancels (raises Cancelled, and no file is left behind)."""
    path = Path(path)
    ext = path.suffix.lower()
    if ext not in dict(FORMATS):
        raise ExportError(f"Can't save as '{ext or path.name}'. Choose .mp4, .mp3, .wav or .mid.")
    say = progress or (lambda f, text: None)
    base = take_path(take)
    if ext == ".mid":
        if take_file(base, ".mid").exists():
            shutil.copyfile(take_file(base, ".mid"), path)
            return path
        raise ExportError("This recording has no MIDI file.")
    say(0.0, "Loading your recording...")
    rec = load_take(base, with_hands=ext == ".mp4")
    notes = rec["notes"]
    if not notes:
        raise ExportError("This recording has no notes.")
    first = min(n["start"] for n in notes)
    lead = VIDEO_LEAD if ext == ".mp4" else AUDIO_LEAD
    start = first - lead
    share = 0.12 if ext == ".mp4" else 0.6  # of the progress bar
    say(0.02, "Playing it on the piano...")
    audio = render_audio(notes, rec["controls"], start, stop=stop,
                         progress=lambda f: say(0.02 + f * (share - 0.02), "Playing it on the piano..."))
    tmp = path.with_name(path.stem + ".part" + path.suffix)
    try:
        if ext == ".wav":
            say(share, "Saving...")
            write_wav(tmp, audio)
        elif ext == ".mp3":
            write_mp3(tmp, audio, stop=stop, progress=lambda f: say(share + f * (1 - share), "Saving the MP3..."))
        else:
            info, entry = rec["info"], rec["entry"]
            painter = FallingVideo(notes, rec["controls"], size=size, start=start,
                                   title=title if title is not None else pretty(info.get("piece")),
                                   subtitle=subtitle_for(info, entry))
            write_video(tmp, painter, audio, start, fps=fps, stop=stop,
                        progress=lambda f: say(share + f * (1 - share), "Making the video..."))
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)
    say(1.0, "Done")
    return path


def main():
    ap = argparse.ArgumentParser(description="Export a recording as a falling-notes video, audio or MIDI.")
    ap.add_argument("take", help="the take's name (as in the recordings folder) or its .json / .mid file")
    ap.add_argument("output", help="file to write: .mp4, .mp3, .wav or .mid")
    ap.add_argument("--size", default=f"{VIDEO_SIZE[0]}x{VIDEO_SIZE[1]}", help="video size, e.g. 1920x1080")
    ap.add_argument("--fps", type=int, default=FPS)
    args = ap.parse_args()
    w, _, h = args.size.partition("x")
    last = [-1]

    def progress(f, text):
        pct = int(f * 100)
        if pct != last[0] and pct % 5 == 0:
            last[0] = pct
            print(f"  {pct:3d}%  {text}", flush=True)

    try:
        path = export(args.take, args.output, progress, size=(int(w), int(h)), fps=args.fps)
    except ExportError as e:
        sys.exit(str(e))
    print(f"Saved {path}")


if __name__ == "__main__":
    main()
