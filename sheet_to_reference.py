"""
Convert sheet music into a reference recording for analyze_recordings.py and practice_coach.py.

Usage:
    python sheet_to_reference.py song.musicxml                  # whole piece, both hands
    python sheet_to_reference.py song.mxl --name song_ref       # choose the output name
    python sheet_to_reference.py song.mxl --hand right          # right hand only (top staff)
    python sheet_to_reference.py song.mxl --measures 1-8        # just a section to practice
    python sheet_to_reference.py song.mxl --bpm 80              # ignore the printed tempo
    python sheet_to_reference.py song.mxl --repeats             # play repeats / D.C. as written
    python sheet_to_reference.py song.pdf                       # PDF or image (needs Audiveris)

Then practice with the coach (metronome + feedback per measure):
    python practice_coach.py practice song_ref

Supported input: MusicXML (.musicxml, .xml, .mxl), MIDI (.mid), ABC (.abc), and
PDF/PNG/JPG through Audiveris (free optical music recognition, https://audiveris.github.io).
Getting MusicXML: export it from MuseScore (File > Export > MusicXML), or download it from
musescore.com / IMSLP. MuseScore can also import PDFs.

Output goes to ./recordings/ as <name>.json (same format as a real recording, plus the measure,
beat and hand of every note) and <name>.mid (open it to hear what the reference sounds like).

Requires: pip install music21
"""

import argparse
import json
import re
import shutil
import subprocess
import xml.etree.ElementTree as ET
import zipfile
from bisect import bisect_left, bisect_right, insort
from collections import Counter, defaultdict
from pathlib import Path

import mido

try:
    from music21 import chord, clef, converter, dynamics, key, meter, note, pitch, stream, tempo
except ImportError:
    raise SystemExit("This script needs music21. Install it with:  pip install music21")

PROJECT_DIR = Path(__file__).parent
RECORDINGS_DIR = PROJECT_DIR / "recordings"
OMR_DIR = PROJECT_DIR / "sheet_music" / "omr_output"
NOTE_NAMES = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"]
IMAGE_TYPES = {".pdf", ".png", ".jpg", ".jpeg", ".tif", ".tiff"}
DEFAULT_BPM = 100

# MIDI velocities for printed dynamics: the same ones MuseScore plays, so pieces sound like they do
# there. Score dynamics are only a guide to how hard a pianist plays, so treat comparisons as approximate.
DYNAMIC_VELOCITY = {"pppp": 8, "ppp": 16, "pp": 33, "p": 49, "mp": 64, "mf": 80, "f": 96, "ff": 112,
                    "fff": 126, "ffff": 127, "n": 8}
DEFAULT_VELOCITY = 80              # before the first dynamic (mf)
HIT_BOOST = {"sf": 24, "sfz": 24, "fz": 24, "rf": 16, "rfz": 16, "sffz": 36, "sfp": 24, "sfpp": 24, "sfzp": 24,
             "fzp": 24}            # one loud note, then back to the level before
HIT_AFTER = {"fp": "p", "sfp": "p", "sfpp": "pp", "sfzp": "p", "fzp": "p"}  # loud note, then this level
ACCENT_BOOST = {"Accent": 14, "StrongAccent": 22}            # how much louder an accented note is
GATE = {"Staccato": 0.5, "Staccatissimo": 0.3, "Spiccato": 0.4}  # share of the written length that sounds
ROLL_SECONDS = 0.035               # gap between the notes of a rolled (arpeggiated) chord
FERMATA_HOLD = 0.75                # a fermata note lasts this much longer (when the file has no playback tempo)
RAMP_STEP = 20                     # how much a hairpin or 'cresc.' changes the loudness with no dynamic after it
MATCH_WINDOW = 0.3                 # quarter notes: how far a MIDI note may be from the written one
MATCH_NEEDED = 0.8                 # share of notes that must match to trust a MIDI file
CRESC_WORDS = re.compile(r"\b(cresc|cres|crescendo)\b", re.I)
DIM_WORDS = re.compile(r"\b(dim|dimin|diminuendo|decresc|decrescendo|smorz|smorzando|morendo|calando|perdendosi)\b",
                       re.I)
PEDAL_ON = re.compile(r"\b(sempre|con|col|colla)\s+(il\s+)?(mezzo\s+)?ped", re.I)
PEDAL_OFF = re.compile(r"\bsenza\s+(il\s+)?ped|\bsecco\b", re.I)
LETTERS = "CDEFGAB"
DRAWN = {"dynamic", "text", "wedge", "pedal", "slur"}  # markings shown on the sheet music
ARTICULATIONS = {"Staccato": "staccato", "Staccatissimo": "staccato", "Accent": "accent", "Tenuto": "tenuto",
                 "StrongAccent": "marcato", "Fermata": "fermata", "Trill": "trill", "ArpeggioMark": "arpeggio"}


def note_name(midi_note):
    return f"{NOTE_NAMES[midi_note % 12]}{midi_note // 12 - 1}"


def spelled(p):
    """The note as written, e.g. 'Bb4' or 'F#5' (note_name would call Bb4 'A#4')."""
    alter = int(round(p.alter)) if p.accidental is not None else 0
    return f"{p.step}{'#' * alter if alter > 0 else 'b' * -alter}{p.implicitOctave}"


# ---------------------------------------------------------------- PDF / image -> MusicXML

def find_audiveris():
    found = shutil.which("Audiveris") or shutil.which("audiveris")
    if found:
        return found
    for base in (Path("C:/Program Files/Audiveris"), Path("C:/Program Files (x86)/Audiveris")):
        for exe in (base / "Audiveris.exe", base / "bin" / "Audiveris.bat"):
            if exe.exists():
                return str(exe)
    return None


def run_omr(image_path):
    """Use Audiveris to turn a PDF/image of sheet music into MusicXML. Returns the .mxl path."""
    exe = find_audiveris()
    if not exe:
        raise SystemExit(
            "Reading a PDF or image needs Audiveris (free): https://audiveris.github.io\n"
            "Install it, or open the PDF in MuseScore and export it as MusicXML, then run this\n"
            "script on the .musicxml file."
        )
    OMR_DIR.mkdir(parents=True, exist_ok=True)
    print("Reading the sheet music with Audiveris (this can take a minute)...")
    subprocess.run([exe, "-batch", "-export", "-output", str(OMR_DIR), str(image_path)], check=True)
    results = sorted(OMR_DIR.rglob(f"{image_path.stem}*.mxl"), key=lambda p: p.stat().st_mtime)
    if not results:
        raise SystemExit(f"Audiveris didn't produce any MusicXML. Check its output in {OMR_DIR}")
    print(f"Recognized music saved to {results[-1]}")
    print("Note: OMR makes mistakes. If the reference looks wrong, fix the score in MuseScore.\n")
    return results[-1]


# ---------------------------------------------------------------- score -> notes

def prepare(score, repeats):
    if repeats:
        try:
            score = score.expandRepeats()
        except Exception as e:  # music21 can't expand some unusual repeat structures
            print(f"Couldn't expand repeats ({e}); using the music as written.")
    return score.stripTies()  # a tied note is one key press, so merge ties into one long note


def read_xml(path):
    """The MusicXML text of a .musicxml/.xml or compressed .mxl file, or None for other formats."""
    suffix = path.suffix.lower()
    if suffix in (".musicxml", ".xml"):
        return path.read_bytes()
    if suffix != ".mxl":
        return None
    with zipfile.ZipFile(path) as z:
        root = ET.fromstring(z.read("META-INF/container.xml"))
        files = [el.get("full-path") for el in root.iter() if el.tag.endswith("rootfile")]
        return z.read(files[0] if files else next(n for n in z.namelist() if not n.startswith("META-INF")))


def xml_root(path):
    try:
        data = read_xml(path)
        return None if data is None else ET.fromstring(data)
    except (OSError, ET.ParseError, zipfile.BadZipFile, KeyError, StopIteration):
        return None


def walk_xml(root):
    """Yield (part_index, measure_index, measure_number, offset_in_quarters, element) for every
    <direction> and <sound> in the MusicXML, with its position inside its measure."""
    for pi, part in enumerate(root.iter("part")):
        divisions = 1.0
        for mi, measure in enumerate(part.iter("measure")):
            pos = 0.0  # in divisions
            for el in measure:
                if el.tag == "attributes" and el.findtext("divisions"):
                    divisions = float(el.findtext("divisions"))
                elif el.tag == "note":
                    if el.find("chord") is None and el.find("grace") is None:
                        pos += float(el.findtext("duration") or 0)
                elif el.tag == "backup":
                    pos -= float(el.findtext("duration") or 0)
                elif el.tag == "forward":
                    pos += float(el.findtext("duration") or 0)
                elif el.tag in ("direction", "sound"):
                    try:
                        shift = float(el.findtext("offset") or 0) if el.tag == "direction" else 0.0
                    except ValueError:
                        shift = 0.0
                    yield pi, mi, measure.get("number"), round(max(0.0, pos + shift) / divisions, 4), el


def sound_tempos(path):
    """Playback tempos (<sound tempo="..."/>) as [(measure_index, measure_number, offset_in_quarters, bpm)].

    Notation apps (MuseScore, Musicnotes, ...) store the tempo they actually play here, including
    the hidden speed-ups and slow-downs. music21 ignores them, so read them straight from the XML.
    """
    root = xml_root(path)
    if root is None:
        return []
    found = set()
    for _, mi, num, off, el in walk_xml(root):
        for snd in [el] if el.tag == "sound" else el.findall("sound"):
            try:
                bpm = float(snd.get("tempo") or 0)
            except ValueError:
                continue
            if bpm > 0:
                found.add((mi, num or "", off, bpm))
    # The same change is often written on both staves; keep one per moment.
    return sorted({(i, off): (i, num, off, bpm) for i, num, off, bpm in sorted(found)}.values())


NOTE_SYMBOLS = {"whole": "\U0001D15D", "half": "\U0001D15E", "quarter": "♩", "eighth": "♪"}


def clean_text(text):
    """Text as it should show on the music, or "" to skip it: hidden tempo numbers ('152') are
    skipped, and symbols from music fonts that won't display are swapped for words or dropped."""
    text = text.replace("", "Ped.").replace("", "*")
    text = " ".join("".join(ch for ch in text if not 0xE000 <= ord(ch) <= 0xF8FF).split())
    return "" if re.fullmatch(r"[\d.\s]*", text) else text


SMUFL_DYNAMICS = {"Piano": "p", "Mezzo": "m", "Forte": "f", "Rinforzando": "r", "Sforzando": "s", "Z": "z",
                  "Niente": "n", "Sforzato": "sfz", "Forzando": "fz", "FortePiano": "fp", "SforzandoPiano": "sfp",
                  "SforzandoPianissimo": "sfpp", "Rinforzando1": "rf", "Rinforzando2": "rfz", "SforzatoFF": "sffz",
                  "SforzatoPiano": "sfzp", "Pianissimo": "pp", "Fortissimo": "ff"}


def norm_dynamic(text):
    """'<sym>dynamicPiano</sym><sym>dynamicPiano</sym>' (old MuseScore files) -> 'pp'; 'MF' -> 'mf'."""
    def sym(match):
        name = match.group(1)
        if name in SMUFL_DYNAMICS:
            return SMUFL_DYNAMICS[name]
        return name.lower() if re.fullmatch(r"[PFMSZRN]+", name) else ""
    text = re.sub(r"<sym>dynamic(\w+)</sym>", sym, text)
    return re.sub(r"<[^>]+>", "", text).strip()


def staff_numbers(root):
    """Where each XML staff ends up in music21's list of parts: {(part_index, staff): index}."""
    out, k = {}, 0
    for pi, part in enumerate(root.iter("part")):
        staves = next((int(s.text) for s in part.iter("staves") if (s.text or "").isdigit()), 1)
        for st in range(1, staves + 1):
            out[(pi, st)] = k
            k += 1
    return out


def xml_markings(path):
    """Dynamics, hairpins, text, tempo words and pedal marks from a MusicXML file, plus the
    loudness the file asks for (<sound dynamics="..."/>, "level" entries, not drawn).

    Positions are (measure_index, measure_number, offset); spans also get an "end" position.
    Each entry knows its staff ("staff_index", counted from the top) so it can get the right hand.
    """
    root = xml_root(path)
    if root is None:
        return []
    numbers = staff_numbers(root)
    out, wedges, pedals = [], {}, {}
    for pi, mi, num, off, el in walk_xml(root):
        staff_text = el.findtext("staff") or "1"
        staff = int(staff_text) if staff_text.isdigit() else 1
        here = {"at": (mi, num, off), "staff_index": numbers.get((pi, staff), pi), "place": el.get("placement")}
        # Playback loudness, even from hidden directions: a percentage of forte (velocity 90).
        for snd in [el] if el.tag == "sound" else el.findall("sound"):
            try:
                level = float(snd.get("dynamics") or 0)
            except ValueError:
                level = 0
            if level > 0:
                out.append({**here, "type": "level", "velocity": max(1, min(127, round(level * 0.9)))})
        if el.tag != "direction" or el.get("print-object") == "no":
            continue
        words, bold = [], False
        for dt in el.findall("direction-type"):
            for ch in dt:
                if ch.get("print-object") == "no":
                    continue
                if ch.tag == "dynamics":
                    text = norm_dynamic("".join((d.text or "") if d.tag == "other-dynamics" else d.tag for d in ch))
                    if text:
                        out.append({**here, "type": "dynamic", "text": text})
                elif ch.tag == "words":
                    words.append(ch.text or "")
                    bold = bold or ch.get("font-weight") == "bold"
                elif ch.tag == "metronome":
                    unit, minute = ch.findtext("beat-unit"), ch.findtext("per-minute")
                    if unit in NOTE_SYMBOLS and minute:
                        dots = "." * len(ch.findall("beat-unit-dot"))
                        out.append({**here, "type": "text", "text": f"{NOTE_SYMBOLS[unit]}{dots} = {minute}",
                                    "style": "tempo", "place": "above"})
                elif ch.tag == "wedge":
                    key_ = (pi, ch.get("number") or "1")
                    kind = ch.get("type")
                    if kind in ("crescendo", "diminuendo"):
                        wedges[key_] = {**here, "type": "wedge", "wedge": "cresc" if kind == "crescendo" else "dim"}
                    elif kind == "stop" and key_ in wedges:
                        out.append({**wedges.pop(key_), "end": (mi, num, off)})
                elif ch.tag == "pedal":
                    kind = ch.get("type")
                    if kind in ("stop", "change") and pi in pedals:
                        out.append({**pedals.pop(pi), "end": (mi, num, off)})
                    if kind in ("start", "change"):
                        pedals[pi] = {**here, "type": "pedal", "line": ch.get("line") == "yes"}
        text = clean_text("".join(words))
        if text:
            out.append({**here, "type": "text", "text": text, "style": "tempo" if bold else "expr"})
    return out


def place_markings(found, measures, by_index):
    """Turn XML positions into beats (quarter notes from the start), using the music21 measures
    [(number_text, offset)]. With repeats played, a marking appears every time its measure does."""
    occurrences = defaultdict(list)
    for number, offset in measures:
        occurrences[number].append(offset)

    def starts(pos):
        mi, num, _ = pos
        if by_index:
            return [measures[mi][1]] if mi < len(measures) else []
        return occurrences.get(num or "", [])

    out = []
    for f in found:
        for s0 in starts(f["at"]):
            beat = s0 + f["at"][2]
            rec = {k: v for k, v in f.items() if k not in ("at", "end")}
            rec["beat"] = beat
            if "end" in f:
                ends = [e + f["end"][2] for e in starts(f["end"])]
                later = [e for e in ends if e >= beat]
                if not later:
                    continue
                rec["end"] = min(later)
            out.append(rec)
    return out


# ---------------------------------------------------------------- tempo

def tempo_from_sound(tempos, measures, by_index):
    """The file's playback tempos as a tempo map [(beat, seconds_per_quarter)]. With repeats played,
    a tempo change happens every time its measure comes round."""
    found = place_markings([{"at": (mi, num, off), "bpm": bpm} for mi, num, off, bpm in tempos], measures, by_index)
    return finish_tmap([(f["beat"], 60 / f["bpm"]) for f in found])


def finish_tmap(marks):
    """Sort a tempo map, keep the last change at any one moment, and make it start at beat 0."""
    if not marks:
        return []
    last = {}
    for beat, spq in sorted(marks, key=lambda m: m[0]):
        last[round(beat, 4)] = spq
    tmap = sorted(last.items())
    if tmap[0][0] > 0:
        tmap.insert(0, (0.0, tmap[0][1]))
    return tmap


def tempo_from_marks(flat):
    """Tempo marks music21 found (♩ = 80, or words like 'Allegro'). Returns (tmap, guessed_words)."""
    marks, words = [], []
    for m in flat.getElementsByClass(tempo.MetronomeMark):
        if not m.number:
            continue
        marks.append((float(m.offset), m.secondsPerQuarter()))
        if getattr(m, "numberImplicit", False) and m.text:
            words.append(m.text)
    return finish_tmap(marks), words


def to_seconds(offset, tmap):
    seconds = 0.0
    for k, (start, spq) in enumerate(tmap):
        end = tmap[k + 1][0] if k + 1 < len(tmap) else float("inf")
        if offset <= start:
            break
        seconds += (min(offset, end) - start) * spq
    return seconds


def make_clock(tmap, fermatas=()):
    """beat -> seconds. Fermatas (beat, quarters) are held longer, delaying what comes after."""
    beats = [b for b, _ in tmap]
    starts = [0.0]
    for k in range(1, len(tmap)):
        starts.append(starts[-1] + (tmap[k][0] - tmap[k - 1][0]) * tmap[k - 1][1])
    holds = sorted(fermatas)

    def plain(beat):
        k = max(0, bisect_right(beats, beat) - 1)
        return starts[k] + (beat - tmap[k][0]) * tmap[k][1]

    def clock(beat):
        t = plain(beat)
        for fb, fq in holds:
            if fb >= beat:
                break
            extra = FERMATA_HOLD * (plain(fb + fq) - plain(fb))
            t += extra * min(1.0, (beat - fb) / fq)
        return t
    return clock


def typical_bpm(tmap, lo, hi):
    """The tempo most of the music is played at (a weighted median), not just the first one."""
    pieces = []
    for k, (start, spq) in enumerate(tmap):
        end = tmap[k + 1][0] if k + 1 < len(tmap) else float("inf")
        a, b = max(start, lo), min(end, hi)
        if b > a:
            pieces.append((60 / spq, b - a))
    if not pieces:
        return round(60 / tmap[0][1])
    pieces.sort()
    half, run = sum(w for _, w in pieces) / 2, 0.0
    for bpm, w in pieces:
        run += w
        if run >= half:
            return round(bpm)
    return round(pieces[-1][0])


def slow_spots(tmap, bars, lo, hi):
    """Measures where the music crawls (under 20 BPM) for a long stretch: usually a missing tempo change."""
    spots = []
    for k, (start, spq) in enumerate(tmap):
        end = tmap[k + 1][0] if k + 1 < len(tmap) else hi
        if 60 / spq < 20 and min(end, hi) - max(start, lo) >= 6:
            spots.append(bar_at(bars, start))
    return spots


def bar_at(bars, beat):
    starts = [b[1] for b in bars]
    return bars[max(0, bisect_right(starts, beat + 1e-6) - 1)][0] if bars else None


# ---------------------------------------------------------------- MIDI files (timing, loudness, pedal)

def companion_midi(path):
    """A MIDI file to take the real playback from: the file itself, or a .mid with the same name
    next to a MusicXML file (musescore.com and similar sites let you download both)."""
    if path.suffix.lower() in (".mid", ".midi"):
        return path
    if path.suffix.lower() in (".mxl", ".musicxml", ".xml"):
        for suffix in (".mid", ".midi", ".MID"):
            other = path.with_suffix(suffix)
            if other.exists():
                return other
    return None


def read_midi(path):
    """Notes [(start_q, end_q, pitch, velocity)], tempo map and pedal [(down_q, up_q)] of a MIDI file,
    with times in quarter notes from the start."""
    try:
        mid = mido.MidiFile(str(path))
    except Exception:
        return None
    tpb = mid.ticks_per_beat
    tempos, notes, pedal_events = [], [], []
    for track in mid.tracks:
        tick, held = 0, defaultdict(list)
        for msg in track:
            tick += msg.time
            q = tick / tpb
            if msg.type == "set_tempo":
                tempos.append((q, msg.tempo / 1e6))
            elif msg.type == "note_on" and msg.velocity > 0:
                held[(msg.channel, msg.note)].append((q, msg.velocity))
            elif msg.type in ("note_on", "note_off") and held.get((msg.channel, msg.note)):
                q0, vel = held[(msg.channel, msg.note)].pop(0)
                notes.append((q0, max(q, q0 + 0.01), msg.note, vel))
            elif msg.type == "control_change" and msg.control == 64:
                pedal_events.append((q, msg.value >= 64))
    if not notes:
        return None
    tmap = finish_tmap(tempos) or [(0.0, 0.5)]  # MIDI's default tempo is 120
    pedal, down = [], None
    for q, is_down in sorted(pedal_events):
        if is_down and down is None:
            down = q
        elif not is_down and down is not None:
            if q > down:
                pedal.append((down, q))
            down = None
    if down is not None:
        pedal.append((down, max(n[1] for n in notes)))
    return {"notes": sorted(notes), "tmap": tmap, "pedal": pedal}


def match_midi(notes, midi):
    """Pair each written note with the same note in the MIDI file. Returns (share matched, shift, pairs):
    MIDI time = written beat + shift, pairs = {id(note): (start_q, end_q, pitch, velocity)}."""
    by_pitch = defaultdict(list)
    for i, m in enumerate(midi["notes"]):
        by_pitch[m[2]].append((m[0], i))
    for lst in by_pitch.values():
        lst.sort()
    order = sorted(notes, key=lambda n: (n["beat"], n["pitch"]))
    first_written = order[0]["beat"]
    first_midi = midi["notes"][0][0]
    best = (0.0, 0.0, {})
    for shift in sorted({0.0, round(first_midi - first_written, 4)}):
        used, pairs = set(), {}
        for n in order:
            lst = by_pitch.get(n["pitch"])
            if not lst:
                continue
            target = n["beat"] + shift
            j = bisect_left(lst, (target - MATCH_WINDOW, -1))
            pick = None
            while j < len(lst) and lst[j][0] <= target + MATCH_WINDOW:
                if lst[j][1] not in used and (pick is None or abs(lst[j][0] - target) < abs(lst[pick][0] - target)):
                    pick = j
                j += 1
            if pick is not None:
                used.add(lst[pick][1])
                pairs[id(n)] = midi["notes"][lst[pick][1]]
        share = len(pairs) / len(order)
        if share > best[0]:
            best = (share, shift, pairs)
    return best


# ---------------------------------------------------------------- hands

def part_labels(parts):
    """Right or left hand for each staff. Two staves = a piano (top = right). With more staves
    (three-staff piano music, or a scanned score split into extra parts), go by each staff's clef."""
    if len(parts) == 2:
        return ["right", "left"]
    labels = []
    for p in parts:
        votes, current, pitches = Counter(), None, []
        for el in p.recurse():
            if isinstance(el, clef.Clef):
                current = el.sign
            elif isinstance(el, (note.Note, chord.Chord)):
                votes[current] += 1
                pitches += [x.midi for x in el.pitches]
        sign = votes.most_common(1)[0][0] if votes else None
        if sign == "G":
            labels.append("right")
        elif sign == "F":
            labels.append("left")
        else:
            labels.append("left" if pitches and sum(pitches) / len(pitches) < 60 else "right")
    return labels


# ---------------------------------------------------------------- fixing scanned music

def is_scanned(path, root):
    if path.parent == OMR_DIR or path.suffix.lower() in IMAGE_TYPES:
        return True
    return root is not None and any("audiveris" in (s.text or "").lower() for s in root.iter("software"))


def shift_letters(p, steps, key_sig, measure_acc):
    """Move a written note up/down by whole staff positions (a misread clef), recomputing its
    sharp or flat from the key signature unless it had its own accidental."""
    index = p.octave * 7 + LETTERS.index(p.step) + steps
    p.step, p.octave = LETTERS[index % 7], index // 7
    acc = p.accidental
    if acc is not None and acc.displayStatus:
        measure_acc[(p.step, p.octave)] = acc.alter
        return
    alter = measure_acc.get((p.step, p.octave))
    if alter is None and key_sig is not None:
        by_step = key_sig.accidentalByStep(p.step)
        alter = by_step.alter if by_step is not None else 0
    p.accidental = pitch.Accidental(alter) if alter else None


def fix_clef_misreads(parts, labels):
    """Scanners sometimes miss a clef and read a bass staff as treble (or the other way round), so a
    whole line of notes comes out an octave and a sixth too high (or low). Find and fix those."""
    notes_fixed = []
    for p, label in zip(parts, labels):
        if label not in ("right", "left"):
            continue
        measures = list(p.getElementsByClass(stream.Measure))
        lows = {}  # id(measure) -> middle pitch
        everything = []
        for m in measures:
            ps = sorted(x.midi for el in m.recurse().notes for x in el.pitches)
            if ps:
                lows[id(m)] = ps[len(ps) // 2]
                everything += ps
        if len(lows) < 6:
            continue
        everything.sort()
        typical = everything[len(everything) // 2]
        sign = 1 if label == "left" else -1  # left hand read too high, right hand too low
        bad = {id(m) for m in measures if id(m) in lows and sign * (lows[id(m)] - typical) >= 14}
        runs, run = [], []
        for m in measures:
            if id(m) in bad:
                run.append(m)
            elif id(m) in lows:
                if len(run) >= 2:
                    runs.append(run)
                run = []
        if len(run) >= 2:
            runs.append(run)
        for run in runs:
            for m in run:
                key_sig = m.getContextByClass(key.KeySignature)
                measure_acc = {}
                for el in sorted(m.recurse().notes, key=lambda e: e.getOffsetInHierarchy(m)):
                    for x in el.pitches:
                        shift_letters(x, -12 * sign, key_sig, measure_acc)
            notes_fixed.append((label, run[0].number, run[-1].number))
    return [f"Measures {a}-{b} ({label} hand) came out an octave and a sixth too {'high' if label == 'left' else 'low'}: "
            "the scanner probably misread the clef. They've been moved back. Check them against the sheet music."
            for label, a, b in notes_fixed]


def odd_measures(parts):
    """Measures whose notes don't add up to the time signature (a scanning mistake in the rhythm)."""
    found = set()
    for p in parts:
        measures = list(p.getElementsByClass(stream.Measure))
        for m in measures[1:-1]:
            ts = m.getContextByClass(meter.TimeSignature)
            full = float(ts.barDuration.quarterLength) if ts else 4.0
            for v in (list(m.voices) or [m]):
                total = sum(float(e.quarterLength) for e in v.notesAndRests)
                if total and abs(total - full) > 0.01:
                    found.add(m.number)
                    break
    return sorted(found)


# ---------------------------------------------------------------- the notes

def staff_notes(label, part, slurs=None):
    """The notes of one staff, in beats. Slurs found along the way are added to the slurs list."""
    notes = []
    open_slurs = {}
    containers = [(m.number, float(m.offset), m) for m in part.getElementsByClass(stream.Measure)]
    for number, m_offset, container in containers or [(None, 0.0, part)]:
        for el in container.recurse().notes:
            if el.duration.isGrace or el.quarterLength == 0:
                continue  # grace notes have no written length; skip them
            if isinstance(el, chord.Chord):
                pitches = list(el.pitches)
            elif isinstance(el, note.Note):
                pitches = [el.pitch]
            else:
                continue  # unpitched (percussion) notes
            beat = m_offset + float(el.getOffsetInHierarchy(container))
            names = {type(a).__name__ for a in list(el.articulations) + list(el.expressions)}
            rolled = "ArpeggioMark" in names or any(type(sp).__name__ == "ArpeggioMarkSpanner"
                                                   for sp in el.getSpannerSites())
            art = sorted({ARTICULATIONS[nm] for nm in names if nm in ARTICULATIONS} | ({"arpeggio"} if rolled else set()))
            bonus = max([ACCENT_BOOST.get(nm, 0) for nm in names] or [0])
            gate = min([GATE.get(nm, 1.0) for nm in names] or [1.0])
            for i, p in enumerate(sorted(pitches, key=lambda p: p.midi)):
                n = {"pitch": p.midi, "spelled": spelled(p), "beat": beat, "quarters": float(el.quarterLength),
                     "measure": number, "hand": label, "_bonus": bonus, "_gate": gate,
                     "_roll": i if rolled else 0, "_fermata": "Fermata" in names}
                if art and i == len(pitches) - 1:
                    n["art"] = art  # one set of marks per chord, kept on its top note (for drawing)
                notes.append(n)
            if slurs is not None:
                for sp in el.getSpannerSites():
                    if type(sp).__name__ != "Slur":
                        continue
                    if sp.isFirst(el):
                        open_slurs[id(sp)] = beat
                    elif sp.isLast(el) and id(sp) in open_slurs:
                        slurs.append({"type": "slur", "hand": label, "beat": open_slurs.pop(id(sp)), "end": beat})
    return notes


# ---------------------------------------------------------------- loudness

class Loudness:
    """How loud each note should be, from the dynamics, hairpins and words like 'cresc.'.

    A dynamic written once (usually between the staves) applies to both hands, unless the other
    hand has its own marking at the same moment. sf, sfz, fp... make just that note loud.
    """

    def __init__(self, markings, qpm):
        marks = [m for m in markings if m["type"] in ("dynamic", "level")]
        self.steps, self.hits, self.segments = {}, {}, {}
        ramps = self.find_ramps(markings, marks, qpm)
        for hand in ("right", "left"):
            mine = [m for m in marks if m["hand"] == hand or not any(
                o["hand"] == hand and o["type"] == m["type"] and abs(o["beat"] - m["beat"]) < 0.05 for o in marks)]
            self.build(hand, mine, ramps)

    @staticmethod
    def find_ramps(markings, marks, qpm):
        """Hairpins, plus 'cresc.'/'dim.' words (they last until the next dynamic)."""
        ramps = [(m["beat"], m["end"], m["wedge"] == "cresc", False) for m in markings
                 if m["type"] == "wedge" and m["end"] > m["beat"]]
        dyn_beats = sorted(m["beat"] for m in marks if m["type"] == "dynamic")
        words = sorted((m["beat"], bool(CRESC_WORDS.search(m["text"]))) for m in markings
                       if m["type"] == "text" and (CRESC_WORDS.search(m["text"]) or DIM_WORDS.search(m["text"])))
        for k, (beat, up) in enumerate(words):
            limits = [beat + 4 * qpm] + [b for b in dyn_beats if b > beat + 0.01][:1]
            if k + 1 < len(words):
                limits.append(words[k + 1][0])
            ramps.append((beat, min(limits), up, True))
        return sorted(ramps)

    def build(self, hand, marks, ramps):
        steps, hits, cur = [], [], DEFAULT_VELOCITY
        groups = defaultdict(list)
        for m in marks:
            groups[round(m["beat"], 2)].append(m)
        for beat in sorted(groups):
            text = next((m["text"] for m in groups[beat] if m["type"] == "dynamic"), None)
            level = next((m["velocity"] for m in groups[beat] if m["type"] == "level"), None)
            if text in HIT_BOOST or text in HIT_AFTER:
                hit = DYNAMIC_VELOCITY["f"] if text == "fp" else max(cur + HIT_BOOST.get(text, 24), 96)
                hits.append((beat, min(127, hit)))
                if text in HIT_AFTER:
                    cur = DYNAMIC_VELOCITY[HIT_AFTER[text]]
                    steps.append((beat + 0.01, cur))
            elif text in DYNAMIC_VELOCITY or level:
                cur = level or DYNAMIC_VELOCITY[text]
                steps.append((beat, cur))
        segments = []
        for start, end, up, is_word in ramps:
            v0 = self._value(steps, segments, start)
            window = (end - 0.05, end + (0.05 if is_word else 2.0))
            target = next((v for b, v in steps if window[0] <= b <= window[1]), None)
            if target is None or (target > v0) != up:
                target = max(20, min(120, v0 + (RAMP_STEP if up else -RAMP_STEP)))
                insort(steps, (end + 0.001, target))  # stays at the new level afterwards
            segments.append((start, end, v0, target))
        self.steps[hand], self.hits[hand], self.segments[hand] = steps, hits, segments

    @staticmethod
    def _value(steps, segments, beat):
        k = bisect_right(steps, (beat, 999)) - 1
        step_beat, value = steps[k] if k >= 0 else (-1.0, DEFAULT_VELOCITY)
        for start, end, v0, v1 in reversed(segments):
            if start <= beat <= end and start >= step_beat - 1e-6:
                f = (beat - start) / (end - start) if end > start else 1.0
                return v0 + f * (v1 - v0)
        return value

    def velocity(self, beat, hand, bonus=0):
        hand = hand if hand in self.steps else "right"
        v = self._value(self.steps[hand], self.segments[hand], beat) + bonus
        for b, hv in self.hits[hand]:
            if abs(b - beat) < 0.02:
                v = max(v, hv)
        return max(1, min(127, round(v)))


# ---------------------------------------------------------------- pedal

def bass_changes(notes, a, b):
    """Where a pianist would change the pedal in [a, b): each new bass note (the harmony changes)."""
    inside = sorted((n["beat"], n["pitch"]) for n in notes if a - 1e-6 <= n["beat"] < b)
    beats = [x[0] for x in inside]
    onsets = defaultdict(list)
    for beat, p in inside:
        onsets[round(beat, 3)].append(p)
    changes = []
    for t in sorted(onsets):
        low = min(onsets[t])
        before = [p for _, p in inside[bisect_left(beats, t - 1.0):bisect_left(beats, t - 1e-6)]]
        if low < 62 and (not before or low <= min(before)) and (not changes or t - changes[-1] >= 0.9):
            changes.append(t)
    if not changes or changes[0] > a + 0.01:
        changes.insert(0, a)
    return changes


def plan_pedal(notes, markings, written_pedal, qpm, end_beat, warnings):
    """Pedal [(down_beat, up_beat)]: the pedal marks, plus automatic pedalling where the music says
    'sempre Ped.' / 'con pedale' without marking each change (or has no pedal marks at all)."""
    # A pedal line held for more than two measures means "keep pedalling" (scores write 'sempre Ped.'
    # that way); holding it for real through every harmony change sounds like mush, so change it
    # automatically there, like a pianist would.
    explicit = sorted((d, u) for d, u in written_pedal if u - d <= 2 * qpm)
    regions = sorted((d, u) for d, u in written_pedal if u - d > 2 * qpm)
    texts = sorted((m["beat"], m["text"]) for m in markings if m["type"] == "text")
    on_at = None
    for beat, text in texts:
        if PEDAL_OFF.search(text):
            if on_at is not None:
                regions.append((on_at, beat))
            on_at = None
        elif PEDAL_ON.search(text) and on_at is None:
            on_at = beat
    if on_at is not None:
        regions.append((on_at, end_beat))
    if not explicit and not regions and notes:
        regions = [(min(n["beat"] for n in notes), end_beat)]
        warnings.append("The music has no pedal marks, so Listen adds pedal where the harmony changes.")
    merged = []
    for a, b in sorted(regions):
        if merged and a <= merged[-1][1] + 1e-6:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    auto = []
    for a, b in merged:
        gaps, cur = [], a
        for d, u in explicit:
            if u <= cur or d >= b:
                continue
            if d - cur >= qpm:
                gaps.append((cur, d))
            cur = max(cur, u)
        if b - cur >= qpm:
            gaps.append((cur, b))
        for ga, gb in gaps:
            changes = bass_changes(notes, ga, gb)
            for k, c in enumerate(changes):
                auto.append((c, changes[k + 1] if k + 1 < len(changes) else gb))
    return sorted(explicit + auto)


# ---------------------------------------------------------------- putting it together

def xml_measures(score):
    """[(measure number as written in the file, offset in quarters)] of the top staff."""
    parts = list(score.parts) if isinstance(score, stream.Score) else [score]
    return [(f"{m.number}{m.numberSuffix or ''}", float(m.offset))
            for m in parts[0].getElementsByClass(stream.Measure)]


def measure_list(part):
    """[(measure_number, offset_in_quarters, length_in_quarters)] in playing order."""
    measures = list(part.getElementsByClass(stream.Measure))
    offsets = [float(m.offset) for m in measures]
    return [
        (m.number, offsets[k], (offsets[k + 1] - offsets[k]) if k + 1 < len(measures) else float(m.duration.quarterLength))
        for k, m in enumerate(measures)
    ]


def select_measures(notes, measures, text):
    """Keep the first stretch of the piece inside the measure range, e.g. '5-8'."""
    start, _, end = text.partition("-")
    lo, hi = int(start), int(end or start)
    run = []
    for entry in measures:
        if lo <= entry[0] <= hi:
            run.append(entry)
        elif run:
            break  # with --repeats a measure can come round again; use the first time through
    if not run:
        raise SystemExit(f"This score has no measures {text}.")
    first, last = run[0][1], run[-1][1] + run[-1][2]
    return [n for n in notes if first <= n["beat"] < last], run


def finish(notes, measures, markings=(), pedal=()):
    """Start the clock and the beat count at 0, and put notes in playing order."""
    base_beat = measures[0][1] if measures else 0.0
    first = min(n["start"] for n in notes)
    out = []
    for n in sorted(notes, key=lambda n: (n["start"], n["pitch"])):
        rec = {
            "pitch": n["pitch"],
            "name": note_name(n["pitch"]),
            "start": round(n["start"] - first, 4),
            "end": round(n["end"] - first, 4),
            "duration": round(n["end"] - n["start"], 4),
            "velocity": n["velocity"],
            "measure": n["measure"],
            "beat": round(n["beat"] - base_beat, 4),  # in quarter notes from the first bar line
            "quarters": round(n["quarters"], 4),      # written length (1 = quarter note)
            "spelled": n["spelled"],                  # written name, e.g. Bb4 (for the sheet music view)
            "hand": n["hand"],
        }
        if n.get("art"):
            rec["art"] = n["art"]  # staccato, accent, fermata, ... (drawn on the music)
        # How it's played back, when that differs from the written rhythm: rolled chords,
        # staccato, or the timing of a MIDI file.
        if abs(n["play_start"] - n["start"]) > 0.001:
            rec["play_start"] = round(n["play_start"] - first, 4)
        if abs(n["play_end"] - n["end"]) > 0.001:
            rec["play_end"] = round(n["play_end"] - first, 4)
        out.append(rec)
    last = max(n["end"] for n in out)
    if measures:
        lo, hi = measures[0][1], measures[-1][1] + measures[-1][2]
        markings = [m for m in markings if lo - 1e-6 <= m["beat"] < hi]
    marks = []
    for m in sorted(markings, key=lambda m: m["beat"]):
        m = dict(m, beat=round(m["beat"] - base_beat, 4))
        if "end" in m:
            m["end"] = round(m["end"] - base_beat, 4)
        marks.append(m)
    pedal_out = [[round(max(0.0, a - first), 4), round(b - first, 4)] for a, b in pedal
                 if b - first > 0 and a - first < last + 0.5]
    bars = [{"number": num, "beat": round(off - base_beat, 4), "length": round(length, 4)}
            for num, off, length in measures]
    return out, bars, marks, pedal_out


# ---------------------------------------------------------------- save

def save(notes, name, info):
    RECORDINGS_DIR.mkdir(exist_ok=True)
    json_path = RECORDINGS_DIR / f"{name}.json"
    json_path.write_text(json.dumps({**info, "notes": notes}, indent=2))

    # Same MIDI layout as midi_recorder.py so both kinds of file behave alike, with the pedal.
    events = [(n.get("play_start", n["start"]), 2, mido.Message("note_on", note=n["pitch"], velocity=n["velocity"]))
              for n in notes]
    events += [(n.get("play_end", n["end"]), 0, mido.Message("note_off", note=n["pitch"], velocity=0)) for n in notes]
    for down, up in info.get("pedal", []):
        events += [(down + 0.04, 3, mido.Message("control_change", control=64, value=127)),
                   (up, 1, mido.Message("control_change", control=64, value=0))]
    events.sort(key=lambda e: (e[0], e[1]))  # note-offs before note-ons at the same moment
    mid = mido.MidiFile(ticks_per_beat=480)
    track = mido.MidiTrack()
    mid.tracks.append(track)
    tempo_us = mido.bpm2tempo(120)
    track.append(mido.MetaMessage("set_tempo", tempo=tempo_us, time=0))
    prev = 0
    for t, _, msg in events:
        tick = max(prev, int(round(mido.second2tick(max(0.0, t), 480, tempo_us))))
        track.append(msg.copy(time=tick - prev))
        prev = tick
    mid_path = RECORDINGS_DIR / f"{name}.mid"
    mid.save(mid_path)
    return json_path, mid_path


def convert(file, name=None, hand=None, part=None, measures=None, bpm=None, repeats=False):
    """Convert a sheet music file into a reference. Returns (name, notes, info, json_path, mid_path).

    info["warnings"] lists things to check (missing tempo, a scanning mistake fixed, ...), and
    info["timing_from"] says where the speed, loudness and pedal came from.
    """
    path = Path(file)
    if not path.exists():
        raise SystemExit(f"File not found: {path}")
    if path.suffix.lower() in IMAGE_TYPES:
        path = run_omr(path)
    warnings = []

    score = converter.parse(str(path))
    root = xml_root(path)
    xml_found = xml_markings(path)
    file_tempos = sound_tempos(path)
    scanned = is_scanned(Path(file), root) or is_scanned(path, root)
    if scanned:
        # Check scanned music before tied notes are merged across bar lines.
        raw = list(score.parts) if isinstance(score, stream.Score) else [score]
        warnings += fix_clef_misreads(raw, part_labels(raw))
        odd = odd_measures(raw)
        if odd:
            warnings.append("These measures don't add up to the time signature (the scanner misread a rhythm), so "
                            "their timing may be off: " + ", ".join(map(str, odd[:12])) + (" ..." if len(odd) > 12 else ""))
    score = prepare(score, repeats)
    flat = score.flatten()
    ts = flat.getElementsByClass(meter.TimeSignature).first()
    ks = flat.getElementsByClass(key.KeySignature).first()
    qpm = float(ts.barDuration.quarterLength) if ts else 4.0

    # Hands: one label per staff.
    parts = list(score.parts) if isinstance(score, stream.Score) else [score]
    labels = part_labels(parts)
    if len(parts) > 2 and scanned:
        warnings.append(f"The scanner split the piano into {len(parts)} parts; they were put back together as right "
                        "hand (treble clef) and left hand (bass clef).")
    elif len(parts) > 2:
        warnings.append(f"This score has {len(parts)} staves; each one was given to the right or left hand by its "
                        "clef. Hand-crossing notes may be in the other hand.")

    picked = list(zip(labels, parts))
    if part is not None:
        if part >= len(parts):
            raise SystemExit(f"The score only has {len(parts)} staff/part(s); can't pick #{part}.")
        picked = [picked[part]]
    slurs = []
    notes = [n for label, part_ in picked for n in staff_notes(label, part_, slurs)]
    if hand:
        notes = [n for n in notes if n["hand"] == hand]
    if not notes:
        raise SystemExit("No notes found in that selection.")
    bars = measure_list(parts[0])

    placed = place_markings(xml_found, xml_measures(score), by_index=not repeats)
    for m in placed:
        k = m.pop("staff_index", 0)
        m["hand"] = labels[k] if k < len(labels) else "right"
    if root is None:  # MIDI / ABC: dynamics as music21 sees them, shared by both hands
        placed += [{"type": "dynamic", "text": d.value, "beat": float(d.offset), "hand": "right"}
                   for d in flat.getElementsByClass(dynamics.Dynamic)]
    markings = slurs + placed
    if hand:
        markings = [m for m in markings if m["hand"] == hand or m["type"] != "slur"]

    # Tempo, from the most faithful source available.
    lo_beat = min(n["beat"] for n in notes)
    hi_beat = max(n["beat"] + n["quarters"] for n in notes)
    midi_file = None if bpm else companion_midi(path)
    midi = read_midi(midi_file) if midi_file else None
    pairs, shift, timing_from = {}, 0.0, None
    if midi:
        share, shift, pairs = match_midi(notes, midi)
        if share >= MATCH_NEEDED:
            timing_from = f"midi:{midi_file.name}"
            tmap = [(b - shift, spq) for b, spq in midi["tmap"]]
            if midi_file != path:
                warnings.insert(0, f"Used {midi_file.name} (next to the sheet music) for the speed, loudness and "
                                f"pedal, so it plays like the site it came from ({share:.0%} of notes matched).")
        else:
            warnings.append(f"{midi_file.name} doesn't line up with the sheet music ({share:.0%} of notes matched"
                            f"{'; try ticking Play repeats' if not repeats else ''}), so it wasn't used.")
            pairs, midi = {}, None
    fermatas = []
    if timing_from is None:
        if bpm:
            tmap, timing_from = [(0.0, 60 / bpm)], "you"
        elif file_tempos:
            tmap, timing_from = tempo_from_sound(file_tempos, xml_measures(score), not repeats), "file"
        else:
            tmap, words = tempo_from_marks(flat)
            timing_from = "marks"
            if not tmap:
                tmap, timing_from = [(0.0, 60 / DEFAULT_BPM)], "guess"
                warnings.append(f"No tempo in the file, so it plays at {DEFAULT_BPM} BPM. Set the right tempo "
                                "when you import it (Tempo box).")
            elif words:
                warnings.append(f"The tempo was guessed from the word '{words[0]}' ({typical_bpm(tmap, lo_beat, hi_beat)}"
                                " BPM). Set the tempo yourself when importing if it sounds wrong.")
            # Without a playback tempo from the file, hold fermatas a bit longer, like a pianist would.
            fermatas = sorted({(n["beat"], n["quarters"]) for n in notes if n["_fermata"] and n["quarters"] > 0})
        slow = slow_spots(tmap, bars, lo_beat, hi_beat)
        if slow and timing_from == "file":
            warnings.append("The tempo drops below 20 BPM for a long stretch at measure(s) " +
                            ", ".join(map(str, slow[:8])) + ". The file is probably missing some tempo changes. If "
                            "you have a .mid of the same piece, put it in the same folder with the same name and "
                            "import again.")
    clock = make_clock(tmap, fermatas)

    # Timing and loudness of every note.
    loud = Loudness(markings, qpm)
    for n in notes:
        n["start"], n["end"] = clock(n["beat"]), clock(n["beat"] + n["quarters"])
        m = pairs.get(id(n))
        if m:
            n["velocity"] = m[3]
            n["play_start"], n["play_end"] = clock(m[0] - shift), clock(m[1] - shift)
        else:
            n["velocity"] = loud.velocity(n["beat"], n["hand"], n["_bonus"])
            n["play_start"] = n["start"] + n["_roll"] * ROLL_SECONDS
            n["play_end"] = n["start"] + max(0.05, n["_gate"] * (n["end"] - n["start"]))

    # Pedal: the MIDI file's (it is what the site plays), else the written marks, plus automatic pedal.
    if midi and midi["pedal"]:
        written = [(a - shift, b - shift) for a, b in midi["pedal"]]
    else:
        written = [(m["beat"], m["end"]) for m in markings if m["type"] == "pedal"]
    pedal_beats = plan_pedal(notes, markings, written, qpm, hi_beat, warnings)
    pedal = [(clock(a), clock(b)) for a, b in pedal_beats]

    if measures:
        notes, bars = select_measures(notes, bars, measures)
    if not notes:
        raise SystemExit("No notes found in that selection.")
    shown = [m for m in markings if m["type"] in DRAWN]
    notes, bars, shown, pedal = finish(notes, bars, shown, pedal)

    for w in warnings:
        print("Note: " + w)
    info = {
        "source": str(file),
        "bpm": typical_bpm(tmap, lo_beat, hi_beat),
        "tempo_changes": len(tmap) > 1,
        "timing_from": timing_from,
        "time_signature": ts.ratioString if ts else "4/4",
        "quarters_per_measure": qpm,
        "key_sharps": ks.sharps if ks is not None else 0,  # +2 = two sharps (D major), -1 = one flat
        "measures": bars,
        "markings": shown,
        "pedal": pedal,          # [[down, up], ...] in seconds, for playback
        "warnings": warnings,
    }
    name = name or f"{Path(file).stem}_ref"
    json_path, mid_path = save(notes, name, info)
    return name, notes, info, json_path, mid_path


def main():
    ap = argparse.ArgumentParser(description="Turn sheet music into a reference recording")
    ap.add_argument("file", help="MusicXML / MIDI / ABC file, or a PDF/image (needs Audiveris)")
    ap.add_argument("--name", help="output name (default: <file name>_ref)")
    ap.add_argument("--hand", choices=["right", "left"], help="only the top (right) or bottom (left) staff")
    ap.add_argument("--part", type=int, help="pick a part/staff by number (0 = top), for non-piano scores")
    ap.add_argument("--measures", help="measure range, e.g. 1-8 or 5")
    ap.add_argument("--bpm", type=float, help="tempo in quarter notes per minute (overrides the score)")
    ap.add_argument("--repeats", action="store_true", help="play repeats as written")
    args = ap.parse_args()

    name, notes, info, json_path, mid_path = convert(args.file, args.name, args.hand, args.part,
                                                     args.measures, args.bpm, args.repeats)
    bars = info["measures"]
    length = max(n["end"] for n in notes)
    span = f"measures {bars[0]['number']}-{bars[-1]['number']}, " if bars else ""
    print(f"Saved reference with {len(notes)} notes ({span}{info['time_signature']}, "
          f"{info['bpm']:g} BPM, {length:.1f}s):\n  {json_path}\n  {mid_path}")
    print("First notes: " + ", ".join(n["name"] for n in notes[:12]) + (" ..." if len(notes) > 12 else ""))
    print(f"\nPractice it with the coach (metronome + feedback per measure):\n"
          f"  python practice_coach.py practice {name}\n"
          f"Or record freely and compare:\n"
          f"  python midi_recorder.py --record {length + 5:.0f} --wait --name {name.removesuffix('_ref')}_try1\n"
          f"  python analyze_recordings.py --compare {name} {name.removesuffix('_ref')}_try1")


if __name__ == "__main__":
    main()
