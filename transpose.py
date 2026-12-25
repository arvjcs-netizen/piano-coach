"""
transpose.py - put a piece in another key.

Choose the key the piece is in (found for you from its key signature and notes) and the key you want.
Every note moves by the same interval and is spelled the way the new key writes it (in D major an F
becomes F#, not Gb), and the key signature changes. Timing, hands, dynamics, pedal and fingering-free
markings stay as they are. The result is saved as a new piece, e.g. "Maybe - Yiruma in C major", so the
original and its practice history are untouched.

Run:   python transpose.py <piece> "<new key>" [--from "<key it's in>"] [--up | --down]
e.g.   python transpose.py maybe_-_yiruma_ref "C major"
"""

import argparse
import json
import re
import sys

import mido

from analyze_recordings import find_recording
from midi_recorder import RECORDINGS_DIR, note_name

LETTERS = "CDEFGAB"
NATURAL = [0, 2, 4, 5, 7, 9, 11]
SIGN = {"♯": 1, "#": 1, "♭": -1, "b": -1}
# (tonic, sharps in the key signature; negative = flats)
MAJOR = [("C", 0), ("D♭", -5), ("D", 2), ("E♭", -3), ("E", 4), ("F", -1), ("F♯", 6), ("G♭", -6), ("G", 1),
         ("A♭", -4), ("A", 3), ("B♭", -2), ("B", 5)]
MINOR = [("C", -3), ("C♯", 4), ("D", -1), ("D♯", 6), ("E♭", -6), ("E", 1), ("F", -4), ("F♯", 3), ("G", -2),
         ("G♯", 5), ("A", 0), ("B♭", -5), ("B", 2)]
# How typical each note of the scale is in music in that key (Krumhansl & Kessler), for finding the key.
PROFILE = {"major": [6.35, 2.23, 3.48, 2.33, 4.38, 4.09, 2.52, 5.19, 2.39, 3.66, 2.29, 2.88],
           "minor": [6.33, 2.68, 3.52, 5.38, 2.60, 3.53, 2.54, 4.75, 3.98, 2.69, 3.34, 3.17]}


def make_key(tonic, mode, sharps):
    letter, alter = tonic[0], sum(SIGN[c] for c in tonic[1:])
    return {"name": f"{tonic} {mode}", "letter": letter, "alter": alter, "mode": mode, "sharps": sharps,
            "pc": (NATURAL[LETTERS.index(letter)] + alter) % 12}


KEYS = [make_key(t, "major", s) for t, s in MAJOR] + [make_key(t, "minor", s) for t, s in MINOR]
BY_NAME = {k["name"]: k for k in KEYS}


def find_key(name):
    """'C major', 'Db major', 'f# minor', 'B flat minor'... -> a key, or None."""
    text = name.strip().replace("sharp", "♯").replace("flat", "♭").replace(" ♯", "♯").replace(" ♭", "♭")
    m = re.fullmatch(r"([A-Ga-g])\s*([#b♯♭]?)\s*(major|minor|maj|min|m)?", text, re.I)
    if not m:
        return None
    acc = {"#": "♯", "b": "♭"}.get(m.group(2), m.group(2))
    mode = "minor" if (m.group(3) or "major").lower() in ("minor", "min", "m") else "major"
    return BY_NAME.get(f"{m.group(1).upper()}{acc} {mode}")


def key_label(key):
    s = key["sharps"]
    sig = "no sharps or flats" if s == 0 else f"{abs(s)} {'sharp' if s > 0 else 'flat'}{'s' if abs(s) > 1 else ''}"
    return f"{key['name']} ({sig})"


def detect_key(data):
    """The key a piece is in: from its key signature (major, or the minor with the same signature), judged by
    which notes it uses most; for a piece without one, the best match of all keys."""
    weights = [0.0] * 12
    for n in data.get("notes", []):
        weights[n["pitch"] % 12] += max(0.05, n.get("end", 0) - n.get("start", 0))
    candidates = [k for k in KEYS if k["sharps"] == data.get("key_sharps")] if "key_sharps" in data else []
    candidates = candidates or KEYS
    if not any(weights):
        return candidates[0]

    def fit(key):
        prof = PROFILE[key["mode"]]
        xs = [prof[(pc - key["pc"]) % 12] for pc in range(12)]
        mx, my = sum(xs) / 12, sum(weights) / 12
        num = sum((x - mx) * (y - my) for x, y in zip(xs, weights))
        den = (sum((x - mx) ** 2 for x in xs) * sum((y - my) ** 2 for y in weights)) ** 0.5
        return num / den if den else 0.0

    return max(candidates, key=fit)


def semitones(src, dst, direction="closest"):
    """How far to move: closest (up to 6 semitones either way), or 'up' / 'down' (1 to 12)."""
    d = (dst["pc"] - src["pc"]) % 12
    if direction == "up":
        return d or (12 if dst["name"] == src["name"] else 0)
    if direction == "down":
        return d - 12 if d else (-12 if dst["name"] == src["name"] else 0)
    return d - 12 if d > 6 or (d == 6 and dst["sharps"] < 0) else d


def letter_steps(src, dst, shift):
    """Letter names to move by (e.g. D flat -> C, 1 semitone down = 1 letter down)."""
    base = NATURAL[LETTERS.index(src["letter"])] + src["alter"] + 60
    d0 = (LETTERS.index(dst["letter"]) - LETTERS.index(src["letter"])) % 7
    for k in range(-3, 4):
        steps = d0 + 7 * k
        i = LETTERS.index(src["letter"]) + steps
        pitch = 60 + (i // 7) * 12 + NATURAL[i % 7] + dst["alter"]
        if pitch - base == shift:
            return steps
    raise ValueError("those keys don't line up")


def spell(n, key_sharps):
    """(letter index, alteration, octave) of a note as written."""
    m = re.fullmatch(r"([A-G])(#{1,2}|b{1,2})?(-?\d+)", n.get("spelled") or "")
    if m:
        acc = m.group(2) or ""
        return LETTERS.index(m.group(1)), (len(acc) if acc.startswith("#") else -len(acc)), int(m.group(3))
    p = n["pitch"]
    flats = ["C", "Db", "D", "Eb", "E", "F", "Gb", "G", "Ab", "A", "Bb", "B"]
    sharps = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"]
    name = (flats if (key_sharps or 0) < 0 else sharps)[p % 12]
    return LETTERS.index(name[0]), SIGN.get(name[1:2], 0), p // 12 - 1


def move_note(n, shift, steps, key_sharps):
    """The note moved by `shift` semitones and `steps` letter names, spelled accordingly."""
    letter, alter, octave = spell(n, key_sharps)
    i = octave * 7 + letter + steps
    new_letter, new_octave = i % 7, i // 7
    pitch = n["pitch"] + shift
    new_alter = pitch - (12 * (new_octave + 1) + NATURAL[new_letter])
    if abs(new_alter) > 2:  # can't be written that way: plain sharp/flat spelling instead
        return None
    acc = "#" * new_alter if new_alter > 0 else "b" * -new_alter
    return pitch, f"{LETTERS[new_letter]}{acc}{new_octave}"


def transpose_data(data, src, dst, direction="closest"):
    """A copy of a piece's data in the new key. Returns (data, semitones moved)."""
    shift = semitones(src, dst, direction)
    if shift == 0 and src["name"] == dst["name"]:
        raise ValueError(f"It's already in {dst['name']}.")
    pitches = [n["pitch"] for n in data.get("notes", [])]
    if pitches and direction == "closest" and (min(pitches) + shift < 21 or max(pitches) + shift > 108):
        shift += 12 if min(pitches) + shift < 21 else -12  # the other way, to stay on the keyboard
    if pitches and (min(pitches) + shift < 21 or max(pitches) + shift > 108):
        raise ValueError("Some notes would go off the end of the keyboard. Try going the other way.")
    steps = letter_steps(src, dst, shift)
    old_sharps = data.get("key_sharps", 0)
    out = dict(data)
    notes = []
    for n in data.get("notes", []):
        m = dict(n)
        moved = move_note(n, shift, steps, old_sharps)
        m["pitch"] = n["pitch"] + shift
        m["name"] = note_name(m["pitch"])
        if moved and ("spelled" in n or "key_sharps" in data):
            m["spelled"] = moved[1]
        elif "spelled" in n:
            del m["spelled"]  # drawn with the new key's sharps or flats
        notes.append(m)
    out["notes"] = notes
    out["key_sharps"] = dst["sharps"]
    out["transposed"] = {"from": src["name"], "to": dst["name"], "semitones": shift,
                         "original": data.get("transposed", {}).get("original")}
    return out, shift


def key_slug(key):
    tonic = key["letter"].lower() + {1: "-sharp", -1: "-flat"}.get(key["alter"], "")
    return f"{tonic}_{key['mode']}"


def transposed_name(name, dst):
    """'maybe_-_yiruma_ref' in C major -> 'maybe_-_yiruma_in_c_major_ref' (from a transposed one too)."""
    stem = re.sub(r"_in_[a-g](-flat|-sharp)?_(major|minor)$", "", name.removesuffix("_ref"))
    return f"{stem}_in_{key_slug(dst)}_ref"


def transpose_piece(name, dst, src=None, direction="closest"):
    """Save a piece in another key as a new piece. Returns (new piece name, semitones, key it was in)."""
    path = find_recording(name)
    data = json.loads(path.read_text(encoding="utf-8"))
    src = src or detect_key(data)
    new, shift = transpose_data(data, src, dst, direction)
    new["transposed"]["original"] = new["transposed"]["original"] or path.stem
    new_name = transposed_name(path.stem, dst)
    (RECORDINGS_DIR / f"{new_name}.json").write_text(json.dumps(new, indent=1, ensure_ascii=False),
                                                     encoding="utf-8")
    mid = path.parent / (path.stem + ".mid")
    if mid.exists():  # the piece's MIDI file too, for other music programs
        try:
            song = mido.MidiFile(mid)
            for track in song.tracks:
                for i, msg in enumerate(track):
                    if msg.type in ("note_on", "note_off"):
                        track[i] = msg.copy(note=max(0, min(127, msg.note + shift)))
            song.save(RECORDINGS_DIR / f"{new_name}.mid")
        except (OSError, ValueError, EOFError):
            pass
    return new_name, shift, src


def describe_shift(shift):
    if shift == 0:
        return "Same notes, written the other way"
    n = abs(shift)
    word = "an octave" if n == 12 else f"{n} semitone{'s' if n > 1 else ''}"
    return f"{word} {'up' if shift > 0 else 'down'}"


def main():
    ap = argparse.ArgumentParser(description="Put a piece in another key (saved as a new piece).")
    ap.add_argument("piece", help="the piece's name, e.g. maybe_-_yiruma_ref")
    ap.add_argument("key", help='the new key, e.g. "C major" or "F# minor"')
    ap.add_argument("--from", dest="src", help="the key it's in now (found automatically if left out)")
    way = ap.add_mutually_exclusive_group()
    way.add_argument("--up", action="store_true", help="go up to the new key")
    way.add_argument("--down", action="store_true", help="go down to the new key")
    args = ap.parse_args()
    dst = find_key(args.key)
    src = find_key(args.src) if args.src else None
    if dst is None or (args.src and src is None):
        sys.exit("Unknown key. Use e.g. 'C major', 'Eb major' or 'F# minor'.")
    try:
        made, shift, src = transpose_piece(args.piece, dst, src, "up" if args.up else "down" if args.down else "closest")
    except ValueError as e:
        sys.exit(str(e))
    print(f"{src['name']} -> {dst['name']}: {describe_shift(shift)}. Saved as {made}.")


if __name__ == "__main__":
    main()
