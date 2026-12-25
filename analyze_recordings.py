"""
Analyze and compare piano recordings made by midi_recorder.py.

Usage:
    python analyze_recordings.py                        # analyze your most recent recording
    python analyze_recordings.py --list                 # list saved recordings
    python analyze_recordings.py take_20261111_120000   # analyze a specific recording
    python analyze_recordings.py --compare reference my_attempt
                                                        # grade an attempt against a reference
    python analyze_recordings.py --compare reference my_attempt --notes-only
                                                        # only check the notes, ignore timing

Typical coaching workflow:
    1. Record the piece played correctly:  python midi_recorder.py --record 20 --wait --name scale_ref
    2. Record your practice attempt:       python midi_recorder.py --record 20 --wait --name scale_try1
    3. Get feedback:                       python analyze_recordings.py --compare scale_ref scale_try1
"""

import argparse
import json
import statistics
from collections import Counter
from datetime import datetime
from pathlib import Path

RECORDINGS_DIR = Path(__file__).parent / "recordings"
CHORD_WINDOW = 0.05      # notes starting within 50 ms of each other count as one chord
TIMING_TOLERANCE = 0.10  # more than 100 ms off the expected time counts as early/late
MAX_LISTED = 15          # cap long lists of problems so the output stays readable


# ---------------------------------------------------------------- loading

def find_recording(name):
    """Resolve a name, path, or None (= most recent) to a recording's .json file."""
    if name is None:
        files = sorted(RECORDINGS_DIR.glob("*.json"), key=lambda p: p.stat().st_mtime)
        if not files:
            raise SystemExit("No recordings yet. Make one with: python midi_recorder.py --record 10")
        return files[-1]
    p = Path(name)
    for c in (p, p.with_suffix(".json"), RECORDINGS_DIR / p.name, (RECORDINGS_DIR / p.name).with_suffix(".json")):
        if c.suffix == ".json" and c.exists():
            return c
    raise SystemExit(f"Couldn't find recording '{name}'. Use --list to see what's available.")


def load_notes(path):
    return json.loads(path.read_text())["notes"]


def group_onsets(notes):
    """Group notes that start together (within CHORD_WINDOW) into chords, each sorted low to high."""
    groups = []
    for n in sorted(notes, key=lambda n: n["start"]):
        if groups and n["start"] - groups[-1][0]["start"] <= CHORD_WINDOW:
            groups[-1].append(n)
        else:
            groups.append([n])
    return [sorted(g, key=lambda n: n["pitch"]) for g in groups]


# ---------------------------------------------------------------- helpers

def dynamic_marking(velocity):
    for limit, mark in ((40, "pp"), (60, "p"), (80, "mf"), (100, "f")):
        if velocity < limit:
            return mark
    return "ff"


def chord_label(group):
    return "+".join(n["name"] for n in group)


def show_limited(lines):
    for line in lines[:MAX_LISTED]:
        print(line)
    if len(lines) > MAX_LISTED:
        print(f"    ... and {len(lines) - MAX_LISTED} more")


# ---------------------------------------------------------------- list

def list_recordings():
    files = sorted(RECORDINGS_DIR.glob("*.json"), key=lambda p: p.stat().st_mtime)
    if not files:
        print("No recordings yet.")
        return
    print(f"{'name':<32} {'notes':>5} {'length':>7}  saved")
    for f in files:
        notes = load_notes(f)
        length = max((n["end"] for n in notes), default=0)
        saved = datetime.fromtimestamp(f.stat().st_mtime).strftime("%Y-%m-%d %H:%M")
        print(f"{f.stem:<32} {len(notes):>5} {length:>6.1f}s  {saved}")


# ---------------------------------------------------------------- analyze one take

def analyze(path):
    notes = load_notes(path)
    print(f"=== {path.stem} ===")
    if not notes:
        print("No notes in this recording.")
        return

    groups = group_onsets(notes)
    chords = [g for g in groups if len(g) > 1]
    first = notes[0]["start"]
    length = max(n["end"] for n in notes) - first
    low = min(notes, key=lambda n: n["pitch"])
    high = max(notes, key=lambda n: n["pitch"])
    left = sum(1 for n in notes if n["pitch"] < 60)

    print(f"\nOverview")
    print(f"  Notes played:   {len(notes)}  ({len(chords)} chords)")
    print(f"  Length:         {length:.1f}s")
    print(f"  Range:          {low['name']} to {high['name']}  ({high['pitch'] - low['pitch']} semitones)")
    print(f"  Below / above middle C: {left} / {len(notes) - left}")
    common = Counter(n["name"] for n in notes).most_common(5)
    print(f"  Most played:    " + ", ".join(f"{name} x{count}" for name, count in common))

    vels = [n["velocity"] for n in notes]
    avg_v = statistics.mean(vels)
    spread = statistics.pstdev(vels)
    print(f"\nDynamics")
    print(f"  Average velocity {avg_v:.0f} (~{dynamic_marking(avg_v)}), range {min(vels)}-{max(vels)}")
    if spread < 8:
        print(f"  Very even touch (spread {spread:.0f}). Good for scales; add more shape in pieces.")
    elif spread < 18:
        print(f"  Moderate variation in volume (spread {spread:.0f}).")
    else:
        print(f"  Large variation in volume (spread {spread:.0f}). Intended dynamics, or uneven fingers?")

    durs = [n["duration"] for n in notes]
    print(f"\nArticulation")
    print(f"  Average note held {statistics.mean(durs):.2f}s (shortest {min(durs):.2f}s, longest {max(durs):.2f}s)")

    if len(groups) < 3:
        print("\nTiming: too few notes to judge rhythm.")
        return
    onsets = [g[0]["start"] for g in groups]
    gaps = [b - a for a, b in zip(onsets, onsets[1:])]
    median_gap = statistics.median(gaps)
    cv = statistics.pstdev(gaps) / statistics.mean(gaps)
    print(f"\nTiming")
    print(f"  Typical gap between notes: {median_gap:.2f}s  (~{60 / median_gap:.0f} notes per minute)")
    evenness = "very even" if cv < 0.10 else "fairly even" if cv < 0.20 else "uneven"
    print(f"  Rhythm evenness: {evenness} (variation {cv:.0%}). Most meaningful for scales and exercises.")
    pauses = [
        f"    {onsets[i]:6.2f}s  {gap:.2f}s pause before {chord_label(groups[i + 1])}"
        for i, gap in enumerate(gaps) if gap > 2 * median_gap and gap > 0.3
    ]
    if pauses:
        print(f"  Possible hesitations ({len(pauses)}):")
        show_limited(pauses)


# ---------------------------------------------------------------- compare two takes

def align(ref, take):
    """Longest-common-subsequence on pitch order. Returns matched (ref_idx, take_idx) pairs."""
    a = [n["pitch"] for n in ref]
    b = [n["pitch"] for n in take]
    dp = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i in range(len(a) - 1, -1, -1):
        for j in range(len(b) - 1, -1, -1):
            dp[i][j] = dp[i + 1][j + 1] + 1 if a[i] == b[j] else max(dp[i + 1][j], dp[i][j + 1])
    pairs, i, j = [], 0, 0
    while i < len(a) and j < len(b):
        if a[i] == b[j]:
            pairs.append((i, j))
            i += 1
            j += 1
        elif dp[i + 1][j] >= dp[i][j + 1]:
            i += 1
        else:
            j += 1
    return pairs


def compare(ref_path, take_path, notes_only=False):
    # Flatten chord groups (low to high) so a chord's notes line up in the same order in both takes.
    ref = [n for g in group_onsets(load_notes(ref_path)) for n in g]
    take = [n for g in group_onsets(load_notes(take_path)) for n in g]
    print(f"=== {take_path.stem}  vs reference  {ref_path.stem} ===")
    if not ref or not take:
        print("One of the recordings has no notes.")
        return

    pairs = align(ref, take)
    matched_ref = {i for i, _ in pairs}
    matched_take = {j for _, j in pairs}
    missed = [(i, ref[i]) for i in range(len(ref)) if i not in matched_ref]
    extra = [(j, take[j]) for j in range(len(take)) if j not in matched_take]

    note_score = len(pairs) / (len(ref) + len(extra))
    print(f"\nNotes")
    print(f"  Correct: {len(pairs)}/{len(ref)}   Missed: {len(missed)}   Extra/wrong: {len(extra)}")
    print(f"  Note accuracy: {note_score:.0%}")
    if missed:
        print("  Missed (position in the reference):")
        show_limited([f"    note {i + 1:>3} of {len(ref)}  {n['name']:<4}  ({n['start']:.2f}s)" for i, n in missed])
    if extra:
        print("  Extra or wrong (position in your take):")
        show_limited([f"    note {j + 1:>3} of {len(take)}  {n['name']:<4}  ({n['start']:.2f}s)" for j, n in extra])

    if notes_only:
        print("\nTiming: not checked (--notes-only)")
        print(f"\nScore: {note_score:.0%}  (notes only)")
        return

    if len(pairs) < 2:
        print("\nToo few matching notes to compare timing.")
        return

    # Timing, after allowing for an overall slower or faster tempo.
    (r0, t0), (r1, t1) = pairs[0], pairs[-1]
    ref_span = ref[r1]["start"] - ref[r0]["start"]
    take_span = take[t1]["start"] - take[t0]["start"]
    scale = take_span / ref_span if ref_span > 0 else 1.0
    offsets, off_beat = [], []
    for i, j in pairs:
        expected = take[t0]["start"] + (ref[i]["start"] - ref[r0]["start"]) * scale
        off = take[j]["start"] - expected
        offsets.append(off)
        if abs(off) > TIMING_TOLERANCE:
            when = "late " if off > 0 else "early"
            off_beat.append(f"    {take[j]['start']:6.2f}s  {take[j]['name']:<4} {when} by {abs(off) * 1000:.0f} ms")

    timing_score = 1 - len(off_beat) / len(pairs)
    print(f"\nTiming")
    if ref_span > 0:
        speed = 1 / scale
        feel = "about the same speed" if abs(speed - 1) < 0.05 else "faster" if speed > 1 else "slower"
        print(f"  Your tempo is {speed:.0%} of the reference ({feel}).")
    print(f"  Average timing error: {statistics.mean(abs(o) for o in offsets) * 1000:.0f} ms")
    print(f"  On time (within {TIMING_TOLERANCE * 1000:.0f} ms): {timing_score:.0%}")
    if off_beat:
        print("  Notes off the beat:")
        show_limited(off_beat)

    vel_diff = statistics.mean(take[j]["velocity"] - ref[i]["velocity"] for i, j in pairs)
    print(f"\nDynamics")
    if abs(vel_diff) < 8:
        print("  Overall volume matches the reference.")
    else:
        print(f"  You played {'louder' if vel_diff > 0 else 'softer'} than the reference "
              f"(by {abs(vel_diff):.0f} velocity on average).")

    overall = 0.6 * note_score + 0.4 * timing_score
    print(f"\nOverall score: {overall:.0%}  (60% notes, 40% timing)")


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description="Analyze or compare piano recordings")
    ap.add_argument("recording", nargs="?", help="recording name or path (default: most recent)")
    ap.add_argument("--list", action="store_true", help="list saved recordings")
    ap.add_argument("--compare", nargs=2, metavar=("REFERENCE", "ATTEMPT"),
                    help="grade ATTEMPT against REFERENCE")
    ap.add_argument("--notes-only", action="store_true",
                    help="with --compare: only check the notes, ignore timing and tempo")
    args = ap.parse_args()

    if args.list:
        list_recordings()
    elif args.compare:
        compare(find_recording(args.compare[0]), find_recording(args.compare[1]), args.notes_only)
    else:
        analyze(find_recording(args.recording))


if __name__ == "__main__":
    main()
