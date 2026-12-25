"""
Practice coach: a metronome, guided practice with feedback, and a trouble-spot finder that learns
from every attempt which parts of a piece keep going wrong, and why.

Commands:
    python practice_coach.py metronome --bpm 80 --beats 3      # just a metronome (Ctrl+C to stop)
    python practice_coach.py practice song_ref                 # play along with the metronome, get graded
    python practice_coach.py practice song_ref --bpm 60 --measures 5-8 --hand left
    python practice_coach.py practice song_ref --no-metronome  # your own pace: checks notes and pauses only
    python practice_coach.py trouble song_ref                  # what keeps going wrong, and how to fix it
    python practice_coach.py patterns song_ref                 # across all your runs: what trips you up, and where
    python practice_coach.py drill song_ref                    # loop your worst spot, faster as you get it right

Every attempt is saved in recordings/ and logged in recordings/practice_log.json. The more you
practice, the better the coach knows your trouble spots.

Works best with references made by sheet_to_reference.py, which know the measure numbers, beats
and which hand plays each note. Other references (e.g. recorded with midi_recorder.py) are split
into 8-note "sections" and are practiced without the metronome.
"""

import argparse
import json
import math
import statistics
import struct
import tempfile
import time
import wave
from bisect import bisect_right
from collections import Counter, defaultdict
from datetime import datetime
from pathlib import Path

import mido

from analyze_recordings import align, find_recording, group_onsets
from midi_recorder import RECORDINGS_DIR, choose_port, events_to_notes, is_note_off, is_note_on
from midi_recorder import save as save_take

LOG_PATH = RECORDINGS_DIR / "practice_log.json"
TIMING_TOLERANCE = 0.10  # more than 100 ms off the click counts as early/late
MAX_LAG = 0.12           # a steady delay up to this much is audio latency, not your mistake
DRIFT_MS = 60            # average offset in a measure that counts as rushing/dragging
SECTION_SIZE = 8         # references without measures are split into sections of this many notes/chords
SILENCE_STOP = 4.0       # without the metronome, recording stops after this much silence
CLEAN = 0.90             # drill: a run scoring at least this, with no pauses, is "clean"
CLEAN_RUNS = 3           # clean runs in a row before the tempo goes up
TEMPO_STEP = 5
MIN_BPM = 40
RECENT = 10              # trouble analysis uses this many recent attempts
ERROR_WEIGHT = {"missed": 1.0, "wrong": 1.0, "extra": 0.5, "hesitation": 1.5, "late": 0.5, "early": 0.5}
IGNORED = ("clock", "active_sensing")


# ---------------------------------------------------------------- metronome

def make_click_files():
    """Write two short click sounds (high = first beat of the bar) to the temp folder."""
    folder = Path(tempfile.gettempdir()) / "piano_coach_clicks"
    folder.mkdir(exist_ok=True)
    files = {}
    for kind, freq in (("accent", 1760), ("beat", 1175)):
        path = folder / f"{kind}.wav"
        if not path.exists():
            rate = 44100
            samples = (0.8 * math.exp(-i / (rate * 0.006)) * math.sin(2 * math.pi * freq * i / rate)
                       for i in range(int(rate * 0.035)))
            with wave.open(str(path), "wb") as w:
                w.setnchannels(1)
                w.setsampwidth(2)
                w.setframerate(rate)
                w.writeframes(b"".join(struct.pack("<h", int(32767 * s)) for s in samples))
        files[kind] = str(path)
    return files


class Clicker:
    def __init__(self, sound=True):
        self.winsound = None
        if sound:
            try:
                import winsound
                self.winsound = winsound
                self.files = make_click_files()
            except ImportError:
                print("(No click sound on this computer; showing the beat on screen only.)")

    def click(self, accent):
        if self.winsound:
            ws = self.winsound
            ws.PlaySound(self.files["accent" if accent else "beat"],
                         ws.SND_FILENAME | ws.SND_ASYNC | ws.SND_NODEFAULT)


def wait_until(t):
    while (left := t - time.perf_counter()) > 0:
        time.sleep(left - 0.002 if left > 0.003 else 0)


def run_metronome(bpm, beats, sound):
    clicker = Clicker(sound)
    spb = 60 / bpm
    print(f"Metronome: {bpm:g} BPM, {beats} beats per bar. Ctrl+C to stop.")
    start = time.perf_counter()
    k = 0
    try:
        while True:
            wait_until(start + k * spb)
            beat = k % beats
            clicker.click(beat == 0)
            print("\r  " + " ".join(str(i + 1) if i == beat else "." for i in range(beats)) + " ", end="", flush=True)
            k += 1
    except KeyboardInterrupt:
        print("\nStopped.")


# ---------------------------------------------------------------- reference

def parse_range(text):
    start, _, end = text.partition("-")
    return int(start), int(end or start)


def load_reference(name, spots=None, hand=None):
    """Load a reference, optionally just a range of measures and/or one hand, ready for grading."""
    path = find_recording(name)
    data = json.loads(path.read_text())
    notes = [dict(n) for n in data["notes"]]
    if not notes:
        raise SystemExit("That reference has no notes.")
    has_measures = all(n.get("measure") is not None for n in notes)
    ref = {
        "name": path.stem,
        "unit": "measure" if has_measures else "section",
        "has_beats": has_measures and all("beat" in n for n in notes) and bool(data.get("measures")),
        "bpm": data.get("bpm"),
        "qpm": data.get("quarters_per_measure", 4.0),
        "measures": data.get("measures", []),
        "hand": hand,
        "range": f"{spots[0]}-{spots[1]}" if spots else None,
        "key_sharps": data.get("key_sharps", 0),         # for drawing the sheet music
        "time_signature": data.get("time_signature"),
        "markings": data.get("markings", []),            # dynamics, hairpins, text, pedal, slurs
        "pedal": data.get("pedal", []),                  # [[down, up], ...] seconds, for playback
    }
    ref["beats_per_bar"] = max(1, round(ref["qpm"]))

    for n in notes:
        n.setdefault("hand", "left" if n["pitch"] < 60 else "right")  # recorded references: guess by middle C
    groups = group_onsets(notes)
    for k, g in enumerate(groups):
        for n in g:
            n["_chord"] = len(g) > 1
            if not has_measures:
                n["measure"] = k // SECTION_SIZE + 1
    notes = [n for g in groups for n in g]  # playing order, chords low to high
    ref["hands"] = sorted({n["hand"] for n in notes})
    ref["all_spots"] = sorted({n["measure"] for n in notes})

    if hand:
        notes = [n for n in notes if n["hand"] == hand]
        if not notes:
            raise SystemExit(f"No '{hand}' notes in {path.stem}. It has: {', '.join(ref['hands'])}")
    if spots:
        run = []
        for n in notes:
            if spots[0] <= n["measure"] <= spots[1]:
                run.append(n)
            elif run:
                break  # with repeats a measure can come round again; use the first time through
        if not run:
            raise SystemExit(f"No notes in {ref['unit']}s {ref['range']}.")
        notes = run

    if ref["has_beats"]:
        bars, qpm = ref["measures"], ref["qpm"]
        starts = [b["beat"] for b in bars]

        def bar_of(beat):
            return max(0, bisect_right(starts, beat + 1e-6) - 1)

        def pickup(i):  # a short first bar starts part-way through a full bar
            return qpm - bars[i]["length"] if i == 0 and bars[i]["length"] < qpm - 1e-6 else 0.0

        i0, i1 = bar_of(notes[0]["beat"]), bar_of(notes[-1]["beat"])
        ref["start_beat"] = bars[i0]["beat"] - pickup(i0)
        ref["end_beat"] = bars[i1]["beat"] + bars[i1]["length"]
        ref["bar_number"] = lambda beat: bars[bar_of(beat)]["number"]
        for n in notes:
            i = bar_of(n["beat"])
            n["_beat"] = round(n["beat"] - bars[i]["beat"] + 1 + pickup(i), 2)
            n["_pos"] = f"measure {n['measure']}, beat {n['_beat']:g}"
    else:
        for n in notes:
            n["_beat"] = None
            n["_pos"] = f"{ref['unit']} {n['measure']}, {n['start']:.1f}s"

    ref["notes"] = notes
    ref["notes_per_spot"] = Counter(n["measure"] for n in notes)
    return ref


def spot_label(ref, spot):
    return f"{ref['unit'].capitalize()} {spot}"


def compress(nums):
    """[1, 2, 3, 5, 7, 8] -> '1-3, 5, 7-8'"""
    parts, run = [], []
    for n in sorted(nums):
        if run and n == run[-1] + 1:
            run.append(n)
            continue
        if run:
            parts.append(f"{run[0]}-{run[-1]}" if len(run) > 1 else str(run[0]))
        run = [n]
    if run:
        parts.append(f"{run[0]}-{run[-1]}" if len(run) > 1 else str(run[0]))
    return ", ".join(parts)


# ---------------------------------------------------------------- recording

def print_beat(beat, beats_per_bar, counting_in, measure):
    """Default beat display for the command line."""
    if counting_in:
        print(f"{'  count-in: ' if beat == 1 else ''}{beat} ", end="", flush=True)
    elif beat == 1:
        print(f"\r  {f'measure {measure}' if measure is not None else '(finish)':<30}", end="", flush=True)


def stopped(stop):
    return stop is not None and stop.is_set()


def record_with_metronome(ref, port_name, bpm, count_in_bars, clicker, on_beat=None, stop=None, on_note=None):
    """Count in, then click along while recording. Returns (events, time of the first downbeat).

    on_beat(beat, beats_per_bar, counting_in, measure) runs on every click (default: print it).
    on_note(msg) runs for every message from the keyboard as it arrives (e.g. to light up keys).
    Setting the `stop` event (a threading.Event) ends the recording early.
    """
    spb = 60 / bpm
    bpb = ref["beats_per_bar"]
    count_in = count_in_bars * bpb
    zero = count_in * spb
    end = zero + (ref["end_beat"] - ref["start_beat"]) * spb + bpb * spb  # one spare bar at the end
    events = []
    if on_beat is None:
        print(f"\n{bpm:g} BPM. Listen to the {count_in_bars}-bar count-in, then play. Ctrl+C stops early.")
        on_beat = print_beat
    with mido.open_input(port_name) as port:
        for _ in port.iter_pending():
            pass
        t0 = time.perf_counter()
        k = 0
        try:
            while (now := time.perf_counter() - t0) < end and not stopped(stop):
                if now >= k * spb:
                    if clicker:
                        clicker.click(k % bpb == 0)
                    beat = ref["start_beat"] + (k - count_in)
                    measure = ref["bar_number"](beat) if k >= count_in and beat < ref["end_beat"] else None
                    on_beat(k % bpb + 1, bpb, k < count_in, measure)
                    k += 1
                for msg in port.iter_pending():
                    if msg.type not in IGNORED:
                        events.append((time.perf_counter() - t0, msg))
                        if on_note:
                            on_note(msg)
                time.sleep(0.0005)
        except KeyboardInterrupt:
            print("\n  Stopped early.", end="")
    if on_beat is print_beat:
        print()
    return events, zero


def record_free(port_name, expected_notes, on_status=None, stop=None, on_note=None):
    """Record from your first note until a few seconds of silence (longer if notes are still to come).

    on_status(text) is told when recording starts (default: print it). on_note(msg) runs for every
    message from the keyboard as it arrives. Setting `stop` ends it.
    """
    events, held, played = [], set(), 0
    say = on_status or (lambda text: print("  " + text))
    say(f"Play when you're ready. Recording starts on your first note and stops "
        f"{SILENCE_STOP:g} s after you stop playing.")
    with mido.open_input(port_name) as port:
        for _ in port.iter_pending():
            pass
        start = last = None
        try:
            while not stopped(stop):
                for msg in port.iter_pending():
                    if msg.type in IGNORED or (start is None and not is_note_on(msg)):
                        continue
                    now = time.perf_counter()
                    if start is None:
                        start = now
                        say("Recording...")
                    events.append((now - start, msg))
                    if on_note:
                        on_note(msg)
                    last = now
                    if is_note_on(msg):
                        held.add(msg.note)
                        played += 1
                    elif is_note_off(msg):
                        held.discard(msg.note)
                if start is not None and not held:
                    # A rest in the music isn't the end: wait twice as long until enough notes are played.
                    patience = SILENCE_STOP if played >= expected_notes * 0.9 else 2 * SILENCE_STOP
                    if time.perf_counter() - last > patience:
                        break
                time.sleep(0.001)
        except KeyboardInterrupt:
            print("  Stopped.")
    return events


# ---------------------------------------------------------------- grading

def grade(ref, take_notes, bpm=None):
    """Compare a take with the reference. With bpm, timing is checked against the metronome."""
    rnotes = ref["notes"]
    take = [n for g in group_onsets(take_notes) for n in g]
    pairs = align(rnotes, take)  # notes played in the right order
    events = []

    def event(rn, kind, **extra):
        # ref_start + ref_pitch identify the note in the score (the app colors it on the sheet music).
        events.append({"spot": rn["measure"], "hand": rn["hand"], "pos": rn["_pos"],
                       "beat": rn["_beat"], "kind": kind, "ref_start": rn["start"], "ref_pitch": rn["pitch"],
                       **extra})

    # Where each note should have been played: on the beat grid with the metronome, otherwise at
    # your own average tempo (so only sudden pauses stand out).
    expected = None
    grid = bpm is not None and ref["has_beats"]
    if grid:
        spb = 60 / bpm

        def expected(i):
            return (rnotes[i]["beat"] - ref["start_beat"]) * spb
    elif len(pairs) >= 2:
        (r0, t0), (r1, t1) = pairs[0], pairs[-1]
        span = rnotes[r1]["start"] - rnotes[r0]["start"]
        scale = (take[t1]["start"] - take[t0]["start"]) / span if span > 0 else 1.0

        def expected(i):
            return take[t0]["start"] + (rnotes[i]["start"] - rnotes[r0]["start"]) * scale

    # Hands are rarely exactly together, so a right note can come slightly out of order. Accept an
    # unmatched note if the same key was played within 0.3 s of where it belonged.
    used_i, used_j = {i for i, _ in pairs}, {j for _, j in pairs}
    rescued = []
    if expected and pairs:
        matched_i = [i for i, _ in pairs]

        def local_time(i):  # when note i was due, judging by the right notes around it
            k = bisect_right(matched_i, i)
            before, after = (pairs[k - 1] if k else None), (pairs[k] if k < len(pairs) else None)
            if before and after and expected(after[0]) > expected(before[0]):
                f = (expected(i) - expected(before[0])) / (expected(after[0]) - expected(before[0]))
                return take[before[1]]["start"] + f * (take[after[1]]["start"] - take[before[1]]["start"])
            anchor = before or after
            return take[anchor[1]]["start"] + expected(i) - expected(anchor[0])

        for i in range(len(rnotes)):
            if i in used_i:
                continue
            due = local_time(i)
            near = [j for j in range(len(take)) if j not in used_j
                    and take[j]["pitch"] == rnotes[i]["pitch"] and abs(take[j]["start"] - due) < 0.3]
            if near:
                j = min(near, key=lambda j: abs(take[j]["start"] - due))
                rescued.append((i, j))
                used_i.add(i)
                used_j.add(j)
    all_pairs = sorted(pairs + rescued)

    # Notes: look at each stretch between correctly played notes. A missed note and an extra note
    # in the same stretch are one wrong note (e.g. F# played instead of F).
    unpaired_extra = 0
    bounds = [(-1, -1)] + pairs + [(len(rnotes), len(take))]
    for (i0, j0), (i1, j1) in zip(bounds, bounds[1:]):
        missed = [i for i in range(i0 + 1, i1) if i not in used_i]
        extra = [j for j in range(j0 + 1, j1) if j not in used_j]
        for i, j in zip(missed, extra):
            event(rnotes[i], "wrong", expected=rnotes[i]["name"], played=take[j]["name"],
                  diff=take[j]["pitch"] - rnotes[i]["pitch"])
        for i in missed[len(extra):]:
            event(rnotes[i], "missed", note=rnotes[i]["name"], in_chord=rnotes[i]["_chord"])
        for j in extra[len(missed):]:
            event(rnotes[max(i0, 0)], "extra", note=take[j]["name"])
            unpaired_extra += 1
    note_score = len(all_pairs) / (len(rnotes) + unpaired_extra)

    # Hesitations: a gap much longer than written, in either mode.
    hesitations, paused_at = 0, set()
    if expected and len(pairs) >= 2:
        prev = pairs[0]
        for i, j in pairs[1:]:
            pi, pj = prev
            if rnotes[i]["start"] - rnotes[pi]["start"] <= 0.05:
                continue  # another note of the same chord
            written = expected(i) - expected(pi)
            actual = take[j]["start"] - take[pj]["start"]
            if actual - written > 0.3 and actual > 1.6 * written:
                event(rnotes[i], "hesitation", note=rnotes[i]["name"], ms=round((actual - written) * 1000))
                hesitations += 1
                paused_at.add(rnotes[i]["start"])
            prev = (i, j)

    # Timing against the click (metronome mode only).
    lag, timing_score, spot_offsets = 0.0, None, {}
    if grid and all_pairs:
        offsets = [take[j]["start"] - expected(i) for i, j in all_pairs]
        lag = min(max(statistics.median(offsets), 0.0), MAX_LAG)
        per_spot, bad = defaultdict(list), 0
        for (i, j), off in zip(all_pairs, offsets):
            if rnotes[i]["start"] in paused_at:
                bad += 1  # already reported as a pause
                continue
            adj = off - lag
            per_spot[rnotes[i]["measure"]].append(adj)
            if abs(adj) > TIMING_TOLERANCE:
                bad += 1
                event(rnotes[i], "late" if adj > 0 else "early", note=rnotes[i]["name"], ms=round(abs(adj) * 1000))
        timing_score = 1 - bad / len(all_pairs)
        spot_offsets = {s: round(statistics.mean(v) * 1000) for s, v in per_spot.items() if len(v) >= 2}

    score = note_score if timing_score is None else 0.6 * note_score + 0.4 * timing_score
    return {
        "score": score, "note_score": note_score, "timing_score": timing_score,
        "correct": len(all_pairs), "total": len(rnotes), "events": events, "lag": lag,
        "spot_offsets": spot_offsets, "hesitations": hesitations,
        "notes_per_spot": dict(ref["notes_per_spot"]),
        "last_matched": all_pairs[-1][0] if all_pairs else -1,
    }


def truncate_reference(ref, upto):
    """The reference up to note index `upto` (plus the rest of that chord), for attempts stopped part-way."""
    notes = ref["notes"]
    while upto + 1 < len(notes) and notes[upto + 1]["start"] - notes[upto]["start"] <= 0.05:
        upto += 1
    part = dict(ref)
    part["notes"] = notes[:upto + 1]
    part["notes_per_spot"] = Counter(n["measure"] for n in part["notes"])
    return part


def describe(e):
    k = e["kind"]
    if k == "wrong":
        return f"played {e['played']} instead of {e['expected']}  ({e['pos']})"
    if k == "missed":
        return f"missed {e['note']}{' in the chord' if e.get('in_chord') else ''}  ({e['pos']})"
    if k == "extra":
        return f"extra note {e['note']}  (around {e['pos']})"
    if k == "hesitation":
        return f"paused {e['ms']} ms too long before {e['note']}  ({e['pos']})"
    return f"{e['note']} {k} by {e['ms']} ms  ({e['pos']})"


def print_report(ref, res):
    timing = f", timing {res['timing_score']:.0%} on the beat" if res["timing_score"] is not None else ""
    print(f"\nScore: {res['score']:.0%}   (notes {res['note_score']:.0%}: {res['correct']}/{res['total']} right{timing})")
    if res["lag"] >= 0.03:
        print(f"  You play about {res['lag'] * 1000:.0f} ms behind the click overall. Part of that is "
              "audio delay, so it isn't counted against you.")

    by_spot = defaultdict(list)
    for e in res["events"]:
        by_spot[e["spot"]].append(e)
    problem_spots = []
    for spot in sorted(res["notes_per_spot"]):
        evs = by_spot.get(spot, [])
        drift = res["spot_offsets"].get(spot, 0)
        if not evs and abs(drift) < DRIFT_MS:
            continue
        problem_spots.append(spot)
        print(f"\n  {spot_label(ref, spot)}")
        main = [e for e in evs if e["kind"] not in ("late", "early")]
        for e in main[:5]:
            print(f"    - {describe(e)}")
        if len(main) > 5:
            print(f"    - ... and {len(main) - 5} more")
        late = sum(e["kind"] == "late" for e in evs)
        early = sum(e["kind"] == "early" for e in evs)
        if late or early or abs(drift) >= DRIFT_MS:
            feel = "rushing" if drift <= -DRIFT_MS else "dragging" if drift >= DRIFT_MS else "uneven"
            print(f"    - timing {feel}: {late} late, {early} early (average {drift:+d} ms)")

    clean = [s for s in res["notes_per_spot"] if s not in problem_spots]
    if not problem_spots:
        print("\n  No problems found. Well played!")
    elif clean:
        print(f"\n  Clean {ref['unit']}s: {compress(clean)}")


# ---------------------------------------------------------------- practice log

def load_log():
    if not LOG_PATH.exists():
        return {}
    try:
        return json.loads(LOG_PATH.read_text())
    except json.JSONDecodeError:
        raise SystemExit(f"{LOG_PATH} is damaged. Fix or delete it to start a fresh log.")


def log_attempt(ref, res, bpm, mode, take_name):
    log = load_log()
    log.setdefault(ref["name"], []).append({
        "time": datetime.now().isoformat(timespec="seconds"),
        "mode": mode, "bpm": bpm, "hand": ref["hand"], "range": ref["range"],
        "score": round(res["score"], 3), "note_score": round(res["note_score"], 3),
        "timing_score": None if res["timing_score"] is None else round(res["timing_score"], 3),
        "hesitations": res["hesitations"],
        "partial": res.get("partial", False),
        "notes_per_spot": {str(k): v for k, v in res["notes_per_spot"].items()},
        "spot_offsets": {str(k): v for k, v in res["spot_offsets"].items()},
        "events": res["events"],
        "take": take_name,
    })
    RECORDINGS_DIR.mkdir(exist_ok=True)
    LOG_PATH.write_text(json.dumps(log, indent=1))


def run_attempt(ref, port_name, bpm, metronome, count_in, clicker, mode, on_beat=None, on_status=None, stop=None,
                on_note=None):
    """Record one attempt, grade it and log it. Returns (result, take name), or (None, None) if nothing was played."""
    if metronome:
        events, zero = record_with_metronome(ref, port_name, bpm, count_in, clicker, on_beat, stop, on_note)
    else:
        events, zero = record_free(port_name, len(ref["notes"]), on_status, stop, on_note), 0.0
    take_notes = events_to_notes(events)
    if not take_notes:
        if on_status is None:
            print("Nothing was played, so there's nothing to grade.")
        return None, None
    for n in take_notes:  # times relative to the first downbeat
        n["start"] -= zero
        n["end"] -= zero
    take_name = f"{ref['name'].removesuffix('_ref')}_{mode}_{datetime.now():%Y%m%d_%H%M%S}"
    save_take(events, take_name, verbose=False)
    res = grade(ref, take_notes, bpm if metronome else None)
    if stopped(stop):
        # Stopped part-way: grade only up to where you got, so the rest doesn't count as "missed".
        if res["last_matched"] < 0:
            return None, None
        ref = truncate_reference(ref, res["last_matched"])
        res = grade(ref, take_notes, bpm if metronome else None)
        res["partial"] = True
    log_attempt(ref, res, bpm if metronome else None, mode, take_name)
    return res, take_name


# ---------------------------------------------------------------- trouble spots

def spot_stats(attempts):
    """Add up what went wrong in each measure over recent attempts (recent ones count more)."""
    stats = defaultdict(lambda: {"notes": 0.0, "errors": 0.0, "attempts": 0, "bad_attempts": 0,
                                 "kinds": Counter(), "subs": Counter(), "missed": Counter(), "chord_missed": 0,
                                 "hes": Counter(), "hes_start": 0, "hands": Counter(), "drift": []})
    for age, a in enumerate(reversed(attempts)):
        w = 0.85 ** age
        for spot, count in a["notes_per_spot"].items():
            stats[int(spot)]["notes"] += w * count
            stats[int(spot)]["attempts"] += 1
        hit = set()
        for e in a["events"]:
            s, k = stats[e["spot"]], e["kind"]
            s["errors"] += w * ERROR_WEIGHT[k]
            s["kinds"][k] += 1
            if a.get("hand") is None:  # only attempts with both hands say which hand is weaker
                s["hands"][e["hand"]] += 1
            hit.add(e["spot"])
            if k == "wrong":
                s["subs"][(e["expected"], e["played"], e["diff"])] += 1
            elif k == "missed":
                s["missed"][e["note"]] += 1
                s["chord_missed"] += bool(e.get("in_chord"))
            elif k == "hesitation":
                s["hes"][e["pos"]] += 1
                s["hes_start"] += e.get("beat") == 1
        for spot in hit:
            stats[spot]["bad_attempts"] += 1
        for spot, ms in a.get("spot_offsets", {}).items():
            stats[int(spot)]["drift"].append(ms)
    for s in stats.values():
        s["rate"] = s["errors"] / s["notes"] if s["notes"] else 0.0
    return stats


def ranked_spots(stats):
    return sorted((sp for sp, s in stats.items() if s["bad_attempts"] and s["rate"] >= 0.05),
                  key=lambda sp: -stats[sp]["rate"])


def pauses_at_start(s):
    return s["kinds"]["hesitation"] and s["hes_start"] >= s["kinds"]["hesitation"] / 2


def diagnose(s, unit, hands):
    """Turn the error pattern in one measure into likely causes and what to do about them."""
    tips, k = [], s["kinds"]
    if s["subs"]:
        (expected, played, diff), cnt = s["subs"].most_common(1)[0]
        if abs(diff) == 12:
            why = "Right note, wrong octave: check where your hand is."
        elif abs(diff) == 1:
            why = "One key off: check for a sharp, flat or natural, and the key signature."
        elif abs(diff) == 2:
            why = "The neighboring key: usually a fingering slip. Pick one fingering and use it every time."
        else:
            why = "Re-read this spot in the score; it may have been learned wrong."
        habit = " It has become a habit, so fix it before speeding up." if cnt >= 2 and cnt >= s["attempts"] / 2 else ""
        tips.append(f"Plays {played} instead of {expected} ({cnt}x). {why}{habit}")
    missed = sum(s["missed"].values())
    if missed:
        note, cnt = s["missed"].most_common(1)[0]
        if s["chord_missed"] >= missed / 2:
            tips.append(f"Chord notes get dropped (most often {note}, {cnt}x). Practice the chord shape on its own: "
                        "place all fingers, press together, release, repeat.")
        else:
            tips.append(f"Notes get skipped (most often {note}, {cnt}x). Slow down and name each note as you play it.")
    if k["hesitation"]:
        if pauses_at_start(s):
            tips.append(f"You pause going into this {unit} ({k['hesitation']}x). That's usually a hand-position change "
                        f"or not reading ahead: practice the end of the previous {unit} into the start of this one.")
        else:
            pos, cnt = s["hes"].most_common(1)[0]
            tips.append(f"You pause before {pos} ({cnt}x). Find what makes that note hard (a stretch, a jump, "
                        "a fingering) and practice just that move.")
    drift = statistics.mean(s["drift"]) if s["drift"] else 0
    if drift <= -DRIFT_MS:
        tips.append(f"You rush here (about {-drift:.0f} ms early). Count out loud, or set the metronome slower.")
    elif drift >= DRIFT_MS:
        tips.append(f"You slow down here (about {drift:.0f} ms late), a sign it isn't secure yet. "
                    "Practice it slower until it's even, then speed up.")
    elif k["late"] + k["early"] >= 3:
        tips.append("The timing is uneven here. Practice it with the metronome at a slower tempo.")
    if k["extra"] >= 2:
        tips.append(f"Extra notes ({k['extra']}x): fingers brushing nearby keys. Keep them close to the keys.")
    total = sum(s["hands"].values())
    if len(hands) > 1 and total >= 3:
        hand, cnt = s["hands"].most_common(1)[0]
        if cnt >= 0.75 * total and hand in ("left", "right"):
            tips.append(f"Most mistakes are in the {hand} hand. Practice the {hand} hand alone first.")
    return tips


def drill_range(spot, s, known):
    start = spot - 1 if pauses_at_start(s) and spot - 1 in known else spot
    return start, spot


def find_trouble(ref):
    """Trouble spots from the practice log, worst first, as data:
    {"attempts": n, "spots": [{"spot", "stats", "tips", "range": (lo, hi)}], "solid": [...], "rates": {spot: rate}}"""
    attempts = load_log().get(ref["name"], [])[-RECENT:]
    stats = spot_stats(attempts)
    spots = [{"spot": sp, "stats": stats[sp], "tips": diagnose(stats[sp], ref["unit"], ref["hands"]),
              "range": drill_range(sp, stats[sp], set(stats))} for sp in ranked_spots(stats)]
    solid = [sp for sp, s in stats.items() if s["attempts"] >= 2 and not s["bad_attempts"]]
    return {"attempts": len(attempts), "spots": spots, "solid": sorted(solid),
            "rates": {sp: s["rate"] for sp, s in stats.items() if s["attempts"]}}


def range_text(lo, hi):
    return str(lo) if lo == hi else f"{lo}-{hi}"


def trouble_report(ref, limit=5, brief=False):
    trouble = find_trouble(ref)
    n = trouble["attempts"]
    if not n:
        print(f"No practice logged for {ref['name']} yet. Start with:\n  python practice_coach.py practice {ref['name']}")
        return
    print(f"\nTrouble spots in {ref['name']} (from your last {n} attempt{'s' * (n > 1)}):")
    if not trouble["spots"]:
        print("  None. Everything has been clean recently. Try it faster!")
        return
    for rank, t in enumerate(trouble["spots"][:limit], 1):
        s = t["stats"]
        print(f"\n {rank}. {spot_label(ref, t['spot'])}  (problems in {s['bad_attempts']} of {s['attempts']} attempts)")
        for tip in t["tips"][:1] if brief else t["tips"]:
            print(f"      - {tip}")
        if not brief:
            print(f"      Drill it:  python practice_coach.py drill {ref['name']} --measures {range_text(*t['range'])}")
    if brief:
        print(f"\n  Full report: python practice_coach.py trouble {ref['name']}")
        print(f"  Fix the worst one: python practice_coach.py drill {ref['name']}")
        return
    if trouble["solid"]:
        print(f"\n  Solid {ref['unit']}s (no problems lately): {compress(trouble['solid'])}")


# ---------------------------------------------------------------- drill

def worst_range(full):
    """The measure range to drill first, plus the main tip for it. Raises SystemExit if there's none."""
    trouble = find_trouble(full)
    if not trouble["attempts"]:
        raise SystemExit("No practice logged yet, so the coach doesn't know your trouble spots. "
                         "Play the piece through once first, or choose the measures yourself.")
    if not trouble["spots"]:
        raise SystemExit("No trouble spots in your recent attempts. Choose the measures yourself, "
                         "or practice the whole piece faster.")
    worst = trouble["spots"][0]
    return worst["range"], (f"Your worst spot is {full['unit']} {worst['spot']}. " + (worst["tips"][0] if worst["tips"] else ""))


class DrillSession:
    """Tempo ladder: CLEAN_RUNS clean runs in a row move the tempo up; struggling twice slows it down."""

    def __init__(self, full, ref, metronome, bpm=None, target=None):
        self.full, self.ref, self.metronome = full, ref, metronome
        self.target = round(target or ref["bpm"] or 100)
        self.resumed = False
        if not bpm:
            last = [a for a in load_log().get(ref["name"], [])
                    if a["mode"] == "drill" and a["range"] == ref["range"] and a["hand"] == ref["hand"] and a["bpm"]]
            bpm = last[-1]["bpm"] if last else max(MIN_BPM, round(self.target * 0.7 / TEMPO_STEP) * TEMPO_STEP)
            self.resumed = bool(last)
        self.bpm = round(min(bpm, self.target))
        self.streak = self.misses = 0
        self.done = False
        lo, hi = parse_range(ref["range"])
        self.lo, self.hi = lo, hi
        self.label = f"{ref['unit']}s {lo}-{hi}" if lo != hi else f"{ref['unit']} {lo}"

    def next_range(self):
        """A slightly bigger range around this one, to connect it to the music around it (or None)."""
        spots = self.full["all_spots"]
        a, b = max(self.lo - 1, spots[0]), min(self.hi + 1, spots[-1])
        return None if (a, b) == (self.lo, self.hi) else (a, b)

    def after_run(self, res):
        """Update the ladder after a graded run. Returns a list of messages for the player."""
        clean = res["score"] >= CLEAN and res["hesitations"] == 0
        messages = []
        if clean:
            self.streak, self.misses = self.streak + 1, 0
            messages.append("Clean!")
        else:
            self.streak = 0
            self.misses += res["score"] < 0.6
            messages += [describe(e) for e in res["events"] if e["kind"] not in ("late", "early")][:3]
            off = sum(e["kind"] in ("late", "early") for e in res["events"])
            if off:
                messages.append(f"{off} note(s) off the beat")
        if self.streak >= CLEAN_RUNS:
            self.streak = 0
            if not self.metronome or self.bpm >= self.target:
                self.done = True
                messages.append(f"You've got {self.label}{f' at {self.bpm} BPM' if self.metronome else ''}!")
            else:
                self.bpm = min(self.target, self.bpm + TEMPO_STEP)
                messages.append(f"Tempo up: {self.bpm} BPM")
        elif self.misses >= 2:
            self.misses = 0
            if self.metronome and self.bpm > MIN_BPM:
                self.bpm = max(MIN_BPM, self.bpm - TEMPO_STEP)
                messages.append(f"Let's slow down a little: {self.bpm} BPM")
        return messages


# ---------------------------------------------------------------- commands

def choose_mode(ref, no_metronome):
    if no_metronome:
        return False
    if not ref["has_beats"]:
        print("This reference has no beat information (it wasn't made with sheet_to_reference.py), "
              "so you'll practice without the metronome.")
        return False
    return True


def cmd_practice(args):
    ref = load_reference(args.reference, parse_range(args.measures) if args.measures else None, args.hand)
    metronome = choose_mode(ref, args.no_metronome)
    bpm = args.bpm or ref["bpm"] or 80
    port = choose_port(args.port)
    clicker = Clicker(not args.silent) if metronome else None
    where = f"{ref['unit']}s {ref['range']}" if ref["range"] else "the whole piece"
    print(f"Practicing {ref['name']}: {where}{', ' + args.hand + ' hand' if args.hand else ''}")
    res, take_name = run_attempt(ref, port, bpm, metronome, args.count_in, clicker, "practice")
    if res:
        print_report(ref, res)
        print(f"\n  (Your take is saved as recordings/{take_name}.mid)")
        trouble_report(load_reference(args.reference), limit=3, brief=True)


def cmd_trouble(args):
    trouble_report(load_reference(args.reference))


def cmd_patterns(args):
    from struggle_finder import print_patterns  # it uses this module, so it's imported here
    print_patterns(load_reference(args.reference))


def cmd_drill(args):
    full = load_reference(args.reference)
    if args.measures:
        lo, hi = parse_range(args.measures)
    else:
        (lo, hi), why = worst_range(full)
        print(why)

    ref = load_reference(args.reference, (lo, hi), args.hand)
    metronome = choose_mode(ref, args.no_metronome)
    session = DrillSession(full, ref, metronome, args.bpm, args.target)
    if session.resumed:
        print(f"Picking up at {session.bpm} BPM, where you left off.")
    port = choose_port(args.port)
    clicker = Clicker(not args.silent) if metronome else None
    print(f"\nDrill: {session.label}{', ' + args.hand + ' hand' if args.hand else ''}"
          + (f", working from {session.bpm} up to {session.target} BPM" if metronome else ""))
    print(f"Get {CLEAN_RUNS} clean runs in a row (score {CLEAN:.0%}+ and no pauses) to move on.")

    while not session.done:
        status = f"{session.bpm} BPM, " if metronome else ""
        try:
            answer = input(f"\n[{status}clean runs {session.streak}/{CLEAN_RUNS}]  Enter = go, q = quit: ")
        except (EOFError, KeyboardInterrupt):
            break
        if answer.strip().lower().startswith("q"):
            break
        res, _ = run_attempt(ref, port, session.bpm, metronome, args.count_in, clicker, "drill")
        if not res:
            continue
        timing = f", timing {res['timing_score']:.0%}" if res["timing_score"] is not None else ""
        print(f"Score {res['score']:.0%}  (notes {res['note_score']:.0%}{timing})")
        for message in session.after_run(res):
            print(f"  {message}")
    if session.done and (nxt := session.next_range()):
        print(f"Next, connect it to the music around it:\n"
              f"  python practice_coach.py drill {full['name']} --measures {range_text(*nxt)}")


def main():
    ap = argparse.ArgumentParser(description="Piano practice coach")
    sub = ap.add_subparsers(dest="command", required=True)

    m = sub.add_parser("metronome", help="just a metronome")
    m.add_argument("--bpm", type=float, default=80)
    m.add_argument("--beats", type=int, default=4, help="beats per bar (first one is accented)")
    m.add_argument("--silent", action="store_true", help="show the beat on screen instead of clicking")

    def common(p):
        p.add_argument("reference", help="reference name, e.g. song_ref")
        p.add_argument("--measures", help="range to practice, e.g. 5-8 (sections for recorded references)")
        p.add_argument("--hand", help="only one hand: right or left")
        p.add_argument("--bpm", type=float, help="metronome tempo (default: the score's tempo)")
        p.add_argument("--no-metronome", action="store_true", help="play at your own pace; checks notes and pauses")
        p.add_argument("--count-in", type=int, default=1, metavar="BARS", help="bars of clicks before you start")
        p.add_argument("--silent", action="store_true", help="show the beat on screen instead of clicking")
        p.add_argument("--port", help="MIDI input port number or part of its name")

    common(sub.add_parser("practice", help="play it once and get feedback per measure"))
    d = sub.add_parser("drill", help="repeat your worst spot, speeding up as you get it right")
    common(d)
    d.add_argument("--target", type=float, help="goal tempo (default: the score's tempo)")
    t = sub.add_parser("trouble", help="show which measures keep going wrong, and why")
    t.add_argument("reference")
    pt = sub.add_parser("patterns", help="across all your runs: what kinds of notes trip you up, where you'll "
                                         "struggle, notes that keep going wrong, and hidden slowdowns")
    pt.add_argument("reference")

    args = ap.parse_args()
    if args.command == "metronome":
        run_metronome(args.bpm, args.beats, not args.silent)
    elif args.command == "practice":
        cmd_practice(args)
    elif args.command == "drill":
        cmd_drill(args)
    elif args.command == "patterns":
        cmd_patterns(args)
    else:
        cmd_trouble(args)


if __name__ == "__main__":
    main()
