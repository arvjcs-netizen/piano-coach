"""
Patterns across your practice runs: what you, in particular, struggle with, and where.

The trouble-spot finder (practice_coach.find_trouble) ranks measures by how often they went wrong
lately. This looks deeper, across up to 30 runs of a piece:

  1. What trips you up. Every note of the piece is tagged with what can make it hard: a big jump,
     a sharp or flat outside the key, a big chord, fast notes, both hands at once, ledger lines...
     Comparing how often each kind of note goes wrong for you finds your personal weak points
     (only differences that are clearly more than chance count).
  2. Where you'll struggle. Each measure gets a risk: what happened there in your runs, plus how
     many of your kinds of hard notes it has. So it also finds passages you haven't practiced much
     yet that will probably give you trouble ("watch out").
  3. Notes that keep going wrong: the exact notes that go wrong in most runs.
  4. Hidden slowdowns. From your recordings: places where you slow down in most runs, even when
     the notes are right. A sign the passage isn't secure yet.
  5. Progress: spots that are getting better, ones that aren't, and where runs tend to stop.

    python practice_coach.py patterns song_ref
"""

import json
import math
import re
import statistics
from collections import Counter, defaultdict
from difflib import SequenceMatcher

import practice_coach as pc
from analyze_recordings import group_onsets
from midi_recorder import RECORDINGS_DIR

MAX_RUNS = 30           # runs looked at (the most recent)
RECENCY = 0.93          # each older run counts a little less
MIN_NOTES = 10          # a kind of note needs this many (weighted) plays, with and without, to be judged
MIN_Z = 2.0             # how clearly a kind of note must stand out (about 95% sure it's not chance)
MIN_LIFT = 1.4          # ...and it must go wrong at least this many times as often as other notes
PRIOR_RUNS = 2          # a measure's predicted risk counts like this many runs of it
SLOW_RATIO = 1.35       # a gap this much longer than your own pace...
SLOW_EXTRA = 0.12       # ...and at least this many seconds longer is a slowdown
CHORD = 0.05

# id: (what it is, short name for one, for several, what to do about it)
FEATURES = {
    "big_jump": ("Jumps of more than an octave", "big jump", "big jumps",
                 "Practice the jump on its own: look at the key you're jumping to first, then move early and "
                 "fast. Play just the two notes back and forth until the landing is sure."),
    "jump": ("Jumps of a 6th up to an octave", "jump", "jumps",
             "Practice the move between the two notes on its own, eyes on the landing key. Keep your hand "
             "relaxed and move from the arm."),
    "accidental": ("Sharps, flats and naturals that aren't in the key signature", "sharp/flat outside the key", "sharps/flats outside the key",
                   "Mark them in your score, and say the note names out loud while you play the passage slowly."),
    "big_chord": ("Chords of 3 or more notes in one hand", "big chord", "big chords",
                  "Practice each chord shape on its own: put all your fingers on the keys first, then press "
                  "them together."),
    "fast": ("Fast notes (16ths or quicker)", "fast note", "fast notes",
             "Practice fast passages in rhythms (long-short, then short-long) and in small groups of notes, "
             "then join the groups up."),
    "together": ("Both hands moving at the same moment", "both hands at once", "both hands at once",
                 "Practice hands separately until each one is easy, then put them together very slowly."),
    "ledger": ("Notes far above or below the staff (ledger lines)", "ledger-line note", "ledger-line notes",
               "Learn a few landmark notes (like C6 and C2) and find these notes from them. Write the names "
               "in if it helps."),
    "after_rest": ("Coming back in after a rest or a long note", "coming in after a rest", "coming in after rests",
                   "Use the rest to look ahead, and move your hand to the next note before it's time to play it."),
    "bar_start": ("The first note of a measure", "measure start", "measure starts",
                  "Read ahead: while you play the end of a measure, look at the start of the next one."),
    "repeated": ("Repeated notes", "repeated note", "repeated notes",
                 "Keep repeated notes light, let the key come only part way up, and keep the rhythm even."),
    "left": ("Left-hand notes", "left hand", "left hand",
             "Give the left hand extra practice on its own. It usually gets less attention than the right."),
    "right": ("Right-hand notes", "right hand", "right hand", "Practice the right hand on its own until it's secure."),
}
KIND_TEXT = {"notes": "mostly wrong or missed notes", "pause": "mostly pauses before them",
             "timing": "mostly early or late"}


def note_key(n):
    return round(n["start"], 3), n["pitch"], n.get("hand")


def describe_feature(f):
    """(label, short name for one, for several, tip) of a feature id like 'big_jump' or 'big_jump@left'."""
    base, _, hand = f.partition("@")
    label, one, many, tip = FEATURES[base]
    if hand:
        return f"{label}, in the {hand} hand", f"{one} ({hand} hand)", f"{many} ({hand} hand)", tip
    return label, one, many, tip


def event_key(e):
    return round(e["ref_start"], 3), e["ref_pitch"], e.get("hand")


# ---------------------------------------------------------------- what makes each note hard

def key_alterations(key_sharps):
    order = "FCGDAEB" if key_sharps > 0 else "BEADGCF"
    return {letter: (1 if key_sharps > 0 else -1) for letter in order[:abs(key_sharps)]}


def alteration(n):
    """(letter, sharps (+) or flats (-)) as the note is written, or None."""
    m = re.fullmatch(r"([A-G])(#{1,2}|b{1,2})?-?\d+", n.get("spelled") or n.get("name") or "")
    if not m:
        return None
    acc = m.group(2) or ""
    return m.group(1), (len(acc) if acc.startswith("#") else -len(acc))


def note_features(ref):
    """{note key: set of feature ids} for every note of the piece (ref = the whole piece)."""
    notes = ref["notes"]
    beats = ref["has_beats"]
    in_key = key_alterations(int(ref.get("key_sharps") or 0))
    two_hands = len({n["hand"] for n in notes}) > 1
    onsets = defaultdict(list)  # hand -> onset times
    for n in notes:
        onsets[n["hand"]].append(n["start"])
    feats = {}
    by_hand = defaultdict(list)
    for n in notes:
        by_hand[n["hand"]].append(n)
    for hand, hand_notes in by_hand.items():
        others = sorted(t for h, ts in onsets.items() if h != hand for t in ts)
        prev, prev_end = None, None
        for g in group_onsets(hand_notes):
            first = g[0]
            when = first["beat"] if beats else first["start"]
            for n in g:
                f = set()
                if two_hands and hand in ("left", "right"):
                    f.add(hand)
                if len(g) >= 3:
                    f.add("big_chord")
                if n["pitch"] >= 84 or n["pitch"] <= 40:
                    f.add("ledger")
                alt = alteration(n)
                if alt and alt[1] != in_key.get(alt[0], 0):
                    f.add("accidental")
                if beats and n.get("_beat") == 1:
                    f.add("bar_start")
                if others:
                    k = _nearest(others, n["start"])
                    if abs(k - n["start"]) <= CHORD:
                        f.add("together")
                if prev is not None:
                    pitches, prev_when = prev
                    leap = min(abs(n["pitch"] - q) for q in pitches)
                    if leap > 12:
                        f.add("big_jump")
                    elif leap >= 8:
                        f.add("jump")
                    if len(g) == 1 and len(pitches) == 1 and n["pitch"] == pitches[0]:
                        f.add("repeated")
                    gap = when - prev_when
                    if gap <= (0.26 if beats else 0.2):
                        f.add("fast")
                    silent = when - prev_end
                    if silent >= (1.0 if beats else 0.6) or gap >= (2.0 if beats else 1.2):
                        f.add("after_rest")
                if two_hands and hand in ("left", "right"):  # also each kind of note in one hand only
                    f |= {f"{x}@{hand}" for x in f if x not in ("left", "right")}
                feats[note_key(n)] = f
            end = max((m["beat"] + (m.get("quarters") or 0.0)) if beats else m["end"] for m in g)
            prev = ([m["pitch"] for m in g], when)
            prev_end = end if prev_end is None else max(prev_end, end)
    return feats


def _nearest(sorted_times, t):
    from bisect import bisect_left
    i = bisect_left(sorted_times, t)
    near = sorted_times[max(0, i - 1):i + 1]
    return min(near, key=lambda x: abs(x - t))


# ---------------------------------------------------------------- your runs

def _run_notes(name, attempt, cache):
    """The notes this run was graded on (its measures and hand; up to where it stopped)."""
    key = (attempt.get("range"), attempt.get("hand"))
    if key not in cache:
        spots = tuple(int(x) for x in attempt["range"].split("-")) if attempt.get("range") else None
        try:
            cache[key] = pc.load_reference(name, spots, attempt.get("hand"))["notes"]
        except (SystemExit, ValueError):
            cache[key] = []
    notes = cache[key]
    if attempt.get("partial"):
        notes = notes[:sum(attempt.get("notes_per_spot", {}).values())]
    return notes


def _load_take(name):
    try:
        return json.loads((RECORDINGS_DIR / f"{name}.json").read_text())["notes"]
    except (OSError, ValueError, KeyError, TypeError):
        return None


def take_gaps(rnotes, take_notes):
    """For each chord/note of the run (by its start in the piece): how much longer than your own pace
    the gap before it was. {start: (extra seconds, ratio)}"""
    take = [n for g in group_onsets(take_notes) for n in g]
    sm = SequenceMatcher(None, [n["pitch"] for n in rnotes], [n["pitch"] for n in take], autojunk=False)
    played = {}
    for i, j, size in sm.get_matching_blocks():
        for k in range(size):
            played[i + k] = take[j + k]["start"]
    groups, cur = [], []
    for i, n in enumerate(rnotes):
        if cur and n["start"] - rnotes[cur[0]]["start"] > CHORD:
            groups.append(cur)
            cur = []
        cur.append(i)
    if cur:
        groups.append(cur)
    points = []
    for g in groups:
        times = [played[i] for i in g if i in played]
        if times:
            points.append((rnotes[g[0]]["start"], min(times)))
    ratios = [(t1 - t0) / (r1 - r0) for (r0, t0), (r1, t1) in zip(points, points[1:]) if r1 - r0 > CHORD and t1 > t0]
    if len(ratios) < 4:
        return {}
    pace = statistics.median(ratios)
    out = {}
    for (r0, t0), (r1, t1) in zip(points, points[1:]):
        written = (r1 - r0) * pace
        if written > CHORD and t1 > t0:
            out[round(r1, 3)] = ((t1 - t0) - written, (t1 - t0) / written)
    return out


# ---------------------------------------------------------------- the analysis

def find_patterns(ref, attempts=None, load_take=_load_take):
    """ref = the whole piece (practice_coach.load_reference(name)). attempts = log entries, oldest first
    (default: the practice log). Returns a dict; see patterns_sections for how it's shown."""
    if attempts is None:
        attempts = pc.load_log().get(ref["name"], [])
    attempts = attempts[-MAX_RUNS:]
    feats = note_features(ref)
    by_key = {note_key(n): n for n in ref["notes"]}
    cache = {}

    # Every note of every run: did it go wrong?
    obs = []  # (weight, key, kinds)
    runs_of_note, bad_runs_of_note = Counter(), Counter()
    subs = defaultdict(Counter)  # key -> what you played instead
    note_kinds = defaultdict(Counter)
    spot_runs = defaultdict(list)  # spot -> [(run index, notes, trouble)] in time order
    stops = Counter()
    slow = defaultdict(list)  # start -> [(extra, ratio)]
    used = 0
    for idx, a in enumerate(attempts):
        w = RECENCY ** (len(attempts) - 1 - idx)
        if a.get("partial") and a.get("notes_per_spot"):
            stops[max(int(s) for s in a["notes_per_spot"])] += 1
        events = [e for e in a.get("events", []) if e["kind"] != "extra"]
        if any("ref_start" not in e for e in events):
            continue  # logged by an older version of the coach
        notes = _run_notes(ref["name"], a, cache)
        if not notes:
            continue
        used += 1
        kinds = defaultdict(set)
        for e in events:
            k = event_key(e)
            kinds[k].add("notes" if e["kind"] in ("wrong", "missed") else
                         "pause" if e["kind"] == "hesitation" else "timing")
            if e["kind"] == "wrong":
                subs[k][e["played"]] += 1
            note_kinds[k][e["kind"]] += 1
        per_spot = defaultdict(lambda: [0, 0])
        for n in notes:
            k = note_key(n)
            obs.append((w, k, kinds.get(k, set())))
            runs_of_note[k] += 1
            bad_runs_of_note[k] += bool(kinds.get(k))
            per_spot[n["measure"]][0] += 1
            per_spot[n["measure"]][1] += bool(kinds.get(k))
        for spot, (count, bad) in per_spot.items():
            spot_runs[spot].append((idx, count, bad))
        take = load_take(a["take"]) if a.get("take") else None
        if take:
            for start, gap in take_gaps(notes, take).items():
                slow[start].append(gap)

    result = {"runs": used, "logged": len(attempts), "played": len(obs), "unit": ref["unit"]}
    if not obs:
        return {**result, "base": 0.0, "weak": [], "passages": [], "watch": [], "repeat": [], "slowdowns": [],
                "improving": [], "stuck": [], "stops": [], "risk": {}}

    # 1. What trips you up. Many things come together (a left-hand bass note is often also a jump, on
    # beat 1, below the staff), so weak points are picked one at a time, most clear-cut first, and
    # each next one only among the notes the ones before don't already explain.
    total_w = sum(w for w, _, _ in obs)
    total_e = sum(w for w, _, k in obs if k)
    base = total_e / total_w
    candidates = sorted({f for fs in feats.values() for f in fs})
    weak, explained, blocked = [], set(), set()
    while len(weak) < 6:
        rest = [(w, feats.get(k, set()), ks) for w, k, ks in obs if not feats.get(k, set()) & explained]
        rest_w = sum(w for w, _, _ in rest)
        rest_e = sum(w for w, _, ks in rest if ks)
        if rest_w < 2 * MIN_NOTES or rest_e < 2.5:
            break
        p_rest = rest_e / rest_w
        found = {}
        for f in candidates:
            if f in blocked:
                continue
            n1 = e1 = 0.0
            kinds = Counter()
            for w, fs, ks in rest:
                if f in fs:
                    n1 += w
                    if ks:
                        e1 += w
                        kinds.update(ks)
            n0, e0 = rest_w - n1, rest_e - e1
            if n1 < MIN_NOTES or n0 < MIN_NOTES or e1 < 2.5 or n1 > 0.9 * rest_w:
                continue
            p1, p0 = e1 / n1, e0 / n0
            z = (p1 - p0) / math.sqrt(max(p_rest * (1 - p_rest), 1e-9) * (1 / n1 + 1 / n0))
            if z < MIN_Z or p1 < MIN_LIFT * p0 or p1 - p0 < 0.04:
                continue
            found[f] = (z, p1, p0, kinds)
        if not found:
            break
        f = max(found, key=lambda x: found[x][0])
        if "@" not in f:  # say which hand when that's nearly as clear (e.g. the jumps that go wrong are left-hand)
            hands = [x for x in (f"{f}@left", f"{f}@right") if x in found and found[x][0] >= 0.9 * found[f][0]]
            if hands:
                f = max(hands, key=lambda x: found[x][0])
        z, p1, p0, kinds = found[f]
        label, one, many, tip = describe_feature(f)
        odds = (_clip(p1) / (1 - _clip(p1))) / (_clip(p0) / (1 - _clip(p0)))
        weak.append({"feature": f, "label": label, "one": one, "many": many, "tip": tip, "rate": p1, "other": p0,
                     "odds": odds, "kind": kinds.most_common(1)[0][0] if kinds else "notes"})
        # Its notes are explained now. Don't offer the same thing for both hands next (that would just
        # be the other hand's notes, under a general name), or one hand's share of a general one.
        explained.add(f)
        b, _, hand = f.partition("@")
        blocked |= {f} | ({b} if hand else {f"{b}@left", f"{b}@right"})
    weak_ids = {x["feature"]: x for x in weak}

    # 2. Risk of every note: how often notes with none of your weak points go wrong, raised for each
    # weak point the note has.
    plain = [(w, bool(ks)) for w, k, ks in obs if not feats.get(k, set()) & weak_ids.keys()]
    plain_w = sum(w for w, _ in plain)
    p_plain = (sum(w for w, bad in plain if bad) + base) / (plain_w + 1) if plain_w else base
    predicted = {}
    for k, f in feats.items():
        odds = _clip(p_plain) / (1 - _clip(p_plain))
        for x in f & weak_ids.keys():
            odds *= weak_ids[x]["odds"]
        predicted[k] = min(0.9, odds / (1 + odds))

    seen_w, bad_w = Counter(), Counter()
    for w, k, ks in obs:
        seen_w[k] += w
        bad_w[k] += w * bool(ks)
    spot_notes = defaultdict(list)
    for n in ref["notes"]:
        spot_notes[n["measure"]].append(note_key(n))
    risk, info = {}, {}
    for spot, keys in spot_notes.items():
        pred = sum(predicted[k] for k in keys) / len(keys)
        seen = sum(seen_w[k] for k in keys)
        bad = sum(bad_w[k] for k in keys)
        prior = PRIOR_RUNS * len(keys)
        risk[spot] = (bad + prior * pred) / (seen + prior)
        runs = spot_runs.get(spot, [])
        info[spot] = {"pred": pred, "runs": len(runs), "bad_runs": sum(1 for _, _, b in runs if b)}

    # Passages: the riskiest measure, grown into its risky neighbors (up to 4 measures). Measures you've
    # practiced and ones you haven't are kept apart.
    line = max(0.12, 1.6 * base)
    spots = ref["all_spots"]
    index = {s: i for i, s in enumerate(spots)}
    risky = {s for s in spots if risk.get(s, 0) >= line
             or (info[s]["runs"] >= 3 and info[s]["bad_runs"] >= 0.75 * info[s]["runs"])}
    practiced = lambda s: info[s]["runs"] >= 2  # noqa: E731
    groups, used = [], set()
    for s in sorted(risky, key=lambda s: -risk[s]):
        if s in used:
            continue
        g = [s]
        used.add(s)
        while len(g) < 4:
            near = [spots[i] for i in (index[g[0]] - 1, index[g[-1]] + 1) if 0 <= i < len(spots)]
            near = [x for x in near if x in risky and x not in used and practiced(x) == practiced(s)]
            if not near:
                break
            x = max(near, key=lambda x: risk[x])
            g.append(x)
            used.add(x)
            g.sort(key=index.get)
        groups.append(g)
    passages, watch = [], []
    for g in groups:
        counts = Counter(x for s in g for k in spot_notes[s] for x in feats.get(k, set()) & weak_ids.keys())
        reasons = [(f"{cnt} {weak_ids[x]['one'] if cnt == 1 else weak_ids[x]['many']}"
                    if x not in ("left", "right") else f"lots of {x}-hand notes")
                   for x, cnt in sorted(counts.items(), key=lambda kv: (-weak_ids[kv[0]]["odds"], -kv[1]))[:3]]
        runs = sorted({r for s in g for r, _, _ in spot_runs.get(s, [])})
        bad_runs = sorted({r for s in g for r, _, b in spot_runs.get(s, []) if b})
        p = {"lo": g[0], "hi": g[-1], "risk": max(risk[s] for s in g), "reasons": reasons,
             "runs": len(runs), "bad_runs": len(bad_runs),
             "expected": sum(predicted[k] for s in g for k in spot_notes[s])}  # mistakes it would likely bring
        (passages if len(runs) >= 2 else watch).append(p)
    passages.sort(key=lambda p: (-p["bad_runs"] / max(1, p["runs"]), -p["risk"]))
    watch = [p for p in watch if p["reasons"]]
    watch.sort(key=lambda p: -p["expected"])
    watch = [p for p in watch if p["expected"] >= 0.4 * watch[0]["expected"]]  # only the clearly hard ones

    # 3. Notes that keep going wrong.
    repeat = []
    for k, bad in bad_runs_of_note.items():
        runs = runs_of_note[k]
        if bad >= 3 and bad / runs >= 0.6 and k in by_key:
            n = by_key[k]
            kind = note_kinds[k].most_common(1)[0][0] if note_kinds[k] else "wrong"
            instead = subs[k].most_common(1)[0][0] if subs[k] else None
            repeat.append({"key": k, "pos": n.get("_pos") or "", "note": n.get("spelled") or n.get("name"),
                           "hand": n.get("hand"), "bad": bad, "runs": runs, "kind": kind, "instead": instead,
                           "spot": n["measure"]})
    repeat.sort(key=lambda r: (-r["bad"] / r["runs"], -r["bad"]))

    # 4. Hidden slowdowns: most runs take noticeably longer than their own pace before this note.
    by_start, paused = {}, Counter()
    for n in ref["notes"]:
        by_start.setdefault(round(n["start"], 3), n)
    for k, kinds in note_kinds.items():
        paused[k[0]] = max(paused[k[0]], kinds["hesitation"])
    slowdowns = []
    for start, gaps in slow.items():
        if len(gaps) < 3 or start not in by_start or paused[start] >= 0.3 * len(gaps):
            continue  # too few runs, or already reported as a pause
        hits = [g for g in gaps if g[1] >= SLOW_RATIO and g[0] >= SLOW_EXTRA]
        if len(hits) >= 0.5 * len(gaps):
            n = by_start[start]
            slowdowns.append({"pos": n.get("_pos") or "", "note": n.get("spelled") or n.get("name"),
                              "spot": n["measure"], "runs": len(hits), "of": len(gaps),
                              "extra": statistics.median(g[0] for g in gaps)})
    slowdowns.sort(key=lambda s: (-s["runs"] / s["of"], -s["extra"]))

    # 5. Getting better, or not: the first half of a measure's runs against the second half.
    improving, stuck = [], []
    for spot, runs in spot_runs.items():
        if len(runs) < 4:
            continue
        half = len(runs) // 2
        rate = lambda rs: sum(b for _, _, b in rs) / max(1, sum(c for _, c, _ in rs))  # noqa: E731
        early, late = rate(runs[:half]), rate(runs[half:])
        if early >= 0.08 and late <= 0.5 * early:
            improving.append(spot)
        elif early >= 0.08 and late >= 0.8 * early:
            stuck.append(spot)
    stop_list = sorted(((s, c) for s, c in stops.items() if c >= 2), key=lambda sc: -sc[1])

    return {**result, "base": base, "weak": weak, "passages": passages, "watch": watch, "repeat": repeat,
            "slowdowns": slowdowns, "improving": sorted(improving), "stuck": sorted(stuck), "stops": stop_list,
            "risk": risk, "line": line}


def _clip(p):
    return min(0.98, max(0.02, p))


# ---------------------------------------------------------------- showing it

def _spots(unit, lo, hi):
    return f"{unit.capitalize()} {lo}" if lo == hi else f"{unit.capitalize()}s {lo}-{hi}"


def _spot_list(unit, spots):
    return f"{unit}{'s' if len(spots) > 1 else ''} {pc.compress(spots)}"


def _note_name(name):
    return (name or "").replace("#", "♯").replace("b", "♭") if name and len(name) > 1 else name


def patterns_sections(pat, ref):
    """[(title, [entry])], entry = {"text", "tip" (or None), "drill": (lo, hi) or None}. Text may use **bold**."""
    unit = ref["unit"]
    out = []
    if pat["runs"] < 2:
        return out
    weak = []
    for x in pat["weak"][:5]:
        weak.append({"text": f"**{x['label']}**: {x['rate']:.0%} go wrong, against {x['other']:.0%} of your "
                             f"other notes ({KIND_TEXT.get(x['kind'], '')}).",
                     "tip": x["tip"], "drill": None})
    if not weak:
        weak.append({"text": "Nothing stands out: your mistakes are spread over all kinds of notes, not one kind "
                             "in particular." if pat["base"] > 0.02 else
                             "Hardly anything goes wrong, so there's no pattern to find. Well done!",
                     "tip": None, "drill": None})
    out.append(("What trips you up", weak))

    entries = []
    for p in pat["passages"][:6]:
        how = f"went wrong in {p['bad_runs']} of {p['runs']} runs" if p["bad_runs"] else \
            f"clean in your {p['runs']} runs, but"
        why = ", ".join(p["reasons"])
        text = f"**{_spots(unit, p['lo'], p['hi'])}**: {how}" + (f". It has {why}." if why and p["bad_runs"]
                                                                   else f" it has {why}." if why else ".")
        entries.append({"text": text, "tip": None, "drill": (p["lo"], p["hi"])})
    if entries:
        out.append(("Where you struggle", entries))

    entries = [{"text": f"**{_spots(unit, p['lo'], p['hi'])}**: {', '.join(p['reasons'])}, the kinds of notes "
                        "that trip you up elsewhere. You haven't practiced it much yet.",
                "tip": None, "drill": (p["lo"], p["hi"])} for p in pat["watch"][:5]]
    if entries:
        out.append(("Watch out: hard for you, not practiced much yet", entries))

    entries = []
    for r in pat["repeat"][:8]:
        what = {"wrong": "wrong", "missed": "missed", "hesitation": "a pause before it",
                "late": "late", "early": "early"}.get(r["kind"], "wrong")
        hand = f" ({r['hand']} hand)" if r["hand"] in ("left", "right") else ""
        text = f"**{r['pos'][:1].upper() + r['pos'][1:]}**: {_note_name(r['note'])}{hand}, {what} in {r['bad']} of " \
               f"{r['runs']} runs."
        if r["instead"] and r["kind"] == "wrong":
            text += f" You usually play {_note_name(r['instead'])}."
        entries.append({"text": text, "tip": None, "drill": (r["spot"], r["spot"])})
    if entries:
        out.append(("Notes that keep going wrong", entries))

    entries = [{"text": f"**{s['pos'][:1].upper() + s['pos'][1:]}** (going to {_note_name(s['note'])}): you slow down "
                        f"here in {s['runs']} of {s['of']} runs, about {s['extra']:.1f} s, even when the notes are "
                        "right.", "tip": None, "drill": (s["spot"], s["spot"])} for s in pat["slowdowns"][:6]]
    if entries:
        entries[0]["tip"] = ("Slowing down at the same place every time means your hands or eyes aren't ready for "
                             "what comes next. Practice from just before that spot to just after it, slowly and "
                             "evenly, then speed up.")
        out.append(("Hidden slowdowns", entries))

    entries = []
    if pat["improving"]:
        entries.append({"text": f"**Getting better:** {_spot_list(unit, pat['improving'])}. Keep going!",
                        "tip": None, "drill": None})
    if pat["stuck"]:
        entries.append({"text": f"**Not getting better yet:** {_spot_list(unit, pat['stuck'])}. "
                                f"{'They go' if len(pat['stuck']) > 1 else 'It goes'} wrong as often as at first.",
                        "tip": "Playing them the same way isn't working. Try something different: hands separately, "
                               "much slower, or just two or three notes at a time.", "drill": None})
    for spot, count in pat["stops"][:3]:
        entries.append({"text": f"**Your runs often stop in {unit} {spot}** ({count} times).",
                        "tip": f"Practice from the {unit} before it into the one after it, so you can keep going.",
                        "drill": (max(spot - 1, min(ref["all_spots"])), spot)})
    if entries:
        out.append(("Progress", entries))
    return out


def not_enough(pat, title):
    """Why there are no patterns yet, or None."""
    if pat["runs"] >= 2:
        return None
    if pat["logged"] > pat["runs"]:
        return (f"Your earlier runs of {title} were saved by an older version of the coach, without the details "
                f"Patterns needs. Play it {2 - pat['runs']} more time{'s' * (pat['runs'] == 0)} (Practice or Drill) "
                "to see patterns across your runs.")
    return f"Play {title} at least twice (Practice or Drill) to see patterns across your runs. The more runs, " \
           "the more it finds."


def print_patterns(ref):
    pat = find_patterns(ref)
    if (why := not_enough(pat, ref["name"])):
        print(why)
        return
    print(f"\nPatterns in {ref['name']}, from your last {pat['runs']} runs ({pat['played']} notes played):")
    def plain(text):  # the Windows console can't always show sharp and flat signs
        return text.replace("**", "").replace("♯", "#").replace("♭", "b")

    for title, entries in patterns_sections(pat, ref):
        print(f"\n{title}")
        for e in entries:
            print("  - " + plain(e["text"]))
            if e["tip"]:
                print("    " + plain(e["tip"]))
