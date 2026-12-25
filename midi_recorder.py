"""
Basic MIDI input monitor + recorder for a piano coach.

Usage:
    python midi_recorder.py --list                 # show available MIDI inputs
    python midi_recorder.py --monitor              # print notes live (Ctrl+C to stop)
    python midi_recorder.py --record 10            # record 10 seconds
    python midi_recorder.py --record 10 --wait     # timer starts on your first note
    python midi_recorder.py --port 1 --record 10   # choose a specific input port

Recordings are saved to ./recordings/ as:
    <name>.mid   - standard MIDI file (open in any DAW / notation app)
    <name>.json  - list of notes (pitch, start, duration, velocity) for comparison later
"""

import argparse
import json
import time
from datetime import datetime
from pathlib import Path

import mido

NOTE_NAMES = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"]
RECORDINGS_DIR = Path(__file__).parent / "recordings"


def note_name(midi_note: int) -> str:
    """60 -> 'C4' (middle C)."""
    return f"{NOTE_NAMES[midi_note % 12]}{midi_note // 12 - 1}"


def is_note_on(msg) -> bool:
    return msg.type == "note_on" and msg.velocity > 0


def is_note_off(msg) -> bool:
    # Many keyboards send note_on with velocity 0 instead of note_off.
    return msg.type == "note_off" or (msg.type == "note_on" and msg.velocity == 0)


def choose_port(port_arg):
    ports = mido.get_input_names()
    if not ports:
        raise SystemExit(
            "No MIDI input devices found. Check the cable/USB connection and that "
            "no other app (DAW, piano software) is holding the port open."
        )
    if port_arg is None:
        if len(ports) == 1:
            return ports[0]
        for i, name in enumerate(ports):
            print(f"  [{i}] {name}")
        return ports[int(input("Choose input port number: "))]
    if port_arg.isdigit():
        return ports[int(port_arg)]
    # Allow partial name match, e.g. --port yamaha
    matches = [p for p in ports if port_arg.lower() in p.lower()]
    if not matches:
        raise SystemExit(f"No port matching '{port_arg}'. Available: {ports}")
    return matches[0]


def describe(msg) -> str:
    if is_note_on(msg):
        return f"NOTE ON  {note_name(msg.note):<4} (#{msg.note:3})  velocity {msg.velocity}"
    if is_note_off(msg):
        return f"NOTE OFF {note_name(msg.note):<4} (#{msg.note:3})"
    if msg.type == "control_change" and msg.control == 64:
        return f"SUSTAIN  {'down' if msg.value >= 64 else 'up'}"
    return str(msg)


def monitor(port_name: str):
    print(f"Listening on '{port_name}'. Play something! (Ctrl+C to stop)\n")
    with mido.open_input(port_name) as port:
        try:
            for msg in port:
                if msg.type in ("clock", "active_sensing"):
                    continue  # constant background chatter from some keyboards
                print(describe(msg))
        except KeyboardInterrupt:
            print("\nStopped.")


def record(port_name: str, seconds: float, wait_for_first_note: bool):
    """Returns a list of (timestamp_seconds, mido.Message)."""
    events = []
    with mido.open_input(port_name) as port:
        # Drain anything buffered before we started
        for _ in port.iter_pending():
            pass

        start = None
        if wait_for_first_note:
            print("Waiting for your first note...")
            for msg in port:
                if is_note_on(msg):
                    start = time.perf_counter()
                    events.append((0.0, msg))
                    print(f"  {describe(msg)}")
                    break
        else:
            for n in (3, 2, 1):
                print(f"  {n}...")
                time.sleep(1)
            start = time.perf_counter()

        print(f"RECORDING for {seconds:g} seconds  (Ctrl+C to stop early)")
        end = start + seconds
        try:
            while (now := time.perf_counter()) < end:
                for msg in port.iter_pending():
                    if msg.type in ("clock", "active_sensing"):
                        continue
                    t = time.perf_counter() - start
                    events.append((t, msg))
                    print(f"  {t:6.2f}s  {describe(msg)}")
                time.sleep(0.001)  # 1 ms polling keeps CPU low and timing tight
        except KeyboardInterrupt:
            print("\nStopped early.")
    print(f"Done. Captured {len(events)} MIDI messages.")
    return events


def events_to_notes(events):
    """Pair note-on/note-off messages into notes with start time and duration."""
    held = {}  # midi note -> (start_time, velocity)
    notes = []
    last_t = events[-1][0] if events else 0.0
    for t, msg in events:
        if is_note_on(msg):
            if msg.note in held:  # re-struck before release: close the old one
                s, v = held.pop(msg.note)
                notes.append((msg.note, s, t, v))
            held[msg.note] = (t, msg.velocity)
        elif is_note_off(msg) and msg.note in held:
            s, v = held.pop(msg.note)
            notes.append((msg.note, s, t, v))
    for n, (s, v) in held.items():  # still held when recording ended
        notes.append((n, s, last_t, v))
    notes.sort(key=lambda x: (x[1], x[0]))
    return [
        {
            "pitch": n,
            "name": note_name(n),
            "start": round(s, 4),
            "end": round(e, 4),
            "duration": round(e - s, 4),
            "velocity": v,
        }
        for n, s, e, v in notes
    ]


def events_to_pedal(events):
    """When the sustain pedal was held: [[down, up], ...] in seconds."""
    pedal, down = [], None
    for t, msg in events:
        if msg.type != "control_change" or msg.control != 64:
            continue
        if msg.value >= 64 and down is None:
            down = t
        elif msg.value < 64 and down is not None:
            pedal.append([round(down, 4), round(t, 4)])
            down = None
    if down is not None and events:
        pedal.append([round(down, 4), round(events[-1][0], 4)])
    return pedal


def save(events, name: str, verbose: bool = True):
    RECORDINGS_DIR.mkdir(exist_ok=True)

    # --- .mid file ---
    mid = mido.MidiFile(ticks_per_beat=480)
    track = mido.MidiTrack()
    mid.tracks.append(track)
    tempo = mido.bpm2tempo(120)
    track.append(mido.MetaMessage("set_tempo", tempo=tempo, time=0))
    prev_tick = 0
    for t, msg in events:
        if msg.is_meta or msg.type == "sysex":
            continue
        tick = int(round(mido.second2tick(t, mid.ticks_per_beat, tempo)))
        track.append(msg.copy(time=tick - prev_tick))
        prev_tick = tick
    mid_path = RECORDINGS_DIR / f"{name}.mid"
    mid.save(mid_path)

    # --- .json note list ---
    notes = events_to_notes(events)
    json_path = RECORDINGS_DIR / f"{name}.json"
    json_path.write_text(json.dumps({"notes": notes, "pedal": events_to_pedal(events)}, indent=2))

    if not verbose:
        return
    print(f"\nSaved {len(notes)} notes:\n  {mid_path}\n  {json_path}")
    for n in notes:
        print(f"  {n['start']:6.2f}s  {n['name']:<4}  held {n['duration']:.2f}s  vel {n['velocity']}")


def main():
    ap = argparse.ArgumentParser(description="MIDI piano monitor/recorder")
    ap.add_argument("--list", action="store_true", help="list MIDI input ports and exit")
    ap.add_argument("--port", help="port number or part of its name")
    ap.add_argument("--monitor", action="store_true", help="print incoming notes live")
    ap.add_argument("--record", type=float, metavar="SECONDS", help="record for N seconds")
    ap.add_argument("--wait", action="store_true", help="start the timer on the first note played")
    ap.add_argument("--name", help="output file name (default: timestamp)")
    args = ap.parse_args()

    if args.list:
        ports = mido.get_input_names()
        print("MIDI inputs:" if ports else "No MIDI inputs found.")
        for i, p in enumerate(ports):
            print(f"  [{i}] {p}")
        return

    port_name = choose_port(args.port)

    if args.record:
        events = record(port_name, args.record, args.wait)
        if events:
            save(events, args.name or datetime.now().strftime("take_%Y%m%d_%H%M%S"))
        else:
            print("Nothing was played, so nothing was saved.")
    else:
        monitor(port_name)  # default action


if __name__ == "__main__":
    main()
