# Piano Coach

A desktop app for practicing piano with a MIDI keyboard. Written in Python with Tkinter, for Windows.

- **Import sheet music** (MusicXML, MIDI or ABC; PDF and photos with Audiveris) and practice it with a metronome. Every attempt is graded note by note.
- **See the music** as sheet music or as falling notes over an on-screen keyboard. **Listen** plays it for you.
- **Learn** waits for you to play the right notes. **Drill** repeats a hard spot and speeds up as you play it cleanly.
- **Trouble spots** finds the measures you keep getting wrong across many attempts and suggests what to practice.
- **Your recordings** plays back your attempts with your own dynamics and pedal, and saves them as an MP4 falling-notes video, MP3, WAV or MIDI.
- **Transpose** a piece to another key.

## Running it

```
pip install -r requirements.txt
python piano_coach_app.py
```

On Windows you can also double-click `Piano Coach.bat`. The **Help** tab in the app explains each feature.

### Better piano sound (optional)

1. Download FluidSynth for Windows (the `win10-x64` zip from https://github.com/FluidSynth/fluidsynth/releases) and unzip it into `sound/fluidsynth/`.
2. Put a piano SoundFont (`.sf2`), such as GeneralUser GS, in `sound/`.

## Not in this repository

Your pieces, recordings and practice history (`recordings/`), app settings and the `sound/` folder stay on your computer. The app creates two demo pieces the first time it runs.
