@echo off
rem Starts Piano Coach without a console window.
cd /d "%~dp0"
if exist "C:\Python314\pythonw.exe" (
    start "" "C:\Python314\pythonw.exe" piano_coach_app.py
) else (
    start "" pythonw piano_coach_app.py
)
