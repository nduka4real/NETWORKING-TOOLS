@echo off
cd /d "%~dp0"
echo Checking required Python packages...
py -3 -c "import paramiko, websocket" >nul 2>&1 || py -3 -m pip install --disable-pip-version-check paramiko websocket-client
if errorlevel 1 (
  echo Package installation failed. Check Python and internet access.
  pause
  exit /b 1
)
py -3 main_dashboard.py
if errorlevel 1 pause
