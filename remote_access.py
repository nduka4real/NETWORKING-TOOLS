"""Remote access helpers for Windows Server and Unix-like hosts.

SSH output is drained from stdout and stderr concurrently. Reading one stream
fully before the other can deadlock when the unread SSH channel buffer fills.
"""
import base64
import importlib
import shutil
import subprocess
import sys
import time


def load_paramiko():
    try:
        return importlib.import_module("paramiko")
    except Exception as exc:
        pip_cmd = f'"{sys.executable}" -m pip install --upgrade paramiko'
        raise RuntimeError(
            "Paramiko cannot be imported by the Python interpreter running this app.\n"
            f"Interpreter: {sys.executable}\nImport error: {exc}\n"
            f"Install into this exact interpreter with:\n{pip_cmd}"
        ) from exc


def encode_powershell(command_text):
    payload = base64.b64encode(command_text.encode("utf-16le")).decode("ascii")
    return f"powershell.exe -NoLogo -NoProfile -NonInteractive -EncodedCommand {payload}"


def _decode(chunks):
    return b"".join(chunks).decode("utf-8", "replace")


def _read_channel(channel, timeout):
    """Drain both SSH streams without blocking on either stream individually."""
    stdout_chunks = []
    stderr_chunks = []
    deadline = time.monotonic() + max(1, float(timeout))

    while True:
        received = False
        try:
            while channel.recv_ready():
                stdout_chunks.append(channel.recv(32768))
                received = True
            while channel.recv_stderr_ready():
                stderr_chunks.append(channel.recv_stderr(32768))
                received = True
        except Exception as exc:
            raise RuntimeError(f"SSH output could not be read: {exc}") from exc

        if channel.exit_status_ready():
            # Drain anything that arrived with the exit-status notification.
            while channel.recv_ready():
                stdout_chunks.append(channel.recv(32768))
            while channel.recv_stderr_ready():
                stderr_chunks.append(channel.recv_stderr(32768))
            break

        if time.monotonic() >= deadline:
            channel.close()
            raise TimeoutError(
                f"Remote command timed out after {timeout} seconds. "
                "The SSH connection was closed; check whether the command is "
                "waiting for input or running interactively."
            )

        if not received:
            time.sleep(0.05)

    try:
        exit_code = channel.recv_exit_status()
    except Exception as exc:
        raise RuntimeError(f"Could not retrieve the SSH exit status: {exc}") from exc
    return exit_code, _decode(stdout_chunks), _decode(stderr_chunks)


def run_ssh(host, username, password, command_text, platform_name,
            use_sudo=False, timeout=60, port=22):
    """Run one non-interactive command over SSH and return (code, stdout, stderr).

    This UI currently collects password credentials, so agent/key discovery is
    disabled to avoid unexpected delays from unrelated local SSH identities.
    """
    if not host or not str(host).strip():
        raise ValueError("SSH target host is empty.")
    if not username or not str(username).strip():
        raise ValueError("SSH username is empty.")
    if not command_text or not str(command_text).strip():
        raise ValueError("SSH command is empty.")

    paramiko = load_paramiko()
    client = paramiko.SSHClient()
    client.load_system_host_keys()
    # Preserve the v5.1 trust-on-first-use behavior for compatibility.
    client.set_missing_host_key_policy(paramiko.AutoAddPolicy())
    is_windows = str(platform_name).startswith(("Windows", "Hyper-V"))

    try:
        try:
            client.connect(
                hostname=str(host).strip(),
                port=int(port),
                username=str(username).strip(),
                password=password or None,
                timeout=15,
                banner_timeout=20,
                auth_timeout=20,
                allow_agent=False,
                look_for_keys=False,
            )
        except Exception as exc:
            message = str(exc).strip() or exc.__class__.__name__
            raise RuntimeError(
                f"SSH connection/authentication failed for {host}:{port}. "
                f"Check that TCP/{port} is reachable, the SSH service is running, "
                f"and the username/password are correct. Details: {message}"
            ) from exc

        if is_windows:
            remote_cmd = encode_powershell(command_text)
            get_pty = False
        else:
            remote_cmd = ("sudo -S -p '' " + command_text) if use_sudo else command_text
            # Avoid a PTY where possible: it keeps stdout and stderr separate
            # and prevents terminal control sequences in the dashboard output.
            get_pty = False

        try:
            stdin, stdout, stderr = client.exec_command(remote_cmd, get_pty=get_pty)
        except Exception as exc:
            raise RuntimeError(f"SSH connected, but the remote command could not start: {exc}") from exc

        channel = stdout.channel
        if use_sudo and not is_windows:
            try:
                channel.sendall(((password or "") + "\n").encode("utf-8"))
                channel.shutdown_write()
            except Exception as exc:
                channel.close()
                raise RuntimeError(
                    "Could not send the sudo password to the remote host. "
                    "Check the password and sudo permissions."
                ) from exc
        else:
            try:
                channel.shutdown_write()
            except Exception:
                pass

        return _read_channel(channel, timeout)
    finally:
        client.close()


def open_rdp(host):
    exe = shutil.which("mstsc.exe") or "mstsc.exe"
    return subprocess.Popen([exe, f"/v:{host}"], shell=False)
