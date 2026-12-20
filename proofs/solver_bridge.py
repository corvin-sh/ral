"""Retain an SMT solver invocation; UNSAT is not a proof or an admission decision."""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time


# Match bootstrap_support.evidence without inheriting provider/auth credentials.
INHERITED_ENV = ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "CARGO_HOME",
                 "RUSTUP_HOME", "RUSTUP_TOOLCHAIN", "ELAN_HOME")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def save(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n",
                    encoding="utf-8")


def unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate request field")
        result[key] = value
    return result


def parse_request(raw: str) -> tuple[bytes, str, float]:
    request = json.loads(raw, object_pairs_hook=unique_object)
    if not isinstance(request, dict):
        raise ValueError("request must be a JSON object")
    if set(request) - {"smt2", "solver", "timeout_seconds"}:
        raise ValueError("unexpected request field")
    if not isinstance(request.get("smt2"), str):
        raise ValueError("smt2 must be a string")
    solver = request.get("solver", "z3")
    if not isinstance(solver, str) or not solver or "\0" in solver:
        raise ValueError("solver must be a nonempty executable name or path without NUL")
    timeout = request.get("timeout_seconds", 5)
    if isinstance(timeout, bool) or not isinstance(timeout, (int, float)):
        raise ValueError("timeout_seconds must be a finite nonnegative number")
    try:
        timeout = float(timeout)
    except OverflowError:
        raise ValueError("timeout_seconds must be a finite nonnegative number") from None
    if not math.isfinite(timeout) or timeout < 0:
        raise ValueError("timeout_seconds must be a finite nonnegative number")
    try:
        script = request["smt2"].encode("utf-8")
        solver.encode("utf-8")
    except UnicodeError:
        raise ValueError("request strings must be valid UTF-8") from None
    return script, solver, timeout


def stop(process: subprocess.Popen) -> tuple[bytes, bytes]:
    # A private session also lets us close inherited pipes in any solver children.
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    return process.communicate()


def invoke(script: bytes, solver: str, timeout: float, output: Path,
           record: dict) -> tuple[str, str]:
    environment = {key: os.environ[key] for key in INHERITED_ENV if key in os.environ}
    environment.update(PYTHONDONTWRITEBYTECODE="1", CARGO_NET_OFFLINE="true")
    # Do not run a second/version command or serialize the inherited environment.
    executable = shutil.which(solver, path=environment.get("PATH", os.defpath))
    identity = {"requested": solver, "resolved": executable}
    if executable is not None:
        try:
            with open(executable, "rb") as stream:
                identity["sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
        except OSError as exc:
            identity["identity_error"] = type(exc).__name__
    record.update(argv=[solver, "-in", "-smt2"], timeout_seconds=timeout,
                  environment_allowlist=environment, solver_identity=identity,
                  stdin_sha256=digest(script), started_epoch=time.time(),
                  status="incomplete")
    started = time.monotonic()
    save(output / "command.json", record)
    process = None
    stdout = stderr = b""
    status, reason = "error", "solver invocation failed"
    try:
        process = subprocess.Popen(record["argv"], cwd=record["cwd"], env=environment,
                                   stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, start_new_session=True)
        record.update(process_started=True, pid=process.pid)
        save(output / "command.json", record)
        try:
            stdout, stderr = process.communicate(
                input=script, timeout=max(0.0, timeout - (time.monotonic() - started)))
        except subprocess.TimeoutExpired:
            # communicate after kill returns all bytes, including the partial output.
            stdout, stderr = stop(process)
            record["status"] = "timeout"
            status, reason = "timeout", "external process deadline expired; child killed and reaped"
        else:
            record["status"] = "exited"
            if process.returncode != 0:
                reason = "solver exited with a nonzero return code"
            elif stderr.strip():
                reason = "solver wrote to stderr"
            elif stdout.strip() not in (b"unsat", b"sat", b"unknown"):
                reason = "solver stdout was not exactly one status word"
            else:
                status = stdout.strip().decode("ascii")
                reason = {"unsat": "solver returned unsat; independent proof reconstruction required",
                          "sat": "solver returned sat",
                          "unknown": "solver returned unknown; not an external process timeout"}[status]
    except (OSError, ValueError, OverflowError) as exc:
        record["status"] = "launch_error" if process is None else "transport_error"
        reason = "solver transport error: " + type(exc).__name__
        record["error"] = reason
    finally:
        if process is not None and process.poll() is None:
            stdout, stderr = stop(process)
        record.update(returncode=process.returncode if process is not None else None,
                      stdout_sha256=digest(stdout), stderr_sha256=digest(stderr),
                      elapsed_seconds=time.monotonic() - started)
        (output / "stdout").write_bytes(stdout)
        (output / "stderr").write_bytes(stderr)
        save(output / "command.json", record)
    return status, reason


def main(arguments: list[str] | None = None) -> int:
    arguments = sys.argv[1:] if arguments is None else arguments
    started = time.monotonic()
    epoch = time.time()
    # Even argument errors have the same response shape; no receipt is overwritten.
    output = Path(os.path.abspath(arguments[1] if len(arguments) >= 2 else os.curdir))
    response = {"status": "error", "elapsed_seconds": 0.0, "output": str(output),
                "returncode": None, "reason": "expected REQUEST_JSON_FILE NEW_OUTPUT_DIRECTORY"}
    record = {"label": "solver-bridge", "argv": None, "cwd": os.getcwd(),
              "timeout_seconds": None, "started_epoch": epoch, "status": "not_started",
              "process_started": False, "returncode": None}
    created = False
    try:
        if len(arguments) != 2:
            raise ValueError(response["reason"])
        output.mkdir(parents=True, exist_ok=False)
        created = True
        request_path = Path(arguments[0]).absolute()
        record["request_path"] = str(request_path)
        raw = request_path.read_bytes()
        (output / "request.json").write_bytes(raw)
        record["request_sha256"] = digest(raw)
        source = Path(__file__).resolve()
        record["source_identity"] = {"path": str(source), "sha256": digest(source.read_bytes())}
        record["python_identity"] = {"executable": sys.executable, "version": sys.version}
        script, solver, timeout = parse_request(raw.decode("utf-8"))
        (output / "input.smt2").write_bytes(script)
        response["status"], response["reason"] = invoke(script, solver, timeout, output, record)
    except FileExistsError:
        response.update(status="error", reason="output already exists; refusing to overwrite evidence")
    except (ValueError, UnicodeError, RecursionError) as exc:
        # JSONDecodeError is a ValueError; keep malformed-input errors short.
        reason = str(exc) if type(exc) is ValueError else "malformed JSON or UTF-8 request"
        response.update(status="error", reason=reason)
        if record["status"] == "not_started":
            record["status"] = "invalid_request"
    except OSError as exc:
        response.update(status="error", reason="evidence or transport I/O error: " + type(exc).__name__)
    response.update(returncode=record["returncode"], elapsed_seconds=time.monotonic() - started)
    if created:
        record["response_status"] = response["status"]
        record["reason"] = response["reason"]
        record["transport_started_epoch"] = epoch
        record["transport_elapsed_seconds"] = response["elapsed_seconds"]
        try:
            if not record["process_started"]:
                (output / "stdout").write_bytes(b"")
                (output / "stderr").write_bytes(b"")
                record.update(stdout_sha256=digest(b""), stderr_sha256=digest(b""),
                              elapsed_seconds=response["elapsed_seconds"])
            save(output / "command.json", record)
            save(output / "response.json", response)
        except OSError as exc:
            response.update(status="error", reason="cannot retain complete evidence: " + type(exc).__name__)
    print(json.dumps(response, allow_nan=False))
    return 0 if response["status"] == "unsat" else 1


if __name__ == "__main__":
    raise SystemExit(main())
