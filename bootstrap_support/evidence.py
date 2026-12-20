"""Retained process evidence and deliberately narrow semantic normalization."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


INHERITED_ENV = ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "CARGO_HOME", "RUSTUP_HOME",
                 "RUSTUP_TOOLCHAIN", "ELAN_HOME")
SAFE_ENV = INHERITED_ENV + ("CARGO_TARGET_DIR", "CARGO_NET_OFFLINE", "PYTHONDONTWRITEBYTECODE",
                            "RAL_EXPORT_VERIFIER_CASES", "RAL_CORE_SOURCE_ROOT", "RAL_CORE_OUTPUT_ROOT",
                            "RAL_CORE_TOOLS", "RAL_BOOTSTRAP_COMPILER", "RAL_BOOTSTRAP_RECEIPTS",
                            "RAL_RECEIPTS_DIR")
DEFAULT_COMMAND_TIMEOUT = 900


def command_timeout(manifest: dict, override: int | None = None) -> int:
    """Resolve the host watchdog, not a program's logical resource budget."""
    return override if override is not None else manifest.get("command_timeout_seconds", DEFAULT_COMMAND_TIMEOUT)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def save(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def safe_environment(**extra: str) -> dict[str, str]:
    """Pass no inherited auth/etcd/provider credentials into test programs."""
    environment = {key: os.environ[key] for key in INHERITED_ENV if key in os.environ}
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["CARGO_NET_OFFLINE"] = "true"
    environment.update(extra)
    return environment

def run(label: str, argv: list[str], cwd: Path, evidence: Path, *, timeout: int = DEFAULT_COMMAND_TIMEOUT,
        env: dict[str, str] | None = None) -> dict:
    """Do not discard a failed command's output, including a timed-out process's partial output."""
    evidence.mkdir(parents=True, exist_ok=False)
    provided = safe_environment() if env is None else env
    start = time.time()
    start_monotonic = time.monotonic()
    record = {"label": label, "argv": argv, "cwd": str(cwd), "timeout_seconds": timeout,
              "environment_allowlist": {k: provided[k] for k in SAFE_ENV if k in provided},
              "started_epoch": start, "status": "incomplete"}
    save(evidence / "command.json", record)
    out = err = b""
    process = None
    try:
        process = subprocess.Popen(argv, cwd=cwd, env=provided, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, start_new_session=True)
        try:
            out, err = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            # communicate() after termination replays bytes already returned by the exception.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            out, err = process.communicate()
            record["status"] = "timeout"
            record["error"] = str(exc)
        else:
            record["status"] = "exited"
    except (OSError, ValueError) as exc:
        record["status"] = "launch_error"
        record["error"] = repr(exc)
    finally:
        (evidence / "stdout").write_bytes(out)
        (evidence / "stderr").write_bytes(err)
        record.update(returncode=process.returncode if process else None,
                      stdout_sha256=digest(out), stderr_sha256=digest(err),
                      elapsed_seconds=time.time() - start,
                      elapsed_monotonic_seconds=time.monotonic() - start_monotonic)
        save(evidence / "command.json", record)
    return record


def must_succeed(record: dict) -> None:
    if record["status"] != "exited" or record["returncode"] != 0:
        raise RuntimeError(f"{record['label']}: {record['status']} ({record['returncode']}); see retained command evidence")


def normalized_text(raw: bytes, roots: list[Path]) -> bytes:
    """Replace only known, nonsemantic absolute build-root prefixes and receipt run IDs."""
    text = raw.decode("utf-8")
    for root in sorted((str(p.resolve()) for p in roots), key=len, reverse=True):
        text = text.replace(root, "<BUILD_ROOT>")
    # The legacy verifier's receipt directory name is a PID + nanosecond stamp.
    text = re.sub(r"(?<=\.check-)\d+-\d+", "<RUN_ID>", text)
    text = re.sub(r"(?<=/run-)\d+-\d+", "<RUN_ID>", text)
    return text.encode("utf-8")


def artifact_tree(build_dir: Path) -> dict[str, str]:
    """Hash generated source/bindings/SMT verbatim; normalize only receipt directory names."""
    selected = {}
    ordinary = ("source.ral", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml",
                "validated-main.rs", "scalar-certificate.lean", "ScalarLowering.lean",
                "lean-toolchain", "certify.py", "lowering-validation.txt")
    sources = [build_dir / name for name in ordinary]
    sources.extend(path for section in ("src", "runtime/src")
                   for path in (build_dir / section).rglob("*") if path.is_file())
    for file in sorted(sources):
        if file.is_file() and not file.is_symlink():
            relative = file.relative_to(build_dir).as_posix()
            selected[relative] = digest(file.read_bytes())
    for file in sorted((build_dir / "proofs").rglob("*.smt*")):
        if not file.is_file() or file.is_symlink() or file.suffix not in {".smt2", ".smt"}:
            continue
        relative = file.relative_to(build_dir).as_posix()
        relative = re.sub(r"run-\d+-\d+", "run-<RUN_ID>", relative)
        if relative in selected:
            raise RuntimeError(f"ambiguous normalized solver input: {relative}")
        selected[relative] = digest(file.read_bytes())
    if "source.ral" not in selected or "src/main.rs" not in selected:
        raise RuntimeError(f"incomplete compiler build artifacts in {build_dir}")
    return selected
