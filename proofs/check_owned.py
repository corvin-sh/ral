#!/usr/bin/env python3
"""Check OwnedKeyed.lean and retain an independent, immutable evidence directory.

Usage: python3 proofs/check_owned.py --output /absolute/path/to/new-directory
Checks the abstract existing-row composition, NOT the Rust/SQLite/compiler
refinement. Requires the existing Lean toolchain; installs nothing.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


THEOREMS = {
    "OwnedKeyed.unauthorized_no_row_no_result_no_change",
    "OwnedKeyed.unauthorized_ledger_unchanged",
    "OwnedKeyed.authorized_replay_keeps_current_state_and_historical_result",
    "OwnedKeyed.atomic_preserves_owner",
    "OwnedKeyed.serve_preserves_owner",
    "OwnedKeyed.replay_before_authorization_leaks_historical_result",
}
IMPORTED_THEOREMS = {
    "Keyed.fresh_application",
    "Keyed.identical_replay",
    "Keyed.differing_identity_conflicts",
    "Keyed.rejected_unchanged",
    "Keyed.atomic_preserves_record",
    "Keyed.atomic_budget",
    "Keyed.trace_budget",
    "Keyed.at_most_one_committed_fresh_per_key",
    "Keyed.trace_preserves_history",
    "Keyed.replay_after_arbitrary_interleaving",
    "Keyed.replay_after_ordinary_state_change",
    "Keyed.abort_before_commit_unchanged",
    "Keyed.lost_response_retry_is_replay",
    "Keyed.counter_fresh_delta",
    "Keyed.split_effect_receipt_double_applies",
}
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
AXIOM_REPORT = re.compile(
    r"'([^']+)'\s+(?:does not depend on any axioms|"
    r"depends on axioms:\s*\[([^\]]*)\])"
)
ADMISSION = re.compile(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]|\berror\s*:")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_reports(stdout: str, expected: set[str], label: str,
                  errors: list[str]) -> dict[str, list[str]]:
    reports: dict[str, list[str]] = {}
    for match in AXIOM_REPORT.finditer(stdout):
        theorem = match.group(1)
        dependencies = [item.strip() for item in (match.group(2) or "").split(",")
                        if item.strip()]
        if theorem in reports:
            errors.append(f"duplicate {label} axiom report: {theorem}")
        reports[theorem] = dependencies
        unexpected = set(dependencies) - ALLOWED_AXIOMS
        if unexpected:
            errors.append(f"unexpected {label} axioms for {theorem}: {sorted(unexpected)}")
    missing = expected - reports.keys()
    extra = reports.keys() - expected
    if missing:
        errors.append(f"missing {label} theorem axiom reports: {sorted(missing)}")
    if extra:
        errors.append(f"unexpected {label} theorem axiom reports: {sorted(extra)}")
    return reports


def retained_run(command: list[str], cwd: Path, output: Path, name: str,
                 timeout: float, toolchain: str, lean_path: str) -> dict:
    record: dict = {
        "command": command, "cwd": str(cwd), "exit_code": None,
        "ELAN_TOOLCHAIN": toolchain, "LEAN_PATH": lean_path,
    }
    stdout = b""
    stderr = b""
    try:
        completed = subprocess.run(
            command, cwd=cwd, capture_output=True, timeout=timeout, check=False,
            env={**os.environ, "ELAN_TOOLCHAIN": toolchain, "LEAN_PATH": lean_path},
        )
        stdout, stderr = completed.stdout, completed.stderr
        record["exit_code"] = completed.returncode
    except subprocess.TimeoutExpired as exc:
        stdout, stderr = exc.stdout or b"", exc.stderr or b""
        record["error"] = f"timeout after {timeout} seconds"
    except OSError as exc:
        record["error"] = str(exc)
    (output / f"{name}.stdout").write_bytes(stdout)
    (output / f"{name}.stderr").write_bytes(stderr)
    record["stdout"] = f"{name}.stdout"
    record["stderr"] = f"{name}.stderr"
    record["stdout_sha256"] = sha256(stdout)
    record["stderr_sha256"] = sha256(stderr)
    (output / f"{name}.json").write_text(json.dumps(record, indent=2) + "\n")
    return record


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path,
                        help="new evidence directory; must not already exist")
    parser.add_argument("--lean", default=str(Path.home() / ".elan/bin/lean"),
                        help="existing Lean executable (default: ~/.elan/bin/lean)")
    parser.add_argument("--timeout", type=float, default=120.0)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    output = args.output.expanduser().absolute()
    try:
        output.mkdir(parents=True, exist_ok=False)
    except OSError as exc:
        parser.error(f"cannot create unique output directory {output}: {exc}")

    manifest: dict = {
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "status": "failed",
        "scope": "abstract existing-row authorization/keyed composition; no native refinement",
        "expected_theorems": sorted(THEOREMS),
        "expected_imported_theorems": sorted(IMPORTED_THEOREMS),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "errors": [], "runs": {},
    }
    try:
        checker = Path(__file__).resolve()
        proof_dir = checker.parent
        sources = {
            "OwnedKeyed.lean": proof_dir / "OwnedKeyed.lean",
            "Keyed.lean": proof_dir / "Keyed.lean",
            "check_owned.py": checker,
            "lean-toolchain": proof_dir / "lean-toolchain",
        }
        manifest["sources"] = {}
        for name, source in sources.items():
            contents = source.read_bytes()
            (output / name).write_bytes(contents)
            manifest["sources"][name] = {"path": str(source), "sha256": sha256(contents)}
        toolchain = (output / "lean-toolchain").read_text(encoding="utf-8").strip()
        if not toolchain:
            raise ValueError("empty lean-toolchain pin")
        manifest["sources"]["lean-toolchain"]["pin"] = toolchain

        # Preserve the elan shim spelling: resolving its symlink can change
        # argv[0] dispatch. Also hash the actual selected compiler, not just
        # the shim or the mutable `stable` toolchain label.
        lean_argument = os.path.expanduser(args.lean)
        if os.sep in lean_argument:
            lean = str(Path(lean_argument).absolute())
        else:
            lean = shutil.which(lean_argument)
            if lean is None:
                raise FileNotFoundError(f"Lean executable not found: {lean_argument}")
        manifest["lean"] = {
            "path": lean,
            "resolved_path": str(Path(lean).resolve()),
            "launcher_sha256": sha256(Path(lean).read_bytes()),
        }
        lean_path = str(output) + (os.pathsep + os.environ["LEAN_PATH"]
                                   if os.environ.get("LEAN_PATH") else "")

        def run(command: list[str], name: str) -> dict:
            record = retained_run(command, output, output, name, args.timeout,
                                  toolchain, lean_path)
            manifest["runs"][name] = record
            return record

        version = run([lean, "--version"], "version")
        if version["exit_code"] != 0:
            raise RuntimeError("Lean --version failed; see retained logs")
        manifest["lean"]["version"] = (output / "version.stdout").read_text().strip()
        if not manifest["lean"]["version"]:
            raise RuntimeError("Lean --version produced no toolchain identity")
        prefix = run([lean, "--print-prefix"], "prefix")
        if prefix["exit_code"] != 0:
            raise RuntimeError("Lean --print-prefix failed; see retained logs")
        prefix_path = Path((output / "prefix.stdout").read_text().strip()).resolve()
        compiler = prefix_path / "bin" / "lean"
        manifest["lean"]["compiler_path"] = str(compiler)
        manifest["lean"]["compiler_sha256"] = sha256(compiler.read_bytes())

        imported = run([lean, "-o", str(output / "Keyed.olean"),
                        str(output / "Keyed.lean")], "imported")
        imported_stdout = (output / "imported.stdout").read_text(errors="replace")
        imported_stderr = (output / "imported.stderr").read_text(errors="replace")
        if imported["exit_code"] != 0 or ADMISSION.search(
            imported_stdout + "\n" + imported_stderr
        ):
            raise RuntimeError("imported Keyed proof failed or admitted; see retained logs")
        manifest["imported_axiom_reports"] = check_reports(
            imported_stdout, IMPORTED_THEOREMS, "imported", manifest["errors"])
        manifest["imported_module"] = {
            "path": "Keyed.olean",
            "sha256": sha256((output / "Keyed.olean").read_bytes()),
        }
        proof = run([lean, str(output / "OwnedKeyed.lean")], "proof")
        stdout = (output / "proof.stdout").read_text(errors="replace")
        stderr = (output / "proof.stderr").read_text(errors="replace")
        if proof["exit_code"] != 0:
            manifest["errors"].append("Lean proof process did not exit successfully")
        if ADMISSION.search(stdout + "\n" + stderr):
            manifest["errors"].append("Lean reported an error or an admitted proof")
        manifest["axiom_reports"] = check_reports(
            stdout, THEOREMS, "owned", manifest["errors"])
        if not manifest["errors"]:
            manifest["status"] = "passed"
    except (OSError, ValueError, RuntimeError) as exc:
        manifest["errors"].append(str(exc))
    finally:
        manifest["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"{manifest['status']}: {output / 'manifest.json'}")
    for error in manifest["errors"]:
        print(error, file=sys.stderr)
    return 0 if manifest["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
