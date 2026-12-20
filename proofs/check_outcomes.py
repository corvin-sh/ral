#!/usr/bin/env python3
"""Check Outcomes.lean using the installed pinned Lean; retain independent evidence.

Usage: python3 proofs/check_outcomes.py --output /absolute/path/to/new-directory
The proof is an abstract encoding model, NOT a native compiler refinement.
Nothing is installed; the evidence directory must not exist beforehand.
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
    "bool_roundtrip", "bool_encoding_valid", "bool_valid_iff_decodable",
    "bool_decode_encoding", "integer_two_not_bool",
    "option_none_roundtrip", "option_some_roundtrip",
    "option_valid_iff_decodable", "option_decode_encode", "option_none_ne_some",
    "option_some_injective", "option_select_none", "option_select_some",
    "option_select_exhaustive", "option_select_invalid", "option_bool_roundtrip",
    "result_ok_roundtrip", "result_bool_ok_roundtrip", "result_err_roundtrip",
    "result_valid_iff_decodable",
    "result_decode_encode", "result_ok_ne_err", "result_ok_injective",
    "result_err_injective", "result_select_ok", "result_select_err",
    "result_select_exhaustive", "result_select_invalid",
    "option_reject_noncanonical_none",
    "option_reject_bad_tag", "result_reject_bad_tag", "option_reject_bad_payload",
    "result_reject_bad_ok", "result_reject_bad_err", "result_zero_distinct",
}
EXPECTED_REPORTS = {f"Outcomes.{name}" for name in THEOREMS}
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
AXIOM_REPORT = re.compile(
    r"'([^']+)'\s+(?:does not depend on any axioms|"
    r"depends on axioms:\s*\[([^\]]*)\])"
)
ADMISSION = re.compile(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]|\berror\s*:")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def retained_run(command: list[str], output: Path, name: str,
                 timeout: float, toolchain: str) -> dict:
    record: dict = {
        "command": command, "cwd": str(output), "exit_code": None,
        "ELAN_TOOLCHAIN": toolchain,
    }
    stdout = b""
    stderr = b""
    try:
        completed = subprocess.run(
            command, cwd=output, capture_output=True, timeout=timeout, check=False,
            env={**os.environ, "ELAN_TOOLCHAIN": toolchain},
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
                        help="installed Lean executable (default: ~/.elan/bin/lean)")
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
        "scope": "abstract scalar Option/Result encoding and selection; not compiler/native refinement",
        "expected_theorems": sorted(EXPECTED_REPORTS),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "errors": [], "runs": {},
    }
    try:
        checker = Path(__file__).resolve()
        source = checker.with_name("Outcomes.lean")
        pin = checker.with_name("lean-toolchain")
        manifest["sources"] = {}
        for name, path in {
            "Outcomes.lean": source,
            "check_outcomes.py": checker,
            "lean-toolchain": pin,
        }.items():
            contents = path.read_bytes()
            (output / name).write_bytes(contents)
            manifest["sources"][name] = {"path": str(path), "sha256": sha256(contents)}
        toolchain = (output / "lean-toolchain").read_text(encoding="utf-8").strip()
        if not toolchain or "\n" in toolchain:
            raise ValueError("expected a nonempty, single-line local lean-toolchain pin")
        manifest["sources"]["lean-toolchain"]["pin"] = toolchain

        # Do not resolve the elan shim before invoking it: argv[0] selects Lean.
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

        def run(command: list[str], name: str) -> dict:
            result = retained_run(command, output, name, args.timeout, toolchain)
            manifest["runs"][name] = result
            return result

        version = run([lean, "--version"], "version")
        if version["exit_code"] != 0:
            raise RuntimeError("Lean --version failed; see retained version logs")
        manifest["lean"]["version"] = (output / "version.stdout").read_text().strip()
        if not manifest["lean"]["version"]:
            raise RuntimeError("Lean --version produced no version identity")
        prefix = run([lean, "--print-prefix"], "prefix")
        if prefix["exit_code"] != 0:
            raise RuntimeError("Lean --print-prefix failed; see retained prefix logs")
        prefix_text = (output / "prefix.stdout").read_text().strip()
        if not prefix_text:
            raise RuntimeError("Lean --print-prefix produced no compiler location")
        compiler = Path(prefix_text).resolve() / "bin" / "lean"
        manifest["lean"]["compiler_path"] = str(compiler)
        manifest["lean"]["compiler_sha256"] = sha256(compiler.read_bytes())

        proof = run([lean, str(output / "Outcomes.lean")], "proof")
        stdout = (output / "proof.stdout").read_text(errors="replace")
        stderr = (output / "proof.stderr").read_text(errors="replace")
        if proof["exit_code"] != 0:
            manifest["errors"].append("Lean proof process did not exit successfully")
        if ADMISSION.search(stdout + "\n" + stderr):
            manifest["errors"].append("Lean reported an error or admitted obligation")
        reports: dict[str, list[str]] = {}
        for match in AXIOM_REPORT.finditer(stdout):
            theorem = match.group(1)
            axioms = [part.strip() for part in (match.group(2) or "").split(",")
                      if part.strip()]
            if theorem in reports:
                manifest["errors"].append(f"duplicate axiom report: {theorem}")
            reports[theorem] = axioms
            unexpected = set(axioms) - ALLOWED_AXIOMS
            if unexpected:
                manifest["errors"].append(
                    f"unexpected axioms for {theorem}: {sorted(unexpected)}")
        manifest["axiom_reports"] = reports
        missing = EXPECTED_REPORTS - reports.keys()
        extra = reports.keys() - EXPECTED_REPORTS
        if missing:
            manifest["errors"].append(f"missing theorem axiom reports: {sorted(missing)}")
        if extra:
            manifest["errors"].append(f"unexpected theorem axiom reports: {sorted(extra)}")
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
