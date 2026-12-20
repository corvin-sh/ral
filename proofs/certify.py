#!/usr/bin/env python3
"""Check a compiler-produced, source/target-bound scalar certificate.

python3 proofs/certify.py --build-dir /absolute/path/to/BINARY.build
The directory must contain the exact RAL and emitted Rust admitted by ralc.
This checks reified operational callbacks, not native Rust/SQLite refinement.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PIN = "leanprover/lean4:v4.36.0"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
REPORT = re.compile(r"'ScalarCertificate\.(functions_reify|actions_reify|rules_reify|checked_actions|rules_eval|functions_eval)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
REQUIRED = {"functions_reify", "actions_reify", "rules_reify", "checked_actions", "rules_eval", "functions_eval"}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(data):
    return hashlib.sha256(data).hexdigest()

def check_input_bindings(root):
    """Reject stale/mixed artifacts; the reifier and checker remain trusted."""
    certificate = (root / "scalar-certificate.lean").read_bytes()
    headers = [line for line in certificate.splitlines()
               if line.startswith((b"-- RAL_SOURCE_BYTES_HEX", b"-- RAL_TARGET_BYTES_HEX"))]
    expected = {
        b"SOURCE": (root / "source.ral").read_bytes(),
        b"TARGET": (root / "validated-main.rs").read_bytes(),
    }
    seen = set()
    for header in headers:
        match = re.fullmatch(rb"-- RAL_(SOURCE|TARGET)_BYTES_HEX ([0-9a-f]*)", header)
        if match is None:
            raise ValueError("malformed certificate input binding")
        kind, encoded = match.groups()
        if kind in seen:
            raise ValueError("duplicate certificate input binding")
        seen.add(kind)
        if bytes.fromhex(encoded.decode("ascii")) != expected[kind]:
            raise ValueError(f"certificate {kind.decode().lower()} binding differs from input")
    if seen != expected.keys():
        raise ValueError("missing certificate source/target input binding")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", required=True, type=Path)
    parser.add_argument("--lean", default=str(Path.home() / ".elan/bin/lean"))
    parser.add_argument("--timeout", type=float, default=120.0)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    root = args.build_dir.resolve()
    output = root / "scalar-certificate-proof"
    output.mkdir(exist_ok=False)
    manifest = {
        "status": "failed", "started_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "program-specific acyclic Bool/i64/closed-enum source/target operational relation with pure calls/contracts, single-evaluation matches and fuel; Rust/compiler, Z3, runtime and SQLite remain trusted",
        "inputs": {}, "runs": {}, "errors": [],
    }
    try:
        for name in ("source.ral", "validated-main.rs", "scalar-certificate.lean", "ScalarLowering.lean", "lean-toolchain", "certify.py"):
            data = (root / name).read_bytes()
            (output / name).write_bytes(data)
            manifest["inputs"][name] = {"sha256": sha(data), "bytes": len(data)}
        pin = (output / "lean-toolchain").read_text().strip()
        if pin != PIN:
            raise ValueError(f"unrecognized Lean pin: {pin}")
        if (root / "src/main.rs").exists() and (root / "src/main.rs").read_bytes() != (output / "validated-main.rs").read_bytes():
            raise ValueError("compiled Rust differs from admitted source")
        check_input_bindings(output)
        lean = os.path.abspath(os.path.expanduser(args.lean))
        manifest["lean"] = {
            "launcher": lean,
            "resolved_path": str(Path(lean).resolve()),
            "launcher_sha256": sha(Path(lean).read_bytes()),
        }
        env = {**os.environ, "ELAN_TOOLCHAIN": PIN, "LEAN_PATH": str(output)}
        for name, command in (
            ("version", [lean, "--version"]),
            ("scalar", [lean, "-o", str(output / "ScalarLowering.olean"), str(output / "ScalarLowering.lean")]),
            ("certificate", [lean, str(output / "scalar-certificate.lean")]),
        ):
            record = {"command": command, "exit_code": None}
            try:
                result = subprocess.run(command, cwd=output, env=env, capture_output=True, timeout=args.timeout, check=False)
                record["exit_code"] = result.returncode
                stdout, stderr = result.stdout, result.stderr
            except subprocess.TimeoutExpired as exc:
                stdout, stderr = exc.stdout or b"", exc.stderr or b""
                record["error"] = "Lean timed out"
            (output / f"{name}.stdout").write_bytes(stdout)
            (output / f"{name}.stderr").write_bytes(stderr)
            record.update({"stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr)})
            manifest["runs"][name] = record
            if record["exit_code"] != 0:
                raise RuntimeError(f"{name} Lean run failed; retained stdout/stderr")
            if name == "version":
                manifest["lean"]["version"] = stdout.decode().strip()
                if not stdout.decode().startswith("Lean (version 4.36.0,") or COMMIT not in stdout.decode():
                    raise RuntimeError("unexpected Lean toolchain version or commit")
        reports = {}
        stdout = (output / "certificate.stdout").read_text()
        stderr = (output / "certificate.stderr").read_text()
        scalar_log = (output / "scalar.stdout").read_text() + (output / "scalar.stderr").read_text()
        if re.search(r"\berror\s*:|\bsorryAx\b|declaration uses ['\"]sorry['\"]", stdout + stderr + scalar_log):
            raise RuntimeError("Lean reported errors or admitted proofs")
        for theorem, axioms in REPORT.findall(stdout):
            if theorem in reports:
                raise RuntimeError(f"duplicate Lean axiom report: {theorem}")
            reports[theorem] = sorted(x.strip() for x in axioms.split(",") if x.strip())
            if set(reports[theorem]) - ALLOWED:
                raise RuntimeError(f"unexpected axioms in {theorem}: {reports[theorem]}")
        if reports.keys() != REQUIRED:
            raise RuntimeError(f"missing/extra theorem axiom reports: {sorted(reports)}")
        manifest["axiom_reports"] = reports
        manifest["status"] = "passed"
    except (OSError, ValueError, RuntimeError, UnicodeError) as exc:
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
