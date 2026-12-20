#!/usr/bin/env python3
"""Check scalar source/target operational models, keyed traces and backend models.

Usage: python3 proofs/check.py --output /absolute/path/to/new-evidence-directory
The output directory must not already exist. Nothing is installed. Successful
execution checks model preservation, NOT Rust pretty-printing or SQLite refinement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone


THEOREMS = {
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
    "RalSemantics.sourceTrace_is_keyed_trace",
    "RalSemantics.at_most_one_source_fresh",
    "RalSemantics.historical_source_replay",
    "RalSemantics.lost_source_response_replays",
    "ScalarLowering.expression_preservation",
    "ScalarLowering.expression_failure_preservation",
    "ScalarLowering.action_preservation",
    "ScalarLowering.action_failure_preservation",
    "ScalarLowering.checked_action_preservation",
    "ScalarLowering.checked_action_failure_preservation",
}
MODEL_THEOREMS = {
    "TransactionComposition": (
        "fresh_publishes_state_receipt_inbox_and_outbox_together", "conserved",
        "same_key_replays_without_effect", "different_key_identity_conflicts",
        "rejected_has_no_partial_publication", "same_inbox_replays_without_effect",
    ),
    "DurableWork": (
        "stale_claim_cannot_ack", "stale_history_cannot_ack", "prior_history_cannot_ack",
        "expired_claim_cannot_ack", "superseded_owner_cannot_ack",
        "acknowledged_message_cannot_be_reclaimed",
        "accepted_ack_publishes_receipt_effect_and_audit_together",
        "replay_after_ack_has_no_effect", "stale_checkpoint_unchanged",
        "prior_history_cannot_checkpoint", "replay_same_checkpoint",
    ),
    "Storage": (
        "reserve_preserves_limit", "consume_preserves_limit", "return_preserves_limit",
        "consumed_cannot_return", "returned_cannot_consume",
        "consumed_replay_does_not_settle_twice", "staged_not_visible",
        "intent_not_visible", "tombstone_not_visible", "revoked_epoch_rejects",
        "old_generation_rejects", "old_history_rejects", "expired_rejects",
    ),
    "Coordination": (
        "accepted_newer_rejects_older", "wrong_cluster_keeps_resource",
        "wrong_epoch_keeps_resource",
    ),
    "Observability": (
        "optional_collector_cannot_change_business_outcome",
        "rejected_effect_has_no_audit", "fresh_effect_and_audit_commit_together",
        "replay_does_not_append_effect_audit",
    ),
}
THEOREMS.update(f"{module}.{name}" for module, names in MODEL_THEOREMS.items() for name in names)
# Standard logical axioms of Lean, not application-specific assumptions.
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
AXIOM_REPORT = re.compile(
    r"'([^']+)'\s+(?:does not depend on any axioms|"
    r"depends on axioms:\s*\[([^\]]*)\])"
)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run_retained(
    command: list[str], cwd: Path, output: Path, name: str, timeout: float,
    toolchain: str, lean_path: Path | None = None,
) -> dict:
    record: dict = {
        "command": command, "cwd": str(cwd), "exit_code": None,
        "ELAN_TOOLCHAIN": toolchain, "LEAN_PATH": str(lean_path) if lean_path else None,
    }
    stdout = b""
    stderr = b""
    try:
        completed = subprocess.run(
            command, cwd=cwd, capture_output=True, timeout=timeout, check=False,
            env={**os.environ, "ELAN_TOOLCHAIN": toolchain, **({"LEAN_PATH": str(lean_path)} if lean_path else {})},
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
    parser.add_argument("--output", required=True, type=Path, help="new evidence directory")
    parser.add_argument(
        "--lean", default=str(Path.home() / ".elan/bin/lean"),
        help="existing Lean executable (default: ~/.elan/bin/lean)",
    )
    parser.add_argument(
        "--toolchain-dir", type=Path,
        default=Path(__file__).resolve().parent,
        help="directory containing lean-toolchain (default: this proofs directory)",
    )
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
        "scope": "executable scalar source/target model preservation, keyed traces and abstract backend models; Rust reification, rustc and SQLite refinement remain unproved",
        "expected_theorems": sorted(THEOREMS),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "errors": [],
        "runs": {},
    }
    try:
        checker = Path(__file__).resolve()
        source = checker.with_name("Keyed.lean")
        toolchain_dir = args.toolchain_dir.expanduser().resolve()
        toolchain_file = toolchain_dir / "lean-toolchain"
        source_bytes = source.read_bytes()
        ral_source = checker.with_name("RalSemantics.lean")
        ral_bytes = ral_source.read_bytes()
        checker_bytes = checker.read_bytes()
        scalar_source = checker.with_name("ScalarLowering.lean")
        scalar_bytes = scalar_source.read_bytes()
        toolchain_bytes = toolchain_file.read_bytes()
        if not toolchain_bytes.strip():
            raise ValueError("empty lean-toolchain pin")
        (output / "Keyed.lean").write_bytes(source_bytes)
        (output / "RalSemantics.lean").write_bytes(ral_bytes)
        (output / "ScalarLowering.lean").write_bytes(scalar_bytes)
        (output / "check.py").write_bytes(checker_bytes)
        (output / "lean-toolchain").write_bytes(toolchain_bytes)
        manifest["sources"] = {
            "proof": {"path": str(source), "sha256": sha256(source_bytes)},
            "ral_semantics": {"path": str(ral_source), "sha256": sha256(ral_bytes)},
            "scalar_lowering": {"path": str(scalar_source), "sha256": sha256(scalar_bytes)},
            "checker": {"path": str(checker), "sha256": sha256(checker_bytes)},
            "toolchain": {
                "path": str(toolchain_file), "sha256": sha256(toolchain_bytes),
                "pin": toolchain_bytes.decode("utf-8").strip(),
            },
        }
        for module in MODEL_THEOREMS:
            path = checker.with_name(f"{module}.lean")
            contents = path.read_bytes()
            (output / path.name).write_bytes(contents)
            manifest["sources"][module] = {"path": str(path), "sha256": sha256(contents)}
        backend_driver = "\n".join(
            [f"import {module}" for module in MODEL_THEOREMS]
            + [f"#print axioms {module}.{name}"
               for module, names in MODEL_THEOREMS.items() for name in names]
        ) + "\n"
        (output / "BackendModels.lean").write_text(backend_driver)
        manifest["sources"]["backend_driver"] = {"sha256": sha256(backend_driver.encode())}
        # Keep the shim spelling: resolving its symlink to `elan` changes argv[0]
        # dispatch. Absolute paths also survive the explicit toolchain cwd.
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
        selected_toolchain = manifest["sources"]["toolchain"]["pin"]
        version = run_retained(
            [lean, "--version"], toolchain_dir, output, "version", args.timeout,
            selected_toolchain,
        )
        manifest["runs"]["version"] = version
        if version["exit_code"] != 0:
            raise RuntimeError("Lean --version failed; see retained version logs")
        manifest["lean"]["version"] = (output / "version.stdout").read_text().strip()
        if not manifest["lean"]["version"].startswith("Lean (version 4.36.0,") or "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in manifest["lean"]["version"]:
            raise RuntimeError(f"unexpected Lean toolchain version or commit: {manifest['lean']['version']}")
        proof = run_retained(
            [lean, "-o", str(output / "Keyed.olean"), str(output / "Keyed.lean")],
            output, output, "proof", args.timeout, selected_toolchain, output,
        )
        manifest["runs"]["proof"] = proof
        if proof["exit_code"] != 0:
            raise RuntimeError("Keyed.lean did not compile; see retained proof logs")
        model = run_retained(
            [lean, str(output / "RalSemantics.lean")], output,
            output, "source-semantics", args.timeout, selected_toolchain, output,
        )
        manifest["runs"]["source_semantics"] = model
        scalar = run_retained(
            [lean, str(output / "ScalarLowering.lean")], output,
            output, "scalar-lowering", args.timeout, selected_toolchain, output,
        )
        manifest["runs"]["scalar_lowering"] = scalar
        proof_runs = ["proof", "source-semantics", "scalar-lowering"]
        for module in MODEL_THEOREMS:
            result = run_retained(
                [lean, "-o", str(output / f"{module}.olean"), str(output / f"{module}.lean")],
                output, output, module, args.timeout, selected_toolchain, output,
            )
            manifest["runs"][module] = result
            proof_runs.append(module)
            if result["exit_code"] != 0:
                manifest["errors"].append(f"{module}.lean did not compile")
        backend = run_retained(
            [lean, str(output / "BackendModels.lean")], output, output,
            "backend-models", args.timeout, selected_toolchain, output,
        )
        manifest["runs"]["backend_models"] = backend
        proof_runs.append("backend-models")
        if backend["exit_code"] != 0:
            manifest["errors"].append("backend model axiom reports failed")
        stdout = "\n".join((output / f"{name}.stdout").read_text(errors="replace") for name in proof_runs)
        stderr = "\n".join((output / f"{name}.stderr").read_text(errors="replace") for name in proof_runs)
        combined = stdout + "\n" + stderr
        if model["exit_code"] != 0:
            manifest["errors"].append("RAL source model proof process did not exit successfully")
        if scalar["exit_code"] != 0:
            manifest["errors"].append("scalar source-to-target semantic proof process did not exit successfully")
        if re.search(r"\berror\s*:|\bsorryAx\b|declaration uses ['\"]sorry['\"]", combined):
            manifest["errors"].append("Lean reported an error or an admitted proof")
        reports: dict[str, list[str]] = {}
        for match in AXIOM_REPORT.finditer(stdout):
            theorem = match.group(1)
            dependencies = [item.strip() for item in (match.group(2) or "").split(",") if item.strip()]
            if theorem in reports:
                manifest["errors"].append(f"duplicate axiom report: {theorem}")
            reports[theorem] = dependencies
            unexpected = set(dependencies) - ALLOWED_AXIOMS
            if unexpected:
                manifest["errors"].append(f"unexpected axioms for {theorem}: {sorted(unexpected)}")
        missing = THEOREMS - reports.keys()
        extra = reports.keys() - THEOREMS
        if missing:
            manifest["errors"].append(f"missing theorem axiom reports: {sorted(missing)}")
        if extra:
            manifest["errors"].append(f"unexpected theorem axiom reports: {sorted(extra)}")
        manifest["axiom_reports"] = reports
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
