"""Actual solver transport and original-goal reconstruction controls for the checker."""
from __future__ import annotations

import json
import math
from pathlib import Path
import signal

from bootstrap_support.evidence import digest, run, save, command_timeout
from proofs.check import ALLOWED_AXIOMS, AXIOM_REPORT


def check_solver(root, output, lean, environment, manifest, require):
    """Retain ten protocol controls and five proof controls; never admit their roots.

    ``require(bool, message)`` is the runner's accumulating requirement callback.
    The runner must supply a compiled frozen Ral.Solver and its frozen transport.
    """
    root, output = Path(root).absolute(), Path(output).absolute()
    directory = output / "automation/solver"
    directory.mkdir(parents=True, exist_ok=False)
    protocol = directory / "protocol"
    protocol.mkdir()
    proofs = directory / "proofs"
    proofs.mkdir()
    bridge = output / "solver_bridge.py"
    frozen = output / "Ral/Solver.lean"
    manifest["solver_protocol"] = []
    manifest["solver_proof_controls"] = []
    manifest.setdefault("commands", {})
    manifest.setdefault("sources", {})["proofs/solver_checks.py"] = digest(
        (root / "proofs/solver_checks.py").read_bytes())

    def command(name, argv, env=None):
        label = "solver_" + name
        record = run(label, argv, output, output / "commands" / label, timeout=command_timeout(manifest), env=environment if env is None else env)
        manifest["commands"][label] = record
        return record

    def text(record, stream="stdout"):
        return (output / "commands" / record["label"] / stream).read_text(
            encoding="utf-8", errors="replace")

    def load(path):
        try:
            value = json.loads(path.read_text(encoding="utf-8"))
            return value if isinstance(value, dict) else {}
        except (OSError, ValueError):
            return {}

    def hashes(path):
        return {str(file.relative_to(output)): digest(file.read_bytes())
                for file in sorted(path.rglob("*")) if file.is_file()}

    def response_shape(response):
        elapsed = response.get("elapsed_seconds")
        return (set(response) == {"status", "elapsed_seconds", "output", "returncode", "reason"}
                and isinstance(elapsed, (int, float)) and not isinstance(elapsed, bool)
                and math.isfinite(elapsed) and elapsed >= 0
                and isinstance(response.get("reason"), str))

    unsat = "(set-logic QF_LIA)\n(assert false)\n(check-sat)\n(exit)\n"
    sat = "(set-logic QF_LIA)\n(declare-const n Int)\n(assert (>= n 0))\n(check-sat)\n(exit)\n"
    limited = ("(set-logic QF_LIA)\n(set-option :rlimit 1)\n"
               "(declare-const x Int)\n(declare-const y Int)\n"
               "(assert (>= x 0))\n(assert (>= y 0))\n"
               "(assert (= (+ (* 3 x) (* 7 y)) 100001))\n(check-sat)\n(exit)\n")
    missing = str(protocol / "nonexistent-z3-executable")
    cases = [
        ("unsat", {"smt2": unsat}, "unsat", "exited"),
        ("sat", {"smt2": sat}, "sat", "exited"),
        ("unknown", {"smt2": limited}, "unknown", "exited"),
        ("external_timeout", {"smt2": sat, "timeout_seconds": 0}, "timeout", "timeout"),
        ("malformed_smt", {"smt2": "(set-logic QF_LIA)\n(assert (= missing 0))\n(check-sat)\n"},
         "error", "exited"),
        ("multiple_statuses", {"smt2": sat.replace("(exit)", "(check-sat)\n(exit)")}, "error", "exited"),
        ("malformed_request", '{"smt2":', "error", "invalid_request"),
        ("duplicate_fields", '{"smt2":"(check-sat)","solver":"z3","solver":"z3","timeout_seconds":5}',
         "error", "invalid_request"),
        ("missing_executable", {"smt2": sat, "solver": missing}, "error", "launch_error"),
    ]
    for name, request, status, child_state in cases:
        case = protocol / name
        case.mkdir()
        request_path = case / "request.json"
        if isinstance(request, str):
            request_path.write_text(request, encoding="utf-8")
        else:
            save(request_path, {"solver": "z3", "timeout_seconds": 5, **request})
        result_dir = case / "result"
        record = command("protocol_" + name, ["python3", str(bridge), str(request_path), str(result_dir)])
        try:
            response = json.loads(text(record))
            if not isinstance(response, dict):
                response = {}
        except ValueError:
            response = {}
        receipt = load(result_dir / "command.json")
        stdout = (result_dir / "stdout").read_bytes() if (result_dir / "stdout").is_file() else b""
        stderr = (result_dir / "stderr").read_bytes() if (result_dir / "stderr").is_file() else b""
        started = child_state in ("exited", "timeout")
        expected = {"status": status, "cli_exit": 0 if status == "unsat" else 1,
                    "child_state": child_state, "process_started": started}
        observed = {"status": response.get("status"), "cli_exit": record["returncode"],
                    "child_state": receipt.get("status"), "process_started": receipt.get("process_started")}
        good = (observed == expected and record["status"] == "exited" and not text(record, "stderr").strip()
                and response_shape(response) and response.get("output") == str(result_dir)
                and response == load(result_dir / "response.json")
                and response.get("returncode") == receipt.get("returncode")
                and receipt.get("request_sha256") == digest(request_path.read_bytes())
                and receipt.get("stdout_sha256") == digest(stdout)
                and receipt.get("stderr_sha256") == digest(stderr))
        if started:
            identity = receipt.get("solver_identity", {})
            good = good and isinstance(receipt.get("pid"), int) and bool(identity.get("resolved")) and bool(identity.get("sha256"))
        if status in ("unsat", "sat", "unknown"):
            good = good and receipt.get("returncode") == 0 and stdout.strip() == status.encode() and not stderr.strip()
        elif name == "external_timeout":
            good = good and receipt.get("returncode") == -signal.SIGKILL
        elif name == "malformed_smt":
            good = good and receipt.get("returncode") not in (None, 0) and b"(error" in stdout + stderr
        elif name == "multiple_statuses":
            good = good and receipt.get("returncode") == 0 and stdout.split() == [b"sat", b"sat"] and not stderr.strip()
        else:
            good = good and receipt.get("returncode") is None
        row = {"name": name, "expected": expected, "observed": observed, "passed": bool(good),
               "response": response, "child_returncode": receipt.get("returncode"),
               "child_pid": receipt.get("pid"), "hashes": hashes(case),
               "costs": {"cli_seconds": record["elapsed_seconds"], "solver_seconds": receipt.get("elapsed_seconds"),
                         "transport_seconds": response.get("elapsed_seconds")}}
        manifest["solver_protocol"].append(row)
        require(good, "solver protocol control failed: " + name)

    # Reuse real UNSAT evidence, never a prewritten stand-in, and compare every byte.
    existing = protocol / "unsat/result"
    before = hashes(existing)
    record = command("protocol_existing_output", ["python3", str(bridge),
                     str(protocol / "unsat/request.json"), str(existing)])
    try:
        response = json.loads(text(record))
        if not isinstance(response, dict):
            response = {}
    except ValueError:
        response = {}
    after = hashes(existing)
    expected = {"status": "error", "cli_exit": 1, "preserved": True}
    observed = {"status": response.get("status"), "cli_exit": record["returncode"],
                "preserved": bool(before) and before == after}
    good = (observed == expected and record["status"] == "exited" and response_shape(response)
            and response.get("output") == str(existing) and response.get("returncode") is None
            and not text(record, "stderr").strip())
    manifest["solver_protocol"].append({"name": "existing_output", "expected": expected, "observed": observed,
        "passed": bool(good), "response": response, "hashes": after, "hashes_before": before,
        "costs": {"cli_seconds": record["elapsed_seconds"], "transport_seconds": response.get("elapsed_seconds")}})
    require(good, "solver protocol control failed: existing_output")

    false_source = "import Ral.Solver\ntheorem false_nat (n : Nat) : n > 0 := by\n  ral_smt\n"
    fixtures = [
        ("prefix_bound", "import Ral.Solver\n"
         "theorem solver_prefix_bound (used first second capacity : Nat)\n"
         "    (bound : used + (first + second) ≤ capacity) : used + first ≤ capacity := by\n"
         "  ral_smt\n#print axioms solver_prefix_bound\n", ["unsat"], "", True),
        ("false_nat", false_source, ["sat"], "solver did not authorize reconstruction (sat)", False),
        ("nonlinear", "import Ral.Solver\ntheorem nonlinear (n : Nat) : n * n ≥ 0 := by\n  ral_smt\n",
         [], "outside the supported propositional linear Nat/Int fragment", False),
        ("incomplete_conjunction", "import Ral.Solver\n"
         "theorem incomplete_conjunction (n : Nat) : n ≤ n + 1 ∧ n > 0 := by\n"
         "  constructor\n  · ral_smt\n", ["unsat"], "unsolved goals", False),
    ]

    def proof_control(name, source, expected_statuses, diagnostic, succeeds, env, prerequisite=True):
        case = proofs / name
        case.mkdir()
        source_path = case / (name + ".lean")
        source_path.write_text(source, encoding="utf-8")
        evidence = case / "goals"
        record = command("proof_" + name, [lean, "-Dral.smt.bridge=" + str(bridge),
                         "-Dral.smt.output=" + str(evidence), str(source_path)], env)
        compiler_text = text(record) + text(record, "stderr")
        goals = []
        for goal in sorted(evidence.glob("goal-*")):
            response = load(goal / "solver/response.json")
            receipt = load(goal / "solver/command.json")
            reconstruction = load(goal / "reconstruction.json")
            goals.append({"directory": str(goal.relative_to(output)), "response": response,
                          "receipt": receipt, "reconstruction": reconstruction,
                          "request": load(goal / "request.json")})
        statuses = [goal["response"].get("status") for goal in goals]
        reconstructions = [goal["reconstruction"].get("status") for goal in goals]
        expected_reconstruction = (["rejected"] if name == "corrupted_producer" else
                                   ["constructed_not_yet_independently_admitted"] if "unsat" in expected_statuses else
                                   [None] * len(expected_statuses))
        good = (prerequisite and record["status"] == "exited"
                and record["returncode"] == (0 if succeeds else 1)
                and statuses == expected_statuses and reconstructions == expected_reconstruction
                and (not diagnostic or diagnostic in compiler_text))
        for goal in goals:
            response, receipt = goal["response"], goal["receipt"]
            solver_dir = output / goal["directory"] / "solver"
            raw_stdout = (solver_dir / "stdout").read_bytes() if (solver_dir / "stdout").is_file() else b""
            good = (good and response_shape(response) and receipt.get("process_started") is True
                    and receipt.get("status") == "exited" and receipt.get("returncode") == 0
                    and response.get("returncode") == 0 and raw_stdout.strip() == response.get("status", "").encode()
                    and receipt.get("stdin_sha256") == digest(goal["request"].get("smt2", "").encode()))
        axioms = {}
        if succeeds:
            matches = list(AXIOM_REPORT.finditer(compiler_text))
            axioms = {match.group(1): [item.strip() for item in (match.group(2) or "").split(",") if item.strip()]
                      for match in matches}
            good = (good and len(matches) == 1 and set(axioms) == {"solver_prefix_bound"}
                    and set(axioms["solver_prefix_bound"]) <= ALLOWED_AXIOMS)
        if name == "corrupted_producer":
            good = (good and len(goals) == 1
                    and "(assert false)\n(check-sat)" in goals[0]["request"].get("smt2", "")
                    and bool(goals[0]["reconstruction"].get("error")))
        row = {"name": name, "outcome": "passed" if good else "failed",
               "expected": {"compiler_exit": 0 if succeeds else 1, "solver_statuses": expected_statuses,
                            "reconstruction_statuses": expected_reconstruction, "diagnostic": diagnostic},
               "compiler_status": record["status"], "compiler_exit": record["returncode"],
               "diagnostic": compiler_text, "actual_solver_statuses": statuses,
               "reconstruction_statuses": reconstructions, "axioms": axioms, "goals": goals,
               "LEAN_PATH": env.get("LEAN_PATH"), "hashes": hashes(case),
               "costs": {"compiler_seconds": record["elapsed_seconds"],
                         "solver_seconds": [goal["receipt"].get("elapsed_seconds") for goal in goals],
                         "reconstruction_nanoseconds": [goal["reconstruction"].get("elapsed_nanoseconds") for goal in goals]}}
        manifest["solver_proof_controls"].append(row)
        require(good, "solver proof control failed: " + name)

    env = {**environment, "LEAN_PATH": str(output)}
    for fixture in fixtures:
        proof_control(*fixture, env)

    # Change one assertion in a separate producer, leaving the frozen source intact.
    mutation = directory / "mutation"
    (mutation / "Ral").mkdir(parents=True)
    original = frozen.read_text(encoding="utf-8")
    needle = '  script := script ++ s!"(assert (not {conclusion}))\\n(check-sat)\\n(exit)\\n"'
    replacement = '  script := script ++ s!"(assert false)\\n(check-sat)\\n(exit)\\n"'
    count = original.count(needle)
    mutation_record = {"original_sha256": digest(frozen.read_bytes()), "replacement_count": count,
                       "expected_replacement_count": 1, "needle": needle, "replacement": replacement,
                       "admitted_roots": []}
    require(count == 1, "solver corrupted-producer mutation requires exactly one final assertion")
    if count == 1:
        mutant = mutation / "Ral/Solver.lean"
        mutant.write_text(original.replace(needle, replacement, 1), encoding="utf-8")
        mutation_record["mutant_sha256"] = digest(mutant.read_bytes())
        mutant_env = {**environment, "LEAN_PATH": str(mutation)}
        compiled = command("mutant_compile", [lean, "-R", str(mutation), "-o",
                           str(mutation / "Ral/Solver.olean"), str(mutant)], mutant_env)
        compiled_ok = compiled["status"] == "exited" and compiled["returncode"] == 0
        mutation_record["compile"] = compiled
        require(compiled_ok, "solver corrupted-producer module did not compile")
        proof_control("corrupted_producer", false_source, ["unsat"], "omega", False,
                      mutant_env, prerequisite=compiled_ok)
    else:
        manifest["solver_proof_controls"].append({"name": "corrupted_producer", "outcome": "failed",
            "diagnostic": "exact single assertion mutation unavailable; no mutant was executed",
            "actual_solver_statuses": [], "mutation": mutation_record})
    mutation_record["frozen_preserved"] = digest(frozen.read_bytes()) == mutation_record["original_sha256"]
    require(mutation_record["frozen_preserved"], "frozen solver source changed during mutation control")
    save(mutation / "mutation.json", mutation_record)
    manifest["solver_mutation"] = mutation_record
    save(directory / "summary.json", {"protocol": manifest["solver_protocol"],
                                      "proof_controls": manifest["solver_proof_controls"],
                                      "mutation": mutation_record})
