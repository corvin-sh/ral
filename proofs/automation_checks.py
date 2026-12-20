"""Actual operational VC execution and proof-free specification admission."""
from __future__ import annotations

import json
import shutil

from bootstrap_support.evidence import digest, save


RUNTIME_CASES = {
    "vc-append-exact-capacity": 3, "vc-append-surplus-capacity": 4,
    "vc-append-empty-first": 3, "vc-append-empty-second": 3,
    "vc-append-empty-chunks": 3, "vc-append-duplicates-ordered": 3,
    "vc-append-zero-capacity-empty": 3, "vc-append-first-rejection": 3,
    "vc-append-second-rejection": 3, "vc-append-invalid-old": 3,
    "vc-effects-exact": 1, "vc-effects-surplus": 1,
    "vc-effects-failure-reached-world": 1, "vc-effects-step-reached-prefix": 1,
    "vc-effects-cell-refuses-publication": 1, "vc-publication-refusal": 1,
    "vc-publication-surplus": 1, "vc-zero-steps-evaluate": 1, "vc-zero-steps-done": 1,
}


def check_automation(root, output, lean, environment, manifest, execute, require):
    from proofs.solver_checks import check_solver

    result = execute("automation_runtime", [lean, "--run", str(output / "Ral/VCScenarios.lean")])
    require(result["status"] == "exited" and result["returncode"] == 0,
            "actual operational VC scenarios failed")
    rows = [json.loads(line) for line in (output / "commands/automation_runtime/stdout").read_text().splitlines()]
    observed = {row["case"]: row["evaluations"] for row in rows}
    require(len(rows) == len(observed) and observed == RUNTIME_CASES,
            "operational VC scenarios or boundary evaluations omitted/duplicated")
    require(all(row["status"] == "passed" and len(row["runs"]) == row["evaluations"] for row in rows),
            "actual operational outcome assertions failed")
    manifest["automation_runtime_observations"] = rows
    manifest["automation_runtime_evaluations"] = sum(row["evaluations"] for row in rows)
    queries = []
    for path in sorted((output / "automation/queries").glob("*/solver/response.json")):
        response = json.loads(path.read_text())
        reconstruction_path = path.parent.parent / "reconstruction.json"
        reconstruction = json.loads(reconstruction_path.read_text())
        require(response["status"] == "unsat" and response["returncode"] == 0 and
                reconstruction["status"] == "constructed_not_yet_independently_admitted",
                "client proof search did not complete independently reconstructed obligations")
        queries.append({"path": str(path.parent.relative_to(output)), "response": response,
                        "reconstruction": reconstruction,
                        "request_sha256": digest((path.parent / "request.json").read_bytes())})
    manifest["automation_client_queries"] = queries
    check_solver(root, output, lean, environment, manifest, require)


def check_automation_admission(root, output, sysroot, environment, executable, primitive_roots,
                               command, require, manifest):
    from proofs.admission_checks import packet_contents

    directory = output / "admission/requirements"
    directory.mkdir()
    requirements = [
        {"specification": "Ral.Library.AppendTwoSpecification", "theorem": "Ral.Library.appendTwo_verified"},
        {"specification": "Ral.Library.AppendTwoRejectSpecification", "theorem": "Ral.Library.appendTwo_reject_verified"},
    ]
    definitions = ["Ral.VC.controlWP", "Ral.VC.satisfies", "Ral.Library.appendTwo"]
    required = directory / "trusted-requirements.json"
    save(required, {"requirements": requirements, "fixed_definitions": definitions})
    record = {"status": "failed", "requirements": requirements, "fixed_definitions": definitions, "controls": []}
    manifest["specification_admission"] = record
    packets = {}
    for label, module, targets in (
        ("challenge", "Ral.BufferedClient", [entry["specification"] for entry in requirements]),
        ("candidate", "Ral.BufferedClientProof", [entry["theorem"] for entry in requirements]),
    ):
        result = command("requirements_export_" + label,
                         [str(sysroot / "bin/leanexport"), module, "--", *primitive_roots, *targets, *definitions],
                         environment)
        require(result["status"] == "exited" and result["returncode"] == 0,
                "specification packet export failed: " + label)
        if result["returncode"] != 0:
            return
        packet = directory / (label + ".ndjson")
        shutil.copyfile(output / "commands" / ("requirements_export_" + label) / "stdout", packet)
        packets[label] = packet
        record[label] = {"sha256": digest(packet.read_bytes()), "bytes": packet.stat().st_size}
    _, _, challenge_declarations, _, _ = packet_contents(packets["challenge"])
    record["proof_free_challenge"] = all(entry["theorem"] not in challenge_declarations for entry in requirements)
    require(record["proof_free_challenge"],
            "challenge incorrectly requires pre-existing proofs of new specifications")
    lines, names, declarations, constants, last_expression = packet_contents(packets["candidate"])

    def check(name, packet, expected_exit, marker, targets=required):
        label = "requirements_" + name
        result = command(label, [str(executable), "--specifications", str(packets["challenge"]),
                                 str(packet), str(targets)], environment)
        diagnostic = ((output / "commands" / label / "stdout").read_text() +
                      (output / "commands" / label / "stderr").read_text())
        good = result["status"] == "exited" and result["returncode"] == expected_exit and marker in diagnostic
        require(good, "specification admission control failed: " + name)
        record["controls"].append({"name": name, "passed": good, "exit": result["returncode"],
                                   "expected_exit": expected_exit, "sha256": digest(packet.read_bytes()),
                                   "requirements_sha256": digest(targets.read_bytes()),
                                   "elapsed_seconds": result["elapsed_seconds"]})

    check("generated_proofs", packets["candidate"], 0, '"status":"accepted"')
    positive_name, negative_name = [entry["theorem"] for entry in requirements]
    positive_index, positive_kind, positive = declarations[positive_name]
    negative_index, _, negative = declarations[negative_name]
    spec_index, spec_kind, specification = declarations[requirements[0]["specification"]]

    def emit(name, omitted=(), appended=()):
        path = directory / (name + ".ndjson")
        with path.open("x") as handle:
            for index, line in enumerate(lines):
                if index not in omitted:
                    handle.write(line)
            for item in appended:
                handle.write(json.dumps(item, separators=(",", ":")) + "\n")
        return path

    variant = emit("different_goal_valid_proof", {positive_index}, [
        {positive_kind: {**positive, "type": negative["type"], "value": negative["value"]}}])
    check("different_goal_valid_proof", variant, 1, "certificate does not prove the required specification")
    check("omitted_rejection_obligation", emit("omitted_rejection_obligation", {negative_index}),
          1, "required theorem absent")
    check("corrupt_proof", emit("corrupt_proof", {positive_index}, [
        {positive_kind: {**positive, "value": constants["True.intro"]}}]),
        1, "kernel rejected the solution")
    check("weakened_specification", emit("weakened_specification", {spec_index, positive_index}, [
        {spec_kind: {**specification, "value": constants["True"]}},
        {positive_kind: {**positive, "value": constants["True.intro"]}}]),
        1, "Const does not match")
    check("missing_specification", emit("missing_specification", {spec_index}), 1, "Const not found")
    for name, target in (("changed_program", "Ral.Library.appendTwo"),
                         ("changed_wp", "Ral.VC.controlWP")):
        index, kind, declaration = declarations[target]
        check(name, emit(name, {index}, [{kind: {**declaration, "value": constants["True.intro"]}}]),
              1, "Const does not match")
    # Fault is an inductive type, not a definition hole. Its declaration must
    # still be pinned transitively through satisfies/controlWP.
    for index, line in enumerate(lines):
        item = json.loads(line)
        altered = False
        for datatype in item.get("inductive", {}).get("types", []):
            if names[datatype["name"]] == "Ral.VC.Fault":
                datatype["ctors"] = list(reversed(datatype["ctors"]))
                altered = True
        if altered:
            check("changed_fault_type", emit("changed_fault_type", {index}, [item]),
                  1, "Const does not match")
            break
    else:
        raise ValueError("exported VC fault datatype was not found for the binding control")
    fresh_name, fresh_expression = max(names) + 1, last_expression + 1
    check("forbidden_axiom", emit("forbidden_axiom", {positive_index}, [
        {"in": fresh_name, "str": {"pre": 0, "str": "unapproved_automation_axiom"}},
        {"axiom": {"name": fresh_name, "levelParams": [], "type": positive["type"], "isUnsafe": False}},
        {"ie": fresh_expression, "const": {"name": fresh_name, "us": []}},
        {positive_kind: {**positive, "value": fresh_expression}},
    ]), 1, "Illegal axiom detected")
    check("alternative_valid_proof", emit("alternative_valid_proof", {positive_index}, [
        {"ie": fresh_expression, "bvar": 0},
        {"ie": fresh_expression + 1, "lam": {"name": 0, "type": positive["type"],
            "body": fresh_expression, "binderInfo": "default"}},
        {"ie": fresh_expression + 2, "app": {"fn": fresh_expression + 1, "arg": positive["value"]}},
        {positive_kind: {**positive, "value": fresh_expression + 2}},
    ]), 0, '"status":"accepted"')
    empty = directory / "empty-requirements.json"
    save(empty, {"requirements": [], "fixed_definitions": definitions})
    check("empty_requirements", packets["candidate"], 1, "nonempty trusted specification requirements", empty)
    duplicate = directory / "duplicate-requirements.json"
    save(duplicate, {"requirements": [requirements[0], requirements[0]], "fixed_definitions": definitions})
    check("duplicate_requirements", packets["candidate"], 1, "duplicate specification", duplicate)
    if record["proof_free_challenge"] and all(control["passed"] for control in record["controls"]):
        record["status"] = "passed"
    record["solver_gate_is_not_proof"] = True
    record["search_seconds"] = manifest["commands"]["BufferedClientProof"]["elapsed_seconds"]
    record["independent_check_seconds"] = manifest["commands"]["requirements_generated_proofs"]["elapsed_seconds"]
    record["review_boundary"] = "caller-owned immutable challenge bytes and requirement roots; both packets parsed as data; no candidate source is loaded"
