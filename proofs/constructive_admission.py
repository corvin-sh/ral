"""Check task-bound construction certificates with the existing data-only checker."""
from __future__ import annotations

import json
import shutil

from bootstrap_support.evidence import digest, save
from proofs.constructive_contract import (
    CONSTRUCTIVE_CHALLENGE_EXCLUSIONS, CONSTRUCTIVE_REQUIREMENTS, CONSTRUCTIVE_TASK_DEFINITIONS,
)


def check_constructive_admission(root, output, sysroot, environment, executable,
                                  primitive_roots, command, require, manifest):
    from proofs.admission_checks import packet_contents

    directory = output / "admission/constructive"
    directory.mkdir()
    for name in ("constructive_admission.py", "constructive_contract.py"):
        source = root / "proofs" / name
        manifest["sources"][str(source.relative_to(root))] = digest(source.read_bytes())
        shutil.copyfile(source, directory / name)
    requirements = directory / "trusted-requirements.json"
    save(requirements, {"requirements": CONSTRUCTIVE_REQUIREMENTS,
                        "fixed_definitions": CONSTRUCTIVE_TASK_DEFINITIONS})
    report = {"status": "failed", "requirements": CONSTRUCTIVE_REQUIREMENTS,
              "fixed_definitions": CONSTRUCTIVE_TASK_DEFINITIONS, "controls": [],
              "construction_rejections": [],
              "boundary": "same caller task and existing checker for generated/manual implementations; no candidate source loaded by admission"}
    manifest["constructive_admission"] = report
    packets = {}
    for label, module, roots in (
        ("challenge", "Ral.ConstructiveObligations", [r["specification"] for r in CONSTRUCTIVE_REQUIREMENTS]),
        ("candidate", "Ral.ConstructiveProofs", [r["theorem"] for r in CONSTRUCTIVE_REQUIREMENTS]),
    ):
        name = "constructive_export_" + label
        result = command(name, [str(sysroot / "bin/leanexport"), module, "--", *primitive_roots,
                                *roots, *CONSTRUCTIVE_TASK_DEFINITIONS], environment)
        ok = result["status"] == "exited" and result["returncode"] == 0
        require(ok, "constructive proof export failed: " + label)
        if not ok:
            raise RuntimeError("constructive proof export failed: " + label)
        packet = directory / (label + ".ndjson")
        shutil.copyfile(output / "commands" / name / "stdout", packet)
        packets[label] = packet
        report[label] = {"sha256": digest(packet.read_bytes()), "bytes": packet.stat().st_size}
    _, _, challenge_declarations, _, _ = packet_contents(packets["challenge"])
    excluded = CONSTRUCTIVE_CHALLENGE_EXCLUSIONS + [r["theorem"] for r in CONSTRUCTIVE_REQUIREMENTS]
    leaked = sorted(set(excluded).intersection(challenge_declarations))
    report["proof_free_challenge"] = not leaked
    report["unexpected_instance_proofs_in_challenge"] = leaked
    require(not leaked, "constructive challenge already contains instance solutions")
    if leaked:
        raise RuntimeError("constructive challenge already contains instance solutions")
    lines, names, declarations, constants, last_expression = packet_contents(packets["candidate"])

    def check(name, packet, expected_exit, marker):
        label = "constructive_admit_" + name
        record = command(label, [str(executable), "--specifications", str(packets["challenge"]),
                                str(packet), str(requirements)], environment)
        diagnostic = ((output / "commands" / label / "stdout").read_text() +
                      (output / "commands" / label / "stderr").read_text())
        passed = record["status"] == "exited" and record["returncode"] == expected_exit and marker in diagnostic
        require(passed, "constructive admission control failed: " + name)
        report["controls"].append({"name": name, "passed": passed, "exit": record["returncode"],
                                   "expected_exit": expected_exit, "sha256": digest(packet.read_bytes()),
                                   "requirements_sha256": digest(requirements.read_bytes()),
                                   "elapsed_seconds": record["elapsed_seconds"]})

    def emit(name, omitted=(), appended=()):
        path = directory / (name + ".ndjson")
        with path.open("x") as handle:
            for index, line in enumerate(lines):
                if index not in omitted:
                    handle.write(line)
            for item in appended:
                handle.write(json.dumps(item, separators=(",", ":")) + "\n")
        return path

    check("generated_and_manual", packets["candidate"], 0, '"status":"accepted"')
    first_name = CONSTRUCTIVE_REQUIREMENTS[0]["theorem"]
    first_index, first_kind, first = declarations[first_name]
    _, _, other = declarations[CONSTRUCTIVE_REQUIREMENTS[1]["theorem"]]
    check("different_task_proof", emit("different_task_proof", {first_index}, [
        {first_kind: {**first, "type": other["type"], "value": other["value"]}}]),
        1, "certificate does not prove the required specification")
    for name, target, replacement in (
        ("changed_parameter", "Ral.Constructive.Sorting.Examples.firstProjection",
         "Ral.Constructive.Sorting.Examples.secondProjection"),
        ("changed_component_contract", "Ral.Constructive.Pipeline.Examples.incrementContract",
         "Ral.Constructive.Pipeline.Examples.plusTask"),
        ("changed_implementation", "Ral.Constructive.Pipeline.Examples.arithmeticDefinition",
         "Ral.Constructive.Pipeline.Examples.incrementDefinition"),
    ):
        index, kind, declaration = declarations[target]
        changed = {kind: {**declaration, "value": declarations[replacement][2]["value"]}}
        check(name, emit(name, {index}, [changed]), 1, "Const does not match")
    for name, target in (
        ("unproved_parameter_law", "Ral.Constructive.Proofs.parameterLaw"),
        ("unproved_plan_premises", "Ral.Constructive.Proofs.arithmeticPlanValid"),
    ):
        index, kind, declaration = declarations[target]
        check(name, emit(name, {index}, [{kind: {**declaration, "value": constants["True.intro"]}}]),
              1, "kernel rejected the solution")
    spec_index, spec_kind, spec = declarations[CONSTRUCTIVE_REQUIREMENTS[0]["specification"]]
    check("weakened_task", emit("weakened_task", {spec_index, first_index}, [
        {spec_kind: {**spec, "value": constants["True"]}},
        {first_kind: {**first, "value": constants["True.intro"]}},
    ]), 1, "Const does not match")
    parameter_index = declarations["Ral.Constructive.Proofs.parameterLaw"][0]
    check("omitted_parameter_obligation", emit("omitted_parameter_obligation", {parameter_index}),
          1, "required theorem absent")
    fresh = last_expression + 1
    check("alternative_valid_proof", emit("alternative_valid_proof", {first_index}, [
        {"ie": fresh, "bvar": 0},
        {"ie": fresh + 1, "lam": {"name": 0, "type": first["type"], "body": fresh, "binderInfo": "default"}},
        {"ie": fresh + 2, "app": {"fn": fresh + 1, "arg": first["value"]}},
        {first_kind: {**first, "value": fresh + 2}},
    ]), 0, '"status":"accepted"')

    # These fail during typed construction, before any completed Solution or native code is admitted.
    # Each false condition also has a checked semantic refutation in the library's proof closure.
    bad_constructions = {
        "wrong_key_law": (
            "open Ral.Constructive.Sorting Ral.Constructive.Sorting.Examples\n"
            "def counterfeit : Parameter firstKey := ⟨secondProjection, firstProjection_certificate⟩\n",
            "Ral.Constructive.Sorting.keyMismatch_rejects, instantiated at row (1,9)"),
        "missing_intermediate_precondition": (
            "open Ral.Constructive.Pipeline Ral.Constructive.Pipeline.Examples\n"
            "def counterfeit : (Plan.compose (.component (increment 0)) (.component (increment 2))).Valid :=\n"
            "  ⟨incrementValid 0, incrementValid 2, incrementCompatible⟩\n",
            "Ral.Constructive.Pipeline.Examples.impossibleIncrementCompatibility"),
        "undischarged_component_premise": (
            "open Ral.Constructive.Pipeline Ral.Constructive.Pipeline.Examples\n"
            "def counterfeit : (Plan.component unavailableIncrement).Valid :=\n"
            "  ⟨(incrementCertificate 0).strengthen (fun (_ : False) => True.intro), True.intro⟩\n",
            "Ral.Constructive.Pipeline.Examples.unavailablePremiseRejected"),
        "other_task_certificate": (
            "open Ral.Constructive.Pipeline.Examples\n"
            "theorem counterfeit : otherArithmeticTask.law arithmeticDefinition.implementation :=\n"
            "  arithmeticSolution.solves\n",
            "Ral.Constructive.Pipeline.Examples.otherTaskRejected"),
    }
    for name, (body, refutation) in bad_constructions.items():
        source = directory / (name + ".lean")
        source.write_text("import Ral.ConstructiveProofs\n" + body)
        label = "constructive_reject_" + name
        record = command(label, [str(sysroot / "bin/lean"), str(source)], environment)
        diagnostic = ((output / "commands" / label / "stdout").read_text() +
                      (output / "commands" / label / "stderr").read_text()).lower()
        semantic_type_failure = "type mismatch" in diagnostic and not any(
            marker in diagnostic for marker in ("unknown identifier", "unknown constant", "failed to import", "unexpected token"))
        passed = record["status"] == "exited" and record["returncode"] == 1 and semantic_type_failure
        require(passed, "constructive premise rejection failed: " + name)
        report["construction_rejections"].append({"name": name, "passed": passed,
            "exit": record["returncode"], "source_sha256": digest(source.read_bytes()),
            "refutation": refutation})
    report["certificate_compile_seconds"] = manifest["commands"]["ConstructiveProofs"]["elapsed_seconds"]
    report["independent_check_seconds"] = manifest["commands"]["constructive_admit_generated_and_manual"]["elapsed_seconds"]
    if all(control["passed"] for control in report["controls"] + report["construction_rejections"]):
        report["status"] = "passed"
    save(directory / "results.json", report)
