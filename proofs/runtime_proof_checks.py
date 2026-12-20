"""Retain kernel-checked effect counterclaims and actual-definition mutations.

These controls concern the finite Lean semantics, not host pointer uniqueness,
complete active-role discovery, byte-write atomicity, durability, or Rust safety.
The caller runs this helper only after compiling the frozen dependency closure.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import shutil

from bootstrap_support.evidence import digest, run, save, command_timeout


IMPORTS = """import Ral.EffectPermissions
import Ral.RuntimeEffects
import Ral.RuntimeEffectPrograms

open Ral.Native Ral.Native.Effects Ral.Native.External
namespace RuntimeProofControl

def owner : Permissions := ⟨[], [1, 2], false⟩
def loan : Permissions × Permissions := sharedBorrow owner 1 (by decide)
def reader : Permissions := loan.2
def initial : Ral.Native.World := ⟨[.pair (.nat 3) (.nat 5), .nat 7, .nat 23], [.nat 41]⟩
def emitControl : Control := .returning (.nat 8) (.emit .done)
def failAfterEmit : Control := .returning (.nat 8) (.emit (.bind [] (.fail 77) .done))

"""

# Every negative has a separately compiled proof of its negation. In particular,
# a misspelled API or ill-typed proposition cannot count as semantic rejection.
CLAIMS = {
    "readonly_borrower_writes":
        "codeAllowed reader (.put 1 (.literal (.nat 8))) = true",
    "suspended_owner_writes":
        "writeAllowed loan.1 1 = true",
    "active_borrower_restores_exclusive":
        "restorationAllowed owner [reader] = true",
    "silent_publication_removes_memory_conflict":
        "compatible { owner with publish := false } reader = true",
    "rollback_restores_entire_world_after_emit":
        "(run .rollbackOnFailure (fun _ => .accepted) 0 3 3 failAfterEmit initial).world = initial",
    "rollback_refunds_spent_credits":
        "(run .rollbackOnFailure (fun _ => .accepted) 0 3 3 failAfterEmit initial).cellsLeft = 3",
    "io_failure_refunds_step":
        "(drive (fun _ => .failed 9) 0 1 2 emitControl initial).stepsLeft = 1",
    "io_failure_refunds_cells":
        "(drive (fun _ => .failed 9) 0 1 2 emitControl initial).cellsLeft = 2",
    "cell_refusal_publishes":
        "(drive (fun _ => .accepted) 0 1 1 emitControl initial).world.eventsRev = [.nat 8, .nat 41]",
    "cell_refusal_refunds_step":
        "(drive (fun _ => .accepted) 0 1 1 emitControl initial).stepsLeft = 1",
}

POSITIVE = """theorem borrowed_permissions :
    compatible loan.1 reader = true ∧
    readAllowed reader 1 = true ∧
    writeAllowed reader 1 = false ∧
    writeAllowed loan.1 1 = false ∧
    codeAllowed loan.1 (.put 2 (.get 2)) = true ∧
    restorationAllowed owner [reader] = false ∧
    restorationAllowed owner [] = true := by decide

theorem actual_borrowed_client :
    codeAllowed loan.1 (compile Ral.RuntimeEffectPrograms.borrowed) = true ∧
    codeAllowed reader (compile Ral.RuntimeEffectPrograms.readonly) = true := by decide

theorem rollback_keeps_acknowledged_event :
    run .rollbackOnFailure (fun _ => .accepted) 0 3 3 failAfterEmit initial =
      .language (.failure 77 { initial with eventsRev := [.nat 8, .nat 41] } 0 0) := by decide

theorem failed_io_is_debited_not_acknowledged :
    drive (fun _ => .failed 9) 0 1 2 emitControl initial =
      .ioFailure 9 (.nat 8) initial 0 0 := by decide

theorem resource_refusal_precedes_publication :
    drive (fun _ => .failed 9) 0 1 1 emitControl initial =
      .language (.resource .cells initial 0 1) ∧
    drive (fun _ => .accepted) 0 0 2 emitControl initial =
      .language (.resource .steps initial 0 2) := by decide
"""

MUTATIONS = (
    {
        "name": "put_ignores_ownership",
        "module": "EffectPermissions",
        "namespace": "Ral.Native.Effects",
        "split": "/-- No typing or budget-escape premise: malformed targets are framed too. -/\ntheorem step_safe ",
        "theorem": "theorem step_safe ",
        "after_theorem": "\ndef outcomeWorld ",
        "old": "  | .put address value => writeAllowed p address && codeAllowed p value",
        "new": "  | .put _ value => codeAllowed p value",
    },
    {
        "name": "rollback_erases_publications",
        "module": "RuntimeEffects",
        "namespace": "Ral.Native.External",
        "split": "@[simp] theorem policy_keep ",
        "theorem": "theorem policy_preserves_events ",
        "after_theorem": "\ntheorem policy_preserves_budgets ",
        "old": "    if outcome.successful then outcome else outcome.withMemory initial.memory",
        "new": """    if outcome.successful then outcome else
      match outcome with
      | .language (.success value _ steps cells) =>
        .language (.success value initial steps cells)
      | .language (.failure code _ steps cells) =>
        .language (.failure code initial steps cells)
      | .language (.resource kind _ steps cells) =>
        .language (.resource kind initial steps cells)
      | .language (.stuck _ steps cells) => .language (.stuck initial steps cells)
      | .ioFailure code attempted _ steps cells =>
        .ioFailure code attempted initial steps cells""",
    },
)


def _diagnostics(output, label):
    messages, unparsed = [], []
    for stream in ("stdout", "stderr"):
        path = output / "commands" / label / stream
        for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line.strip():
                continue
            try:
                message = json.loads(line)
            except json.JSONDecodeError:
                unparsed.append({"stream": stream, "text": line})
                continue
            if not isinstance(message, dict) or "severity" not in message:
                unparsed.append({"stream": stream, "text": line})
            else:
                messages.append(message)
    return messages, unparsed


def _compiled(record):
    return (record["status"] == "exited" and record["returncode"] == 0
            and not record["errors"] and not record["warnings"]
            and not record["unparsed_diagnostics"])


def _rejection(record, source, body_lines):
    """Accept only errors in a prevalidated theorem body, never import/header errors."""
    if record["status"] != "exited":
        return "process_" + record["status"]
    if record["returncode"] == 0:
        return "false_claim_accepted"
    if record["unparsed_diagnostics"]:
        return "unclassified_diagnostics"
    if record["warnings"]:
        return "unexpected_warning"
    if not record["errors"]:
        return "failure_without_lean_error"
    for error in record["errors"]:
        line = error.get("pos", {}).get("line", -1)
        filename = error.get("fileName")
        if filename is not None and Path(filename).name != source.name:
            return "error_in_other_source"
        if not body_lines[0] <= line <= body_lines[1]:
            return "error_outside_theorem_body"
    return "semantic_rejection"


def _closure(output, modules):
    """Collect real local imports; Lean/Std remain explicit toolchain premises."""
    result, external = {}, set()

    def visit(module):
        if module in result:
            return
        path = output / (module.replace(".", "/") + ".lean")
        source = path.read_text(encoding="utf-8")
        result[module] = path
        for line in source.splitlines():
            match = re.fullmatch(r"\s*import\s+([A-Za-z0-9_. ]+)\s*", line)
            if match:
                for dependency in match.group(1).split():
                    if dependency.startswith("Ral."):
                        visit(dependency)
                    else:
                        external.add(dependency)

    for module in modules:
        visit(module)
    return result, sorted(external)


def check_runtime_proof_controls(root, output, lean, environment, manifest, execute, require):
    """Run only when called by the parent; preserve every command and failed source.

    As in native_proof_checks, isolated runs use evidence.run: the supplied execute
    closure has no cwd/env override and cannot select a private LEAN_PATH.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "runtime-proof-controls"
    directory.mkdir()
    report = {"passed": False, "sources": {}, "positive": None, "negative_claims": [],
              "mutations": [], "unsupported_claims": [],
              "scope": "Lean finite permission, borrow, publication, rollback and credit semantics",
              "external_premises": ["Lean kernel/toolchain", "complete supplied active-role list",
                                    "no host IO, durability, or Rust correctness conclusion"]}
    manifest["runtime_effect_controls"] = report
    source = root / "proofs/runtime_proof_checks.py"
    manifest["sources"][str(source.relative_to(root))] = digest(source.read_bytes())
    shutil.copyfile(source, directory / "runtime-proof-checks-source.py")

    def finish():
        report["artifacts"] = {
            str(path.relative_to(output)): digest(path.read_bytes())
            for path in sorted(directory.rglob("*")) if path.is_file()
            and path != directory / "results.json"
        }
        save(directory / "results.json", report)

    try:
        closure, external = _closure(output, (
            "Ral.EffectPermissions", "Ral.RuntimeEffects", "Ral.RuntimeEffectPrograms"))
        report["external_imports"] = external
        frozen = directory / "frozen"
        for module, path in sorted(closure.items()):
            relative = path.relative_to(output)
            original = root / "proofs" / relative
            same = original.read_bytes() == path.read_bytes()
            require(same, "runtime proof frozen source differs: " + module)
            if not same:
                raise ValueError("frozen source mismatch: " + module)
            if not path.with_suffix(".olean").is_file():
                raise ValueError("compiled dependency missing: " + module)
            report["sources"][str(relative)] = digest(path.read_bytes())
            manifest["sources"][str(original.relative_to(root))] = digest(original.read_bytes())
            for artifact in path.parent.glob(path.stem + ".*"):
                if artifact.is_file():
                    target = frozen / artifact.relative_to(output)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(artifact, target)
    except (OSError, ValueError) as error:
        report["blocker"] = str(error)
        require(False, "runtime proof dependency freeze failed: " + str(error))
        finish()
        return

    def compile_source(label, path, private_root):
        label = "runtime_proof_" + label
        receipt = run(label, [str(lean), "--json", "-R", str(private_root), "-o",
                              str(path.with_suffix(".olean")), str(path)],
                      private_root, output / "commands" / label, timeout=command_timeout(manifest), env=dict(environment, LEAN_PATH=str(private_root)))
        manifest["commands"][label] = receipt
        diagnostics, unparsed = _diagnostics(output, label)
        return {"command": label, "receipt": str((output / "commands" / label).relative_to(output)),
                "lean_path": str(private_root), "status": receipt["status"],
                "returncode": receipt["returncode"],
                "source": str(path.relative_to(output)), "source_sha256": digest(path.read_bytes()),
                "errors": [x for x in diagnostics if x["severity"] == "error"],
                "warnings": [x for x in diagnostics if x["severity"] == "warning"],
                "diagnostics": diagnostics, "unparsed_diagnostics": unparsed}

    positive = frozen / "Positive.lean"
    positive.write_text(IMPORTS + POSITIVE + "\nend RuntimeProofControl\n", encoding="utf-8")
    positive_record = compile_source("positive", positive, frozen)
    positive_ok = _compiled(positive_record)
    report["positive"] = dict(positive_record, passed=positive_ok)
    require(positive_ok, "runtime permission/borrow/rollback/resource positive proofs failed")

    for name, claim in CLAIMS.items():
        witness = frozen / ("Witness_" + name + ".lean")
        witness.write_text(IMPORTS + "theorem refutation : ¬ (\n    " + claim
                           + "\n    ) := by\n  decide\n\nend RuntimeProofControl\n", encoding="utf-8")
        witness_record = compile_source(name + "_refutation", witness, frozen)
        witness_ok = _compiled(witness_record)
        source = frozen / ("False_" + name + ".lean")
        header = IMPORTS + "theorem false_claim :\n    " + claim + " := by\n"
        source.write_text(header + "  decide\n\nend RuntimeProofControl\n", encoding="utf-8")
        body_lines = [len(header.splitlines()), len(header.splitlines()) + 1]
        record = compile_source(name + "_false", source, frozen)
        classification = _rejection(record, source, body_lines)
        if not witness_ok:
            classification = "refutation_not_proved"
            report["unsupported_claims"].append(name)
        elif not positive_ok:
            classification = "positive_control_failed"
        passed = classification == "semantic_rejection"
        report["negative_claims"].append({"name": name, "claim": claim, "passed": passed,
            "classification": classification, "refutation": witness_record,
            "attempt": record, "theorem_body_lines": body_lines})
        require(passed, "runtime false claim not semantically rejected: " + name + " (" + classification + ")")

    for mutation in MUTATIONS:
        name, module = mutation["name"], mutation["module"]
        original = (frozen / "Ral" / (module + ".lean")).read_text(encoding="utf-8")
        entry = {"name": name, "module": module, "passed": False,
                 "original_sha256": digest(original.encode()),
                 "mutation": {key: mutation[key] for key in ("old", "new")}}
        report["mutations"].append(entry)
        markers = (mutation["old"], mutation["split"], mutation["theorem"], mutation["after_theorem"])
        if any(original.count(marker) != 1 for marker in markers):
            entry["classification"] = "source_boundary_changed"
            require(False, "runtime mutation source boundary changed: " + name)
            continue
        split = original.index(mutation["split"])
        first = original.index(mutation["theorem"])
        last = original.index(mutation["after_theorem"], first)
        # Prefix includes exact original definitions/supporting proofs, not a model.
        # Only the selected implementation body is changed. Later theorems never
        # enter the definitions .olean, preventing false axioms after failed proofs.
        prefix = original[:split]
        theorem = original[first:last].rstrip() + "\n"
        if mutation["old"] not in prefix or ":= by\n" not in theorem:
            entry["classification"] = "unsupported_source_split"
            require(False, "runtime mutation cannot isolate definition/proof: " + name)
            continue
        entry["original_theorem_lines"] = [original[:first].count("\n") + 1,
                                              original[:last].count("\n")]
        entry["unchanged_theorem_sha256"] = digest(theorem.encode())
        theorem_source = ("import Ral." + module + "\n\nnamespace " + mutation["namespace"]
                          + "\n\n" + theorem + "\nend " + mutation["namespace"] + "\n")
        proof_start = theorem_source.index(":= by\n")
        proof_lines = [theorem_source[:proof_start].count("\n") + 1,
                       4 + len(theorem.splitlines())]
        entry["theorem_body_lines"] = proof_lines
        for variant in ("baseline", "mutated"):
            private = directory / name / variant
            (private / "Ral").mkdir(parents=True)
            for dependency in sorted((frozen / "Ral").glob("*")):
                if dependency.is_file() and not dependency.name.startswith(module + "."):
                    shutil.copyfile(dependency, private / "Ral" / dependency.name)
            # A complete, byte-identical original is retained beside the generated
            # split sources, which preserves provenance even if a check fails.
            (private / (module + "-original.lean.txt")).write_text(original, encoding="utf-8")
            body = prefix if variant == "baseline" else prefix.replace(mutation["old"], mutation["new"], 1)
            definitions = private / "Ral" / (module + ".lean")
            definitions.write_text(body + "\nend " + mutation["namespace"] + "\n", encoding="utf-8")
            proof = private / "UnchangedProof.lean"
            proof.write_text(theorem_source, encoding="utf-8")
            definition_record = compile_source(name + "_" + variant + "_definitions", definitions, private)
            definition_ok = _compiled(definition_record)
            variant_record = {"definitions": definition_record, "definitions_compiled": definition_ok}
            entry[variant] = variant_record
            if definition_ok:
                proof_record = compile_source(name + "_" + variant + "_theorem", proof, private)
                variant_record["proof"] = proof_record
                variant_record["classification"] = (
                    ("proved" if _compiled(proof_record) else "baseline_proof_failed")
                    if variant == "baseline" else _rejection(proof_record, proof, proof_lines))
            else:
                variant_record["classification"] = "definitions_failed"
        baseline_ok = entry["baseline"]["classification"] == "proved"
        mutation_ok = entry["mutated"]["classification"] == "semantic_rejection"
        entry["passed"] = baseline_ok and mutation_ok
        entry["classification"] = ("semantic_rejection" if entry["passed"] else
                                   "baseline_failed" if not baseline_ok else entry["mutated"]["classification"])
        require(entry["passed"], "runtime definition mutation not rejected by unchanged theorem: "
                + name + " (" + entry["classification"] + ")")

    report["passed"] = (positive_ok and all(item["passed"] for item in report["negative_claims"])
                        and all(item["passed"] for item in report["mutations"]))
    finish()
