"""Mutate the actual lowering, then require its unchanged simulation proof to fail."""
from __future__ import annotations

import json
from pathlib import Path
import shutil

from bootstrap_support.evidence import digest, run, command_timeout


MUTATIONS = {
    "successor_as_projection": (
        "| .successor value => .successor (compile value)",
        "| .successor value => .first (compile value)"),
    "call_pointer_swap": (
        "| .call function argument => .call (compile function) (compile argument)",
        "| .call function argument => .call (compile argument) (compile function)"),
    "fold_layout_erasure": (
        "| @Term.fold _ _ _ d _ value body => .fold (shape d) (compile value) (compile body)",
        "| @Term.fold _ _ _ d _ value body => .fold .constant (compile value) (compile body)"),
    "write_address_shift": (
        "| .put address value => .put address.index (compile value)",
        "| .put address value => .put (address.index + 1) (compile value)"),
}


def check_native_proof_mutations(root, output, lean, environment, manifest, require):
    source = root / "proofs/native_proof_checks.py"
    manifest["sources"][str(source.relative_to(root))] = digest(source.read_bytes())
    shutil.copyfile(source, output / "native-proof-checks-source.py")
    original = (output / "Ral/NativeCode.lean").read_text()
    proof_source = (output / "Ral/Native.lean").read_text()
    proof_lines = proof_source.splitlines()
    first = next(i for i, line in enumerate(proof_lines, 1)
                 if line.startswith("theorem step_preservation "))
    last = next(i for i, line in enumerate(proof_lines, 1)
                if i > first and line.startswith("def terminal "))
    controls = []
    manifest["native_lowering_mutations"] = controls
    for name, (old, new) in MUTATIONS.items():
        require(original.count(old) == 1, "lowering mutation location changed: " + name)
        if original.count(old) != 1:
            continue
        directory = output / "native-mutations" / name
        (directory / "Ral").mkdir(parents=True)
        # Lean selects the first Ral root, rather than merging module directories.
        for module in ("Data", "Term", "Check", "Machine", "NativeCode", "Native"):
            for dependency in (output / "Ral").glob(module + ".*"):
                if dependency.is_file():
                    shutil.copyfile(dependency, directory / "Ral" / dependency.name)
        mutated = original.replace(old, new, 1)
        (directory / "Ral/NativeCode.lean").write_text(mutated)
        env = dict(environment, LEAN_PATH=str(directory))
        records = {}
        for module in ("NativeCode", "Native"):
            label = "native_mutation_" + name + "_" + module
            receipt = run(label, [lean, "--json", "-R", str(directory), "-o",
                                 str(directory / "Ral" / (module + ".olean")),
                                 str(directory / "Ral" / (module + ".lean"))],
                          directory, output / "commands" / label, timeout=command_timeout(manifest), env=env)
            manifest["commands"][label] = receipt
            records[module] = receipt
            if module == "NativeCode" and receipt["returncode"] != 0:
                break
        code_ok = records["NativeCode"]["status"] == "exited" and records["NativeCode"]["returncode"] == 0
        proof_record = records.get("Native")
        errors = []
        if proof_record is not None:
            text = (output / "commands" / ("native_mutation_" + name + "_Native") / "stdout").read_text()
            for line in text.splitlines():
                try:
                    message = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if message.get("severity") == "error":
                    errors.append(message)
        semantic_rejection = any(first <= message.get("pos", {}).get("line", -1) < last
                                 for message in errors)
        passed = (code_ok and proof_record is not None and proof_record["status"] == "exited"
                  and proof_record["returncode"] != 0 and semantic_rejection)
        require(passed, "changed lowering was not rejected by its actual step proof: " + name)
        controls.append({"name": name, "passed": passed,
                         "source_sha256": digest(original.encode()),
                         "mutated_sha256": digest(mutated.encode()),
                         "unchanged_proof_sha256": digest(proof_source.encode()),
                         "mutation": {"old": old, "new": new},
                         "lowering_compiled": code_ok,
                         "proof_exit": None if proof_record is None else proof_record["returncode"],
                         "step_preservation_source_lines": [first, last - 1],
                         "proof_errors": errors})
