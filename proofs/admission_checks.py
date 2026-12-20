"""Exercise data-only admission and retain both packets and native checker receipts."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import shutil

from bootstrap_support.evidence import digest, run, command_timeout
from proofs.check_ral import (
    MODULES, DEFINITIONS, MODULE_PROOFS, MODULE_DEFINITIONS,
    SURFACE_PROOFS, SURFACE_DEFINITIONS, STDLIB_PROOFS, STDLIB_DEFINITIONS,
    AUTOMATION_PROOFS, AUTOMATION_DEFINITIONS, NATIVE_PROOFS, NATIVE_DEFINITIONS,
    EFFECT_PROOFS, EFFECT_DEFINITIONS,
)
from proofs.domain_contract import DOMAIN_PROOFS, DOMAIN_DEFINITIONS, DOMAIN_RUNNER_DEFINITIONS
from proofs.constructive_contract import CONSTRUCTIVE_PROOFS, CONSTRUCTIVE_DEFINITIONS


def packet_contents(source: Path):
    """Index exported proof data for semantic certificate mutations."""
    lines = source.read_text().splitlines(keepends=True)
    names = {0: ""}
    declarations = {}
    constant_expressions = {}
    max_expression = -1
    for index, line in enumerate(lines):
        item = json.loads(line)
        if "in" in item:
            payload = item.get("str", item.get("num"))
            part = payload.get("str", str(payload.get("i")))
            names[item["in"]] = ".".join(filter(None, (names[payload["pre"]], part)))
        if "ie" in item:
            max_expression = max(max_expression, item["ie"])
            if "const" in item and not item["const"]["us"]:
                constant_expressions[names[item["const"]["name"]]] = item["ie"]
        for kind in ("thm", "def", "axiom"):
            if kind in item:
                declarations[names[item[kind]["name"]]] = (index, kind, item[kind])
    return lines, names, declarations, constant_expressions, max_expression


def packet_variants(source: Path, directory: Path, *, surface=False, stdlib=False, domains=False) -> dict[str, Path]:
    """Generate real expression/declaration corruptions, not fake checker outputs."""
    lines, names, declarations, constant_expressions, max_expression = packet_contents(source)

    variants = {}

    def emit(name, replacements=None, omitted=(), appended=()):
        path = directory / (name + ".ndjson")
        replacements = replacements or {}
        with path.open("x") as handle:
            for index, line in enumerate(lines):
                if index in omitted:
                    continue
                handle.write(json.dumps(replacements[index], separators=(",", ":")) + "\n" if index in replacements else line)
            for item in appended:
                handle.write(json.dumps(item, separators=(",", ":")) + "\n")
        variants[name] = path

    if surface:
        index, kind, definition = declarations["Ral.Surface.Destructure.rawCode"]
        emit("changed_surface_expansion", omitted={index},
             appended=[{kind: {**definition, "value": constant_expressions["Ral.Raw.bind"]}}])
        index, kind, theorem = declarations["Ral.Surface.Destructure.evaluation_once"]
        emit("false_surface_proof", omitted={index},
             appended=[{kind: {**theorem, "value": constant_expressions["True.intro"]}}])
        return variants

    if stdlib:
        for name, target, replacement in (
            ("changed_stdlib_algorithm", "Ral.Library.add", "Ral.Library.subtract"),
            ("changed_stdlib_client", "Ral.Library.prepareTokens", "Ral.Library.partitionTokens"),
            ("changed_stdlib_order_instance", "Ral.Library.ascending", "Ral.Library.descending"),
        ):
            index, kind, definition = declarations[target]
            emit(name, omitted={index},
                 appended=[{kind: {**definition, "value": declarations[replacement][2]["value"]}}])
        index, kind, theorem = declarations["Ral.PureTerm.natLoop_correct"]
        emit("false_stdlib_resource_proof", omitted={index},
             appended=[{kind: {**theorem, "value": constant_expressions["True.intro"]}}])
        index, kind, theorem = declarations["Ral.Library.sort_permutation"]
        emit("changed_stdlib_contract", omitted={index},
             appended=[{kind: {**theorem, "type": declarations["Ral.Library.sort_ordered"][2]["type"]}}])
        emit("missing_fixed_stdlib_definition", omitted={declarations["Ral.Library.ascending"][0]})
        index, kind, theorem = declarations["Ral.Library.prepareTokens_valid"]
        fresh_expr = max_expression + 1
        emit("alternative_stdlib_proof", omitted={index}, appended=[
            {"ie": fresh_expr, "bvar": 0},
            {"ie": fresh_expr + 1, "lam": {"name": 0, "type": theorem["type"], "body": fresh_expr, "binderInfo": "default"}},
            {"ie": fresh_expr + 2, "app": {"fn": fresh_expr + 1, "arg": theorem["value"]}},
            {kind: {**theorem, "value": fresh_expr + 2}},
        ])
        return variants

    if domains:
        # Same-typed substitutions change observable semantics, not just syntax.
        for name, target, replacement in (
            ("changed_saga_identity", "Ral.DomainSaga.compensationIdentity", "Ral.DomainSaga.forwardIdentity"),
            ("changed_ordered_put", "Ral.OrderedCollection.put", "Ral.Library.mapPut"),
            ("changed_publication_cutpoint", "Ral.AtomicPreparation.beforePut", "Ral.AtomicPreparation.afterPut"),
            ("changed_source_ingress", "Ral.DomainRelationalSourceExamples.RowIngress",
             "Ral.DomainRelationalSourceExamples.RowInvariant"),
        ):
            index, kind, definition = declarations[target]
            emit(name, omitted={index},
                 appended=[{kind: {**definition, "value": declarations[replacement][2]["value"]}}])
        index, kind, theorem = declarations["Ral.DomainSaga.client_spec"]
        emit("false_saga_composition_proof", omitted={index},
             appended=[{kind: {**theorem, "value": constant_expressions["True.intro"]}}])
        index, kind, theorem = declarations["Ral.DomainStream.completion_iff"]
        emit("changed_stream_completion_contract", omitted={index}, appended=[
            {kind: {**theorem, "type": declarations["Ral.DomainStream.sink_uncertainty_preserves_counts"][2]["type"]}}])
        emit("missing_domain_dependency", omitted={declarations["Ral.DomainSaga.combine"][0]})
        index, kind, theorem = declarations["Ral.DomainSaga.client_spec"]
        fresh_expr = max_expression + 1
        emit("alternative_domain_proof", omitted={index}, appended=[
            {"ie": fresh_expr, "bvar": 0},
            {"ie": fresh_expr + 1, "lam": {"name": 0, "type": theorem["type"], "body": fresh_expr, "binderInfo": "default"}},
            {"ie": fresh_expr + 2, "app": {"fn": fresh_expr + 1, "arg": theorem["value"]}},
            {kind: {**theorem, "value": fresh_expr + 2}},
        ])
        return variants

    target_index, _, target = declarations["Ral.Counter.scalarCertificate"]

    emit("false_proof", {target_index: {"thm": {**target, "value": constant_expressions["True.intro"]}}})
    other_type = declarations["Ral.Counter.Client.worlds_distinct"][2]["type"]
    # Place this row last: the replacement type is defined later in the original stream.
    emit("changed_statement", omitted={target_index}, appended=[{"thm": {**target, "type": other_type}}])
    index, kind, definition = declarations["Ral.Counter.scalarDefinition"]
    pair_value = declarations["Ral.Counter.pairDefinition"][2]["value"]
    emit("changed_definition", omitted={index}, appended=[{kind: {**definition, "value": pair_value}}])
    index, kind, definition = declarations["Nat.gcd"]
    add_value = declarations["Nat.add"][2]["value"]
    emit("changed_kernel_primitive", omitted={index}, appended=[{kind: {**definition, "value": add_value}}])
    index, kind, axiom = declarations["Classical.choice"]
    emit("changed_permitted_axiom", omitted={index}, appended=[{kind: {**axiom, "type": target["type"]}}])
    emit("missing_target", omitted={target_index})

    fresh_name = max(names) + 1
    fresh_expr = max_expression + 1
    emit("hidden_axiom", omitted={target_index}, appended=[
        {"in": fresh_name, "str": {"pre": 0, "str": "undeclared_module_axiom"}},
        {"axiom": {"name": fresh_name, "levelParams": target["levelParams"], "type": target["type"], "isUnsafe": False}},
        {"ie": fresh_expr, "const": {"name": fresh_name, "us": []}},
        {"thm": {**target, "value": fresh_expr}},
    ])
    emit("alternative_proof", omitted={target_index}, appended=[
        {"ie": fresh_expr, "bvar": 0},
        {"ie": fresh_expr + 1, "lam": {"name": 0, "type": target["type"], "body": fresh_expr, "binderInfo": "default"}},
        {"ie": fresh_expr + 2, "app": {"fn": fresh_expr + 1, "arg": target["value"]}},
        {"thm": {**target, "value": fresh_expr + 2}},
    ])
    return variants


def check_fixed_datatype_admission(output, sysroot, env, executable, primitive_roots,
                                   command, require, admission):
    """Fixed type-only roots must be checked, including their axiom dependencies."""
    directory = output / "admission"
    packets = {}
    for case, source in (
        ("safe", "structure FixedDatatype where\n  value : Nat\n"),
        ("changed", "structure FixedDatatype where\n  value : Bool\n"),
        ("axiom", "axiom ForbiddenCarrier : Type\nstructure FixedDatatype where\n  value : ForbiddenCarrier\n"),
    ):
        module = "AdmissionDatatype_" + case
        path = output / (module + ".lean")
        path.write_text(source)
        result = command("datatype_compile_" + case,
                         [str(sysroot / "bin/lean"), "-o", str(path.with_suffix(".olean")), str(path)], env)
        require(result["returncode"] == 0, "fixed datatype fixture did not compile: " + case)
        result = command("datatype_export_" + case,
                         [str(sysroot / "bin/leanexport"), module, "--", *primitive_roots, "FixedDatatype"], env)
        require(result["returncode"] == 0, "fixed datatype fixture did not export: " + case)
        packet = directory / ("datatype-" + case + ".ndjson")
        shutil.copyfile(output / "commands" / ("datatype_export_" + case) / "stdout", packet)
        packets[case] = packet
    targets = directory / "datatype-targets.json"
    targets.write_text('{"theorems":[],"fixed_definitions":["FixedDatatype"]}\n')
    for name, challenge, candidate, expected in (
        ("datatype_only", "safe", "safe", 0),
        ("changed_fixed_datatype", "safe", "changed", 1),
        ("datatype_dependency_axiom", "axiom", "axiom", 1),
    ):
        result = command("packet_" + name,
                         [str(executable), str(packets[challenge]), str(packets[candidate]), str(targets)], env)
        require(result["status"] == "exited" and result["returncode"] == expected,
                "fixed datatype admission control failed: " + name)
        admission["controls"].append({"name": name, "exit": result["returncode"],
            "expected_exit": expected, "sha256": digest(packets[candidate].read_bytes())})


def check_admission(root, output, lean, environment, manifest, require):
    directory = output / "admission"
    directory.mkdir()
    (directory / "tmp").mkdir()

    def command(name, argv, env=environment):
        record = run(name, argv, output, output / "commands" / name, timeout=command_timeout(manifest), env=env)
        manifest["commands"][name] = record
        return record

    prefix_record = command("toolchain_prefix", [lean, "--print-prefix"])
    require(prefix_record["returncode"] == 0, "cannot locate pinned checker tools")
    sysroot = Path((output / "commands/toolchain_prefix/stdout").read_text().strip())
    env = {**environment, "PATH": str(sysroot / "bin") + ":" + environment.get("PATH", "/usr/bin:/bin"),
           "TMPDIR": str(directory / "tmp"), "LEAN_PATH": str(output)}
    manifest["admission_tools"] = {}
    for name in ("lean", "leanc", "leanexport", "leanchecker"):
        tool = sysroot / "bin" / name
        with tool.open("rb") as handle:
            fingerprint = hashlib.file_digest(handle, "sha256").hexdigest()
        manifest["admission_tools"][name] = {"path": str(tool), "sha256": fingerprint}
    for name in ("Admit.lean", "admission_checks.py"):
        source = root / "proofs" / name
        manifest["sources"][str(source.relative_to(root))] = digest(source.read_bytes())
        shutil.copyfile(source, directory / name)
    compile_record = command("admission_compile", [lean, "-c", str(directory / "Admit.c"), str(directory / "Admit.lean")], env)
    require(compile_record["returncode"] == 0, "data-only admission launcher did not compile")
    if compile_record["returncode"] != 0:
        return
    executable = directory / "admit"
    link_record = command("admission_link", [str(sysroot / "bin/leanc"), "-o", str(executable),
                                              str(directory / "Admit.c"), "-lLake", "-lLeanExport"], env)
    require(link_record["returncode"] == 0, "data-only admission launcher did not link")
    if link_record["returncode"] != 0:
        return
    roots_record = command("admission_roots", [str(executable), "--roots"], env)
    require(roots_record["returncode"] == 0, "cannot obtain pinned primitive comparison roots")
    primitive_roots = json.loads((output / "commands/admission_roots/stdout").read_text())
    packets = {}
    manifest["data_only_admission"] = {"status": "failed", "packets": {}, "controls": [],
        "boundary": "candidate NDJSON only; fixed comparator/axiom policy and fresh kernel replay; no candidate source/config/olean loaded; not an OS sandbox"}
    admission = manifest["data_only_admission"]
    groups = [
        ("primitives", ["Ral.Scenarios", "Ral.State", "Ral.Substitution", "Ral.Budget"],
         sorted("Ral." + theorem for values in MODULES.values() for theorem in values), ["Ral." + name for name in DEFINITIONS]),
        ("modules", ["Ral.CounterClient", "Ral.ModuleReuse"],
         sorted("Ral." + theorem for values in MODULE_PROOFS.values() for theorem in values),
         ["Ral." + name for name in MODULE_DEFINITIONS]),
        ("extension", ["FreshExtension"], ["extension_count", "changed_view_certificate"], []),
    ]
    if manifest["profile"] in ("surface", "stdlib", "automation", "native", "effects", "domains", "constructive"):
        groups.append(("surface", ["Ral.SurfaceRun"],
                       sorted("Ral." + theorem for values in SURFACE_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in SURFACE_DEFINITIONS]))
    if manifest["profile"] in ("stdlib", "automation", "native", "effects", "domains", "constructive"):
        groups.append(("stdlib", ["Ral." + module for module in STDLIB_PROOFS if module != "LibraryScenarios"],
                       sorted("Ral." + theorem for values in STDLIB_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in STDLIB_DEFINITIONS]))
        extension = manifest["stdlib_positive_extension"]
        groups.append(("stdlib_extension", [extension["name"]],
                       [name for name in extension["targets"] if name != "extensionOrder"], ["extensionOrder"]))
    if manifest["profile"] in ("automation", "native", "effects", "domains", "constructive"):
        groups.append(("automation", ["Ral.VC", "Ral.BufferedClientProof", "Ral.VCScenarios"],
                       sorted("Ral." + theorem for values in AUTOMATION_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in AUTOMATION_DEFINITIONS]))
    if manifest["profile"] in ("native", "effects", "domains", "constructive"):
        groups.append(("native", ["Ral.NativeRun"],
                       sorted("Ral." + theorem for values in NATIVE_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in NATIVE_DEFINITIONS]))
    if manifest["profile"] in ("effects", "domains", "constructive"):
        groups.append(("effects", ["Ral.RuntimeEffectContracts", "Ral.RuntimeEffectsRun"],
                       sorted("Ral." + theorem for values in EFFECT_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in EFFECT_DEFINITIONS]))
    if manifest["profile"] == "domains":
        groups.append(("domains", ["Ral." + module for module in DOMAIN_PROOFS],
                       sorted("Ral." + theorem for values in DOMAIN_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in DOMAIN_DEFINITIONS]))
        groups.extend(("domain_" + module, ["Ral." + module], [], ["Ral." + name for name in definitions])
                      for module, definitions in DOMAIN_RUNNER_DEFINITIONS.items())
    if manifest["profile"] == "constructive":
        groups.append(("constructive", ["Ral." + module for module in CONSTRUCTIVE_PROOFS],
                       sorted("Ral." + theorem for values in CONSTRUCTIVE_PROOFS.values() for theorem in values),
                       ["Ral." + name for name in CONSTRUCTIVE_DEFINITIONS]))
    for label, imports, targets, definitions in groups:
        targets_path = directory / (label + "-targets.json")
        targets_path.write_text(json.dumps({"theorems": targets, "fixed_definitions": definitions}, indent=2) + "\n")
        exported = command("export_" + label, [str(sysroot / "bin/leanexport"), *imports, "--", *primitive_roots, *targets, *definitions], env)
        require(exported["returncode"] == 0, "proof closure export failed: " + label)
        if exported["returncode"] != 0:
            return
        packet = directory / (label + ".ndjson")
        shutil.copyfile(output / "commands" / ("export_" + label) / "stdout", packet)
        packets[label] = (packet, targets_path)
        result = command("admit_" + label, [str(executable), str(packet), str(packet), str(targets_path)], env)
        require(result["returncode"] == 0, "fresh data-only kernel replay failed: " + label)
        admission["packets"][label] = {"sha256": digest(packet.read_bytes()), "bytes": packet.stat().st_size,
                                       "targets": targets, "fixed_definitions": definitions, "exit": result["returncode"]}

    check_fixed_datatype_admission(output, sysroot, env, executable, primitive_roots,
                                   command, require, admission)

    challenge, targets = packets["modules"]
    for name, packet in packet_variants(challenge, directory).items():
        expected_exit = 0 if name == "alternative_proof" else 1
        result = command("packet_" + name, [str(executable), str(challenge), str(packet), str(targets)], env)
        require(result["status"] == "exited" and result["returncode"] == expected_exit,
                "data-only packet control failed: " + name)
        admission["controls"].append({"name": name, "exit": result["returncode"], "expected_exit": expected_exit,
                                       "sha256": digest(packet.read_bytes())})

    if "surface" in packets:
        surface_challenge, surface_targets = packets["surface"]
        for name, packet in packet_variants(surface_challenge, directory, surface=True).items():
            result = command("packet_" + name, [str(executable), str(surface_challenge), str(packet), str(surface_targets)], env)
            require(result["status"] == "exited" and result["returncode"] == 1, "surface packet control failed: " + name)
            admission["controls"].append({"name": name, "exit": result["returncode"], "expected_exit": 1,
                                          "sha256": digest(packet.read_bytes())})

    if "stdlib" in packets:
        library_challenge, library_targets = packets["stdlib"]
        for name, packet in packet_variants(library_challenge, directory, stdlib=True).items():
            expected_exit = 0 if name == "alternative_stdlib_proof" else 1
            result = command("packet_" + name, [str(executable), str(library_challenge), str(packet), str(library_targets)], env)
            require(result["status"] == "exited" and result["returncode"] == expected_exit,
                    "stdlib packet control failed: " + name)
            admission["controls"].append({"name": name, "exit": result["returncode"], "expected_exit": expected_exit,
                                          "sha256": digest(packet.read_bytes())})

    if "domains" in packets:
        domain_challenge, domain_targets = packets["domains"]
        for name, packet in packet_variants(domain_challenge, directory, domains=True).items():
            expected_exit = 0 if name == "alternative_domain_proof" else 1
            result = command("packet_" + name, [str(executable), str(domain_challenge), str(packet), str(domain_targets)], env)
            require(result["status"] == "exited" and result["returncode"] == expected_exit,
                    "domain packet control failed: " + name)
            admission["controls"].append({"name": name, "exit": result["returncode"], "expected_exit": expected_exit,
                                          "sha256": digest(packet.read_bytes())})

    hostile = directory / "hostile-source-as-data.ndjson"
    marker = directory / "unexpected-source-execution"
    hostile.write_text('import Lean\n#eval IO.FS.writeFile ' + json.dumps(str(marker)) +
                       ' "executed"\n#eval IO.println "accepted"\n')
    result = command("packet_hostile_source", [str(executable), str(challenge), str(hostile), str(targets)], env)
    require(result["returncode"] == 1 and not marker.exists(), "candidate source executed or passed as proof data")
    admission["controls"].append({"name": "hostile_source_as_data", "exit": result["returncode"],
                                   "source_effect_observed": marker.exists(), "expected_exit": 1})
    empty_targets = directory / "empty-targets.json"
    empty_targets.write_text('{"theorems":[],"fixed_definitions":[]}\n')
    result = command("packet_empty_targets", [str(executable), str(challenge), str(challenge), str(empty_targets)], env)
    require(result["returncode"] == 1, "empty challenge accepted")
    admission["controls"].append({"name": "empty_challenge", "exit": result["returncode"], "expected_exit": 1})
    if manifest["profile"] in ("automation", "native", "effects", "domains", "constructive"):
        from proofs.automation_checks import check_automation_admission
        check_automation_admission(root, output, sysroot, env, executable, primitive_roots,
                                   command, require, manifest)
    if manifest["profile"] == "constructive":
        from proofs.constructive_admission import check_constructive_admission
        check_constructive_admission(root, output, sysroot, env, executable, primitive_roots,
                                     command, require, manifest)
    if not manifest["errors"]:
        admission["status"] = "passed"
