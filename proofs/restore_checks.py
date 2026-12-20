"""Restore's independent policy oracle and observed-output continuations.

No filesystem/SQL result is manufactured by this helper. Stage cases enumerate
faithful-observation *hypotheses* (acknowledged/failed/unknown); they test the
conditional local protocol, not real hardlink/fsync/SQLite durability. The old
transaction traces, which exclude restore, are not relabelled or modified.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.domain_checks import _bool, _nat, _list, _pair
from proofs.value_checks import _natural
from proofs.storage_checks import _compact, _load_json, _equal
from proofs.work_checks import MACHINE_MAX, request as work_request, _decode_natural
from proofs.work_lifecycle_checks import (
    product, parts, sequence, option, encode_bytes, decode_bytes, row, encode_row,
    decode_row, work_state, final_request, final_case,
)
from proofs import snapshot_checks as snap
from proofs import coordination_checks as coord
from proofs import table_constraint_checks as tables

KNOWN = (
    "ral_internal_operations", "ral_internal_migrations", "ral_internal_backfill",
    "ral_internal_retained_ids", "ral_internal_history", "ral_internal_snapshots",
    "ral_internal_audit", "ral_internal_fences", "ral_internal_sessions",
    "ral_internal_revocations", "ral_internal_challenges", "ral_internal_capabilities",
    "ral_internal_credentials", "ral_internal_multi_operations", "ral_internal_inbox",
    "ral_internal_outbox", "ral_internal_queue", "ral_internal_jobs",
)
STAGES = ("commit", "checkpoint", "validate", "sync_file", "link", "sync_parent")
OPERATIONS = ("prepare", "prepare_plain", "prepare_publish") + STAGES + (
    "validate_image", "checkpoint_image", "work_ack", "work_finish", "work_compensate",
    "snapshot_continue", "history_current", "authority_auth", "coordinator_resource",
    "migrate_accounts", "migrate_reservations",
)
BUDGET_MODES = ("exact", "spare", "short_steps", "short_cells")


def text(value):
    return list(value.encode("utf8"))


def signed(value):
    return _pair(_bool(value < 0), _natural(abs(value)))


def decode_signed(value):
    sign, magnitude = parts(value, 2)
    return (-1 if sign == _bool(True) else 1) * _decode_natural(magnitude)


def entry(digest_value):
    return [text(digest_value), 2, 1, 3, 100, 7, 0, [], 0, [], None, None]


def encode_entry(value):
    return product(encode_bytes(value[0]), *map(signed, value[1:7]),
                   encode_bytes(value[7]), signed(value[8]), encode_bytes(value[9]),
                   option(value[10], encode_bytes), option(value[11], encode_bytes))


def decode_entry(value):
    fields = parts(value, 12)
    return [decode_bytes(fields[0]), *map(decode_signed, fields[1:7]),
            decode_bytes(fields[7]), decode_signed(fields[8]), decode_bytes(fields[9]),
            None if fields[10] == ["left", "unit"] else decode_bytes(fields[10][1]),
            None if fields[11] == ["left", "unit"] else decode_bytes(fields[11][1])]


def encode_authority(value):
    return product(_list([product(*map(signed, e)) for e in value[0]]),
                   *[_list(list(map(encode_entry, rows))) for rows in value[1:]])


def decode_authority(value):
    fields = parts(value, 5)
    return [[list(map(decode_signed, parts(e, 4))) for e in sequence(fields[0])],
            *[[decode_entry(e) for e in sequence(f)] for f in fields[1:]]]


def source_image():
    generation = text("history_original_0001")
    payload = [text('{"Orders":{"stock":94,"reserved":6,"completed":0}}'),
               text('{"key":"op-1","identity":[1,2],"output":[94,6,0]}'),
               text('{"inbox":"event-1","receipt":[94,6,0]}'),
               text('{"outbox":"delivery-1","delivered":true,"producer":[2,1]}'),
               text('{"audit":1,"old":[100,0,0],"new":[94,6,0]}')]
    rows = [row(kind=0, status=1, token=4, expires=20, id=9, attempts=1),
            row(kind=1, status=4, token=5, expires=20, id=10, attempts=2),
            row(kind=1, status=6, token=6, expires=20, id=11, attempts=3),
            row(kind=0, status=2, token=7, expires=0, id=12, output=[94, 6, 0])]
    for r in rows:
        r["history_bytes"] = generation[:]
    return {"generation": generation, "immutable": payload, "rows": rows,
            "authority": [[[2, 1, 7, 0], [9, 4, 0, 1]],
                          [entry("session")], [entry("challenge")],
                          [entry("capability")], [entry("credential")]],
            "snapshots": [text("old-snapshot-1"), text("old-snapshot-2")],
            "fences": [text('{"scope":"old-history","revision":77}')]}


def restore_request(**changes):
    return {"source": text("/backup/source.db"), "destination": text("/new/target.db"),
            "existing": None, "generation": text("history_restored_0002"),
            "actual_schema": text("schema-v3-exact-ddl"), "required_schema": text("schema-v3-exact-ddl"),
            "catalog": list(map(text, KNOWN))} | changes


def encode_image(value, payload=None):
    return product(encode_bytes(value["generation"]), _list(list(map(encode_bytes, value["immutable"]))) if payload is None else payload,
                   _list(list(map(encode_row, value["rows"]))), encode_authority(value["authority"]),
                   _list(list(map(encode_bytes, value["snapshots"]))), _list(list(map(encode_bytes, value["fences"]))))


def decode_image(value):
    generation, immutable, rows, authority, snapshots, fences = parts(value, 6)
    return {"generation": decode_bytes(generation), "immutable": list(map(decode_bytes, sequence(immutable))),
            "rows": list(map(decode_row, sequence(rows))), "authority": decode_authority(authority),
            "snapshots": list(map(decode_bytes, sequence(snapshots))), "fences": list(map(decode_bytes, sequence(fences)))}


def encode_request(value):
    return product(encode_bytes(value["source"]), encode_bytes(value["destination"]),
                   option(value["existing"], encode_bytes), encode_bytes(value["generation"]),
                   encode_bytes(value["actual_schema"]), encode_bytes(value["required_schema"]),
                   _list(list(map(encode_bytes, value["catalog"]))))


def restore(before, req, plain=False, policy=None):
    """Source-order preconditions and all-or-nothing preparation, independently."""
    fail = lambda code: (deepcopy(before), code)
    flags = {name: not plain for name in ("queue", "jobs", "security", "snapshots", "fences")} | (policy or {})
    g = req["generation"]
    if not 16 <= len(g) <= 128 or not all(48 <= b <= 57 or 65 <= b <= 90 or
                                         97 <= b <= 122 or b in (45, 95) for b in g):
        return fail(1)
    if req["existing"] is not None:
        return fail(2)
    if req["source"] == req["destination"]:
        return fail(3)
    if g == before["generation"]:
        return fail(4)
    if req["actual_schema"] != req["required_schema"]:
        return fail(5)
    if any(name not in list(map(text, KNOWN)) for name in req["catalog"]):
        return fail(6)
    after = deepcopy(before)
    for r in after["rows"]:
        s = r["s"]
        if not (s["kind"] == 0 and flags["queue"] or s["kind"] == 1 and flags["jobs"]):
            continue
        active = s["status"] == 1 or s["kind"] == 1 and s["status"] in (4, 6)
        if active and s["token"] + 1 > MACHINE_MAX:
            return fail(7)
        r["history_bytes"] = g[:]
        if active:
            s["token"] += 1
        if s["status"] == 1:
            s["status"] = 0
        elif s["kind"] == 1 and s["status"] == 4:
            s["status"] = 5
        elif s["kind"] == 1 and s["status"] == 6:
            s["status"] = 7
        s["expires"] = 0
    if flags["security"]:
        for epoch in after["authority"][0]:
            if not 0 <= epoch[2] < MACHINE_MAX:
                return fail(8)
            epoch[2] += 1
        after["authority"][1:] = [[], [], [], []]
    if flags["snapshots"]:
        after["snapshots"] = []
    if flags["fences"]:
        after["fences"] = []
    after["generation"] = g[:]
    return after, 0


def prepare_case(name, before=None, req=None, plain=False):
    before = source_image() if before is None else before
    req = restore_request() if req is None else req
    after, code = restore(before, req, plain)
    return {"name": name, "client": "prepare_plain" if plain else "prepare",
            "value": _pair(encode_image(before), encode_request(req)),
            "expected": _pair(encode_image(after), _nat(code))}


def publication_case(case):
    old, req = parts(case["value"], 2)
    after, code = parts(case["expected"], 2)
    return {"name": case["name"]+"-publish", "client": "prepare_publish", "value": case["value"],
            "memory": [old, req], "expected_memory": [after, req], "expected": code, "publication": True}


def advance(stage, phase, observation):
    before = STAGES.index(stage)
    if phase != before:
        return phase
    if observation == 0:
        return before + 1
    if stage == "commit":
        return 7 if observation == 1 else 8
    if stage == "sync_parent":
        return 5
    if stage == "link":
        return 7 if observation == 1 else 9
    return 7


def fixtures():
    cases = [prepare_case("complete-source-history"), prepare_case("schema-without-auxiliary-features", plain=True)]
    prehistory = source_image()
    prehistory["generation"] = []
    for r in prehistory["rows"]:
        r["history_bytes"] = []
    cases.append(prepare_case("legacy-without-history-generation", prehistory))
    cases.append(prepare_case("plain-still-refuses-unknown-auxiliary",
                              req=restore_request(catalog=[text("ral_internal_plugin")]), plain=True))
    for count in (0, 15, 16, 128, 129):
        cases.append(prepare_case(f"generation-length-{count}", req=restore_request(generation=[65]*count)))
    for b in (0, 32, 45, 47, 48, 57, 58, 65, 90, 91, 95, 96, 97, 122, 123, 127, 128, 255, 256):
        cases.append(prepare_case(f"generation-byte-{b}", req=restore_request(generation=[65]*15+[b])))
    for label, req in (
        ("existing-destination", restore_request(existing=text("racing-inode"))),
        ("same-path", restore_request(destination=text("/backup/source.db"))),
        ("same-history", restore_request(generation=source_image()["generation"])),
        ("migration-required", restore_request(actual_schema=text("old-schema-v2"))),
        ("unknown-auxiliary", restore_request(catalog=list(map(text, KNOWN))+[text("ral_internal_plugin")]))):
        cases.append(prepare_case(label, req=req))
    for name in KNOWN:
        cases.append(prepare_case("catalog-"+name, req=restore_request(catalog=[text(name)])))
    cases.append(prepare_case("empty-catalog", req=restore_request(catalog=[])))
    for kind, statuses in ((0, (0, 1, 2, 3)), (1, (0, 1, 2, 3, 4, 5, 6, 7, 8))):
        for status in statuses:
            for token in (MACHINE_MAX-1, MACHINE_MAX):
                before = source_image()
                before["rows"] = [row(kind=kind, status=status, token=token, expires=99)]
                cases.append(prepare_case(f"work-{kind}-{status}-{token}", before))
    for epoch in (-1, 0, MACHINE_MAX-1, MACHINE_MAX):
        before = source_image()
        before["authority"][0][1][2] = epoch
        cases.append(prepare_case(f"epoch-{epoch}", before))
    before = source_image()
    before["rows"][-1]["s"].update(status=1, token=MACHINE_MAX)
    cases.append(prepare_case("last-row-exhaustion-rolls-back-all", before))
    before = source_image()
    before["authority"][0] = []
    cases.append(prepare_case("empty-epochs-still-clears-credentials", before))
    cases.extend(publication_case(case) for case in list(cases) if case["client"] == "prepare")
    for stage in STAGES:
        for phase in range(10):
            for observation in range(3):
                cases.append({"name": f"stage-{stage}-{phase}-{observation}", "client": stage,
                              "value": _pair(_nat(phase), _nat(observation)),
                              "expected": _nat(advance(stage, phase, observation))})
    for journal in ("delete", "wal", "memory", "DELETE", ""):
        cases.append({"name": "journal-"+(journal or "empty"), "client": "checkpoint_image",
                      "value": encode_bytes(text(journal)), "expected": _nat(0 if journal == "delete" else 1)})
    for schema_matches in (False, True):
        for generation_matches in (False, True):
            cases.append({"name": f"staged-validation-{schema_matches}-{generation_matches}",
                          "client": "validate_image", "value": product(*map(encode_bytes,
                              (text("schema-v3"), text("schema-v3" if schema_matches else "schema-v2"),
                               text("new-generation-1"), text("new-generation-1" if generation_matches else "old-generation-1")))),
                          "expected": _nat(0 if schema_matches and generation_matches else 1)})
    return cases


MIGRATION_POLICY = {"queue": False, "jobs": False, "security": True, "snapshots": True, "fences": False}


def migration_source():
    image = source_image()
    # Actual Accounts/Reservations and historical keys are typed in the
    # migration snapshot, not duplicated as allegedly immutable old JSON rows.
    image["immutable"] = [text('{"retained_ids":[["Accounts",81]]}')]
    image["rows"], image["fences"] = [], []
    return image


def migration_request(before, data, physical_tables):
    # This is the independent sqlite_schema table-name observation, not a
    # decoder applied to possibly corrupt schema-identity/header bytes.
    catalog = deepcopy(physical_tables)
    # HISTORY is separately observed through the copied image's generation.
    if before["generation"]:
        catalog.append(text("ral_internal_history"))
    return restore_request(actual_schema=data["header"][0],
                           required_schema=tables.evolution_identities()["current"],
                           catalog=catalog)


def migration_data(data, generation):
    result = deepcopy(data)
    result["history"] = [generation[:] if h == [0] else h for h in result["history"]]
    return result


def migration_payload(before, data, proposal):
    context = proposal["context"]
    own = proposal["rows"] if proposal["action"] == 4 else data["source"]
    return product(tables.rows_wire(context["other_rows"]),
                   tables.rows_wire([r["payload"] for r in own]),
                   _list(list(map(tables.evolution_wire._key_wire, context["keys"]))),
                   _list(list(map(tables.evolution_wire._meta_wire,
                                  [context["other_metadata"], proposal["metadata"]]))),
                   tables.evolution_wire._header_wire(proposal["header"]),
                   _list(list(map(encode_bytes, before["immutable"]))))


def migration_case(name, before, data, physical_tables, req=None):
    req = migration_request(before, data, physical_tables) if req is None else req
    value = product(encode_image(before), tables.evolution_input_wire(data), encode_request(req))
    def refusal(code):
        return ["left", _pair(_nat(code), value)]
    # Independent source order: destination/generation preflight happens before
    # the migration engine; catalog/work/epoch checks happen after migration.
    probe = deepcopy(req)
    probe["actual_schema"] = probe["required_schema"]
    probe["catalog"] = []
    _, preflight = restore(before, probe, plain=True)
    if preflight in (1, 2, 3, 4):
        expected = refusal(100+preflight)
    elif (data["history"] != [before["generation"], before["generation"]]
          or data["header"][0] != req["actual_schema"]
          or req["required_schema"] != tables.evolution_identities()["current"]):
        expected = refusal(109)
    else:
        proposal = tables.evolution_oracle("evolve_accounts" if data["which"] == 0 else "evolve_reservations", data)
        if "error" in proposal:
            expected = refusal(proposal["error"])
        elif data["which"] == 0 or proposal["action"] not in (4, 5):
            expected = ["right", ["left", tables.evolution_result_wire(proposal)[1]]]
        else:
            after, code = restore(before, req | {"actual_schema": proposal["header"][0],
                                                 "required_schema": tables.evolution_identities()["current"]},
                                  policy=MIGRATION_POLICY)
            expected = ["right", ["right", _pair(
                encode_image(after, migration_payload(before, data, proposal)), _nat(code))]]
    return {"name": name, "client": "migrate_accounts" if data["which"] == 0 else "migrate_reservations",
            "value": value, "expected": expected}


def migration_fixtures():
    image, cases = migration_source(), []
    originals = tables.evolution_fixtures()
    for case in originals:
        data = migration_data(case["data"], image["generation"])
        cases.append(migration_case("restore-"+case["name"], image, data, case["physical_internal_tables"]))
    final_case = next(c for c in originals if c["name"] == "engine-reservations-cutover-constrained")
    final = migration_data(final_case["data"], image["generation"])
    physical_tables = final_case["physical_internal_tables"]
    request_value = migration_request(image, final, physical_tables)
    for label, changed in (
            ("unknown-auxiliary", request_value | {"catalog": [text("ral_internal_plugin")]}),
            ("wrong-target-schema", request_value | {"required_schema": text("not-declared")}),
            ("unbound-schema", request_value | {"actual_schema": text("not-observed")}),
            ("existing-destination", request_value | {"existing": text("raced")}),
            ("same-generation", request_value | {"generation": image["generation"]})):
        cases.append(migration_case("migration-"+label, image, final, physical_tables, changed))
    exhausted = deepcopy(image); exhausted["authority"][0][-1][2] = MACHINE_MAX
    cases.append(migration_case("migration-completed-epoch-exhaustion", exhausted, final, physical_tables))
    return cases


def check_restore(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "restore"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "sequences": [], "completed": False,
              "scope": "proved P0 restore preparation, concrete ProtectedEvolution-to-restore step clients, and conditional staged-publication policy; finite native/reference/oracle agreement",
              "premises": ["complete authentic copied SQLite image and exact schema/table catalog",
                           "compatible schema or the concrete Accounts/Reservations certified migration pipeline; other source evolutions require their corresponding certified policy",
                           "migration starts after the existing atomic bootstrap of both phase-zero metadata records; observed proposal application and old-writer interleaving use the explicit Python atomic-adapter model, not actual SQLite",
                           "migration declaration/signature and schema vectors are lossless normalized identities; faithful binding to actual SQLite objects and stored runtime signature strings remains an adapter premise",
                           "inherited corrupt staging/UNIQUE/FK fixtures are explicit corruption injections; new=map(old) rejection is stronger than the original runtime staging check and is not claimed as source-runtime behavior",
                           "source-bound policy flags, canonical signed-i64 authority epochs and valid source work rows",
                           "injective path/JSON/scalar adapters; destination filename and same-directory staging reservation",
                           "real SQLite commit/rollback, journal/checkpoint and durable image observations",
                           "real file fsync, atomic no-replace hardlink, parent sync; stage traces are hypotheses, not real I/O evidence",
                           "cryptographic credential authenticity, random staging nonce and token lookup remain adapter obligations",
                           "restore invalidates copied Session/rotated-credential/Capability records, NOT external operator-provisioned Scoped credentials; cleared tombstones can revive Scoped claims",
                           "pinned Lean/Lake/C and Rust/BigUint/Arc/JSON toolchains; finite agreement is not universal native refinement"],
              "cost_units": "CEK charged steps and cumulative cells, not physical time or RAM"}
    manifest["restore_clients"] = report
    def checkpoint():
        save(directory / "results.json", report)
    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())
    def compact_save(path, value):
        path.write_text(_compact(value) + "\n", encoding="utf-8")
        artifact(path)
    def record_phase(name):
        report["active_phase"] = name
        checkpoint()
    artifact_names = {}
    next_case = 0
    def exact_reference(name):
        name = artifact_names[name]
        # Complete native world/value remains in the original hashed command
        # artifact; the outer pretty-printed manifest never embeds wire trees.
        relative = "commands/restore_native_"+name+"_exact/stdout"
        world = str((directory / "worlds" / (name+".json")).relative_to(output))
        return {"artifact": relative, "sha256": report["artifacts"][relative],
                "input_artifact": world, "input_sha256": report["artifacts"][world],
                "content": "complete native observation"}
    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        destination = directory / "frozen" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        artifact(destination)
        return data
    record_phase("construct_restore_fixtures")
    cases = fixtures()
    record_phase("construct_migration_fixtures")
    cases.extend(migration_fixtures())
    report["fixture_count"] = len(cases)
    record_phase("serialize_fixture_corpus")
    compact_save(directory / "fixtures.json", cases)
    record_phase("freeze_sources")
    for relative in ("proofs/restore_checks.py", "proofs/work_lifecycle_checks.py", "proofs/work_checks.py",
                     "proofs/domain_checks.py", "proofs/value_checks.py", "proofs/snapshot_checks.py",
                     "proofs/coordination_checks.py", "proofs/storage_checks.py",
                     "proofs/table_constraint_checks.py", "proofs/evolution_checks.py", "proofs/retention_checks.py",
                     "proofs/reference_build.py", "proofs/native_build.py", "proofs/lean-toolchain",
                     "bootstrap_support/evidence.py", "runtime/src/restore.rs", "runtime/src/work.rs",
                     "runtime/src/security.rs", "runtime/src/evolution.rs", "runtime/src/lib.rs"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    pending, seen = ["Ral.RestoreRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = "proofs/"+module.replace(".", "/")+".lean"
        data = freeze(relative)
        compiled = output / (module.replace(".", "/")+".lean")
        require(compiled.is_file() and compiled.read_bytes() == data, "restore compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if (root / "proofs" / (name.replace(".", "/")+".lean")).is_file())
    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        name = "restore_"+name
        report["active_command"] = {"name": name, "argv": list(map(str, argv)), "timeout": timeout}
        record_phase("execute_command")
        try:
            receipt = execute(name, argv, timeout=timeout)
            report["receipts"][name] = receipt
        except Exception as error:
            report["command_exception"] = {"name": name, "type": type(error).__name__, "message": str(error)}
            raise
        finally:
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "restore command failed: "+name)
        report.pop("active_command", None)
        return receipt
    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / ("restore_"+name) / "stdout").read_text())
        require(isinstance(value, dict), "restore omitted JSON result: "+name)
        return value
    from proofs.reference_build import compile_reference
    report["reference_build"] = compile_reference(root, output, lean, "Ral.RestoreRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    schemas, modules, dispatch, lengths = {}, [], [], []
    for client in OPERATIONS:
        emitted = json_command("emit_"+client, runner+["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True, "restore renderer rejected: "+client)
        schemas[client] = emitted["schema"]
        (corpus / (client+".rs")).write_text(emitted["program"])
        compact_save(corpus / (client+".json"), emitted["schema"])
        artifact(corpus / (client+".rs"))
        lengths.append(len(emitted["program"]))
        report["programs"].append({"client": client, "source_bytes": len(emitted["program"])})
        modules.append((client, client+".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact, "restore", recursion_limit=max(lengths)+256)
    (corpus / "main.rs").write_text('#![recursion_limit = "'+str(max(lengths)+256)+'"]\nuse ral_native_runtime as rt;\n'+
        '\n'.join(modules)+'\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n'+
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n'+
        '\n'.join(dispatch)+'\n        _ => std::process::exit(2),\n    }\n}\n')
    for filename in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / filename)
    target = corpus / "target"
    command("native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    require(binary.is_file(), "restore native executable missing")
    artifact(binary)
    def exercise(case):
        nonlocal next_case
        fixture, client, value = case["name"], case["client"], case["value"]
        name = str(next_case) + "-" + fixture
        next_case += 1
        artifact_names[fixture] = name
        schema = schemas[client]
        path = directory / "worlds" / (name+".json")
        path.parent.mkdir(exist_ok=True)
        events = ["unit", "unit"]
        memory = case.get("memory", [value])
        expected_memory = case.get("expected_memory", memory)
        require(len(memory) == len(schema["store"]), "restore schema memory arity")
        report["active_fixture"] = {"name": name, "client": client, "world": str(path.relative_to(output))}
        record_phase("serialize_fixture_world")
        compact_save(path, {"memory": list(map(list, zip(schema["store"], memory))), "event": "Unit", "events": events})
        cost = json_command("cost_"+name, runner+["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        require(type(steps) is int and type(cells) is int and min(steps, cells) > 0, "invalid restore costs")
        modes = [("exact", steps, cells), ("spare", steps+17, cells+19),
                 ("short_steps", steps-1, cells), ("short_cells", steps, cells-1)]
        if case.get("publication"):
            modes.extend([("before_put", cost["before_put_steps"], cells),
                          ("after_put", cost["after_put_steps"], cells),
                          ("publication_cells", steps, cost["publication_cells"])])
        budgets = directory / "worlds" / (name+"-budgets.json")
        compact_save(budgets, [[s, c] for _, s, c in modes])
        models = json_command("models_"+name, runner+["--batch", client, str(path), str(budgets)])["observations"]
        require(len(models) == len(modes), "restore model omitted budget")
        exact = None
        for index, (mode, s, c) in enumerate(modes):
            label = name+"_"+mode
            native = json_command("native_"+label, [str(binary), client, str(path), str(s), str(c)])
            report["cases"].append({"name": label, "fixture": fixture, "client": client, "budget": [s, c], "exact_cost": cost,
                "native_stdout": "commands/restore_native_"+label+"/stdout",
                "reference_stdout": "commands/restore_models_"+name+"/stdout", "reference_index": index})
            checkpoint()
            require(_equal(native, models[index]), "restore native/reference mismatch: "+label)
            obs = native["observation"]
            require(native["status"] == "executed" and obs["events"] == events,
                    "restore event/status mismatch: "+label)
            if mode in ("exact", "spare"):
                require(_equal(obs, {"kind": "success", "type": schema["result"], "value": case["expected"],
                                    "memory": expected_memory, "events": events}), "restore independent oracle mismatch: "+label)
                require([native["steps_left"], native["cells_left"]] == [s-steps, c-cells], "restore resource credits: "+label)
                if mode == "exact":
                    exact = obs["memory"][0] if case.get("publication") else obs["value"]
            else:
                require(obs["kind"] == "resource" and obs["resource"] ==
                        ("cells" if mode in ("short_cells", "publication_cells") else "steps"),
                        "restore resource refusal: "+label)
                before = not case.get("publication") or mode in ("before_put", "publication_cells")
                require(_equal(obs["memory"], memory if before else expected_memory), "restore publication boundary: "+label)
        report.pop("active_fixture", None)
        checkpoint()
        return exact
    for case in cases:
        exercise(case)

    # Subsequent calls receive decoded ACTUAL native output, never oracle state.
    original, req = source_image(), restore_request()
    restored_value = exercise(publication_case(prepare_case("chain-restore", original, req)))
    restored = decode_image(restored_value)
    seq = {"name": "restore-old-requests", "steps": [{"client": "prepare_publish",
            "observed_image": exact_reference("chain-restore-publish")}], "completed": False}
    report["sequences"].append(seq)
    require(restored["immutable"] == original["immutable"], "restore mutated immutable history")
    require(restored["snapshots"] == [] and restored["fences"] == [], "restore retained snapshots/fences")
    for kind, digest_value in ((3, "session"), (3, "credential"), (4, "capability")):
        principal = product(_nat(kind), encode_bytes(text(digest_value)),
                            signed(2), signed(1), signed(3), ["left", "unit"])
        observed = exercise({"name": "chain-old-"+digest_value, "client": "authority_auth",
            "value": product(principal, encode_authority(restored["authority"]), _natural(10)),
            "expected": ["left", _nat(401)]})
        seq["steps"].append({"client": "authority_auth", "observed_result": exact_reference("chain-old-"+digest_value)})
    for index, op in ((0, "ack"), (1, "finish"), (2, "compensate")):
        for history_kind in ("old", "new"):
            state = work_state(restored["rows"][index], [94, 6, 0])
            r = final_request(request=work_request(token=original["rows"][index]["s"]["token"]),
                              history=original["generation"] if history_kind == "old" else restored["generation"],
                              current_history=restored["generation"])
            case = final_case(f"chain-{op}-{history_kind}-history", op, state, r)
            result = exercise({"name": case["name"], "client": "work_"+op,
                               "value": case["memory"][0], "expected": case["expected"]})
            seq["steps"].append({"client": "work_"+op, "observed_result": exact_reference(case["name"])})
    history_result = exercise({"name": "chain-history-namespace", "client": "history_current",
        "value": _pair(encode_bytes(original["generation"]), encode_bytes(restored["generation"])), "expected": _bool(False)})
    seq["steps"].append({"client": "history_current", "observed_result": exact_reference("chain-history-namespace")})
    observation = coord.baseline()
    observation["texts"][3] = text("/ral/ns/C/epoch/")+restored["generation"]+text("/1/2/")
    observation["texts"][4] = text("/ral/ns/C/epoch/")+original["generation"]+text("/1/2/leader")
    observation["texts"][5] = observation["texts"][3]+text("leader")
    observation["numbers"][34] = 0  # Actual restored fence reset cannot validate an old namespace.
    coordinator = {"client": "resource", "input": observation, "facts": coord._facts()}
    observed = exercise({"name": "chain-old-coordinator-key", "client": "coordinator_resource",
        "value": coord._input_wire(coordinator), "expected": coord._result_wire(coord.oracle(coordinator))})
    seq["steps"].append({"client": "coordinator_resource", "observed_result": exact_reference("chain-old-coordinator-key")})
    saved = _pair(snap._scalar(86405), _pair(snap._binding(history=original["generation"]),
        _pair(_list(list(map(_nat, (11, 22, 33)))), _pair(_list(list(map(_nat, (1, 2, 3)))), _nat(77)))))
    current = snap._current(now=6, binding=snap._binding(history=restored["generation"]))
    continuation = product(current, saved, _nat(1), _nat(1), _nat(1))
    observed = exercise({"name": "chain-old-snapshot", "client": "snapshot_continue", "value": continuation,
                         "expected": ["left", "unit"]})
    seq["steps"].append({"client": "snapshot_continue", "observed_result": exact_reference("chain-old-snapshot")})
    seq["completed"] = True

    # Concrete engine -> observed pending proposal -> existing atomic adapter
    # model -> next engine snapshot -> typed migrated restore image. Neither
    # engine outputs nor the final postmigration rows are replaced by fixtures.
    migration_before = migration_source()
    migrated_states = {}
    migration_trace = {"name": "protected-evolution-then-restore", "steps": [], "completed": False,
                       "adapter_application": "Python model consuming native proposals; no real SQLite commit"}
    report["sequences"].append(migration_trace)
    migration_shell = None
    for fixture in tables.evolution_fixtures():
        if fixture["name"] == "engine-reservations-completed":
            break
        if "evolution_from" in fixture:
            data = tables.evolution_changes(migrated_states[fixture["evolution_from"]], fixture.get("evolution_changes", ()))
        else:
            data = migration_data(fixture["data"], migration_before["generation"])
        observed = exercise(migration_case("native-"+fixture["name"], migration_before, data,
                                           fixture["physical_internal_tables"]))
        require(observed[0] == "right", "unexpected concrete migration refusal: "+fixture["name"])
        if observed[1][0] == "left":
            proposal = tables.decode_evolution_result(["right", observed[1][1]])
            migrated_states[fixture["name"]] = tables.apply_evolution_result(data, proposal)
            require(proposal["action"] in (1, 2, 3, 4, 5), "unexpected migration action")
            migration_trace["steps"].append({"client": "migrate_accounts" if data["which"] == 0 else "migrate_reservations",
                                             "observed_proposal": exact_reference("native-"+fixture["name"])})
        else:
            image_wire, code = parts(observed[1][1], 2)
            require(code == _nat(0), "last-table migration failed restore preparation")
            image_fields = parts(image_wire, 6)
            accounts, reservations, keys, catalog, header, extras = parts(image_fields[1], 6)
            migration_shell = decode_image(product(image_fields[0], extras, *image_fields[2:]))
            require(_equal(accounts, tables.rows_wire(data["other_rows"])), "postmigration Accounts were replaced")
            require(_equal(keys, _list(list(map(tables.evolution_wire._key_wire, data["keys"])))),
                    "migration/restore rewrote immutable keyed outputs")
            observed_catalog = list(map(tables.evolution_wire._decode_metadata, sequence(catalog)))
            require(len(observed_catalog) == 2 and all(m["phase"] == 1 for m in observed_catalog),
                    "restored catalog did not contain both completed migrations")
            require(_equal(header, tables.evolution_wire._header_wire([tables.evolution_identities()["current"], 2])),
                    "restore did not consume the actual migrated schema/version")
            migration_trace["steps"].append({"client": "migrate_reservations",
                                             "observed_image": exact_reference("native-"+fixture["name"]),
                                             "observed_accounts": tables.decode_rows(accounts),
                                             "observed_reservations": tables.decode_rows(reservations),
                                             "observed_migration_phases": [m["phase"] for m in observed_catalog]})
    require(migration_shell is not None, "migration chain omitted final restore")
    for kind, digest_value in ((3, "session"), (4, "capability")):
        principal = product(_nat(kind), encode_bytes(text(digest_value)),
                            signed(2), signed(1), signed(3), ["left", "unit"])
        observed = exercise({"name": "migration-old-"+digest_value, "client": "authority_auth",
            "value": product(principal, encode_authority(migration_shell["authority"]), _natural(10)),
            "expected": ["left", _nat(401)]})
        migration_trace["steps"].append({"client": "authority_auth", "observed_result": exact_reference("migration-old-"+digest_value)})
    observed = exercise({"name": "migration-old-history", "client": "history_current",
        "value": _pair(encode_bytes(migration_before["generation"]), encode_bytes(migration_shell["generation"])),
        "expected": _bool(False)})
    migration_trace["steps"].append({"client": "history_current", "observed_result": exact_reference("migration-old-history")})
    migration_trace["completed"] = True

    # Observed-output-fed phase traces include every failure and unknown cutpoint.
    for cut in range(7):
        for outcome in (1, 2):
            phase = 0
            trace = {"name": f"publication-cut-{cut}-{outcome}", "conditional_observations": True, "steps": [], "completed": False}
            report["sequences"].append(trace)
            for index, stage in enumerate(STAGES):
                observed_outcome = outcome if index == cut else 0
                actual = exercise({"name": f"chain-cut-{cut}-{outcome}-{stage}", "client": stage,
                    "value": _pair(_nat(phase), _nat(observed_outcome)),
                    "expected": _nat(advance(stage, phase, observed_outcome))})
                phase = actual[1]
                trace["steps"].append({"stage": stage, "observation": observed_outcome, "observed_phase": phase})
            require(phase == (6 if cut == 6 else 5 if cut == 5 else 9 if cut == 4 and outcome == 2 else
                              8 if cut == 0 and outcome == 2 else 7), "restore publication cutpoint classification")
            trace["completed"] = True
    report["completed"] = True
    report.pop("active_phase", None)
    checkpoint()
