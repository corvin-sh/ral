"""Finite certified Records retention clients; no claim of external DB execution.

Flat integer oracle, full source/reread vectors, and the real SQL LIMIT 128.
Source identities and commit codes are observations, never authentication.
"""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence
from proofs.storage_checks import _compact, _load_json, _equal


SCHEMA = ("Records{owner_id:SubjectId=Int[0,1000000];units:Units=Int[0,1000000];"
          "expires_at:UnixSecond=Int[0,4102444800];legal_hold:Bool[0,1];"
          "status:Status{Archived=0,Active=1};owned_by:owner_id;retention:expires_at,legal_hold}")
CLIENTS = ("prepare", "absent", "validate", "checkedNatural", "admitRow", "resolve")


def _signed(value):
    return ["right", _natural(value)] if value >= 0 else ["left", _natural(-value - 1)]


def _tuple(values):
    result = values[-1]
    for value in reversed(values[:-1]):
        result = _pair(value, result)
    return result


def _identity(value):
    return _sequence(list(map(_nat, value)))


def _history(value):
    # Disjoint None/Some encodings: Some("") is [1], not the None identity [0].
    return [0] if value is None else [1] + list(map(ord, value))


def _row(id=1, expiry=3, hold=0, owner=7, units=9, status=1):
    return {"id": id, "expiry": expiry, "hold": hold,
            "payload": [owner, units, expiry, hold, status]}


def _entry(row, reread=None):
    return {"source": deepcopy(row), "reread": deepcopy(row if reread is None else reread)}


def _base(entries=None):
    return {"clock": 5, "schema": list(map(ord, SCHEMA)),
            "history": _history(None), "presented": _history(None), "tombstones": [],
            "entries": [_entry(_row())] if entries is None else deepcopy(entries)}


def valid(row):
    owner, units, expiry, hold, status = row["payload"]
    return (0 <= owner <= 1000000 and 0 <= units <= 1000000
            and 0 <= expiry <= 4102444800 and hold in (0, 1) and status in (0, 1)
            and expiry == row["expiry"] and hold == row["hold"])


def oracle(client, data):
    """Independent scalar validation and SQL-style ordering, not P0 folds."""
    if client == "validate":
        return valid(data)
    if client == "checkedNatural":
        return None if data < 0 else data
    if client == "admitRow":
        return None if any(data[key] < 0 for key in ("id", "expiry", "hold")) else data
    if client == "resolve":
        return data if data in (1, 2) else 0
    if data["clock"] < 0:
        return {"error": 1}
    if client == "absent":
        return {"error": 2}
    if data["schema"] != list(map(ord, SCHEMA)):
        return {"error": 3}
    if data["history"] != data["presented"]:
        return {"error": 4}
    chosen = sorted((e for e in data["entries"]
                     if e["source"]["expiry"] <= data["clock"] and e["source"]["hold"] == 0),
                    key=lambda e: e["source"]["id"])[:128]
    for entry in chosen:
        source, reread = entry["source"], entry["reread"]
        if (not valid(reread) or reread["expiry"] > data["clock"] or reread["hold"] != 0
                or source["id"] != reread["id"] or source["id"] in data["tombstones"]):
            return {"error": 5}
    return {"ids": [e["source"]["id"] for e in chosen]}


def _row_wire(row, signed=False):
    encode = _signed if signed else _natural
    return _tuple([encode(row["id"]), encode(row["expiry"]), encode(row["hold"]),
                   _tuple(list(map(_signed, row["payload"])) )])


def _input_wire(client, data):
    if client in ("validate", "admitRow"):
        return _row_wire(data, signed=client == "admitRow")
    if client == "checkedNatural":
        return _signed(data)
    if client == "resolve":
        return _nat(data)
    return _tuple([_signed(data["clock"]), _identity(data["schema"]),
                   _identity(data["history"]), _identity(data["presented"]),
                   _sequence(list(map(_natural, data["tombstones"]))),
                   _sequence([_pair(_row_wire(e["source"]), _row_wire(e["reread"]))
                              for e in data["entries"]])])


def _expected_wire(client, result):
    if client == "validate":
        return ["left" if result else "right", "unit"]
    if client == "checkedNatural":
        return ["left", "unit"] if result is None else ["right", _natural(result)]
    if client == "admitRow":
        return ["left", "unit"] if result is None else ["right", _row_wire(result)]
    if client == "resolve":
        return _nat(result)
    if "error" in result:
        return ["left", _nat(result["error"])]
    ids = _sequence(list(map(_natural, result["ids"])))
    return ["right", _pair(ids, ids)]


def fixtures():
    rows = []

    def add(name, client, data, **facts):
        rows.append({"name": name, "client": client, "data": deepcopy(data),
                     "expected": oracle(client, data), **facts})

    add("zero-clock-zero-expiry", "prepare", {**_base([_entry(_row(expiry=0))]), "clock": 0})
    add("exact-expiry", "prepare", {**_base(), "clock": 3})
    add("not-yet-expired", "prepare", {**_base(), "clock": 2})
    add("held-preserved", "prepare", _base([_entry(_row(hold=1))]))
    add("nonbinary-source-hold-not-selected", "prepare", _base([_entry(_row(hold=2))]))
    add("negative-clock", "prepare", {**_base(), "clock": -1})
    add("absent-policy", "absent", _base())
    add("absent-policy-negative-clock-priority", "absent", {**_base(), "clock": -1})
    for name, schema in (("schema-absent", []), ("schema-wrong", [82]),
                         ("schema-appended", list(map(ord, SCHEMA)) + [0])):
        add(name, "prepare", {**_base(), "schema": schema})
    for name, history, presented in (
            ("restored-current", "restored-20261123", "restored-20261123"),
            ("stale-history", "restored-20261123", "stale-history"),
            ("required-history-absent", "restored-20261123", None),
            ("legacy-presented-history", None, "restored-20261123"),
            ("empty-generation-not-none", "", None),
            ("empty-generation-exact", "", "")):
        add(name, "prepare", {**_base(), "history": _history(history), "presented": _history(presented)})
    add("tombstone-rejects-resurrection", "prepare", {**_base(), "tombstones": [1]})
    add("unrelated-tombstone", "prepare", {**_base(), "tombstones": [2]})
    for field, maximum in enumerate((1000000, 1000000, 4102444800, 1, 1)):
        for label, value in (("negative", -1), ("zero", 0), ("at", maximum), ("above", maximum + 1)):
            row = _row()
            row["payload"][field] = value
            if field in (2, 3) and value >= 0:
                row["expiry" if field == 2 else "hold"] = value
            add(f"validate-field-{field}-{label}", "validate", row)
            # Source projects an eligible row; re-read validates every payload
            # field even when its expiry/hold now prevents deletion.
            add(f"reread-field-{field}-{label}", "prepare", _base([_entry(_row(), row)]))
    for field in ("expiry", "hold"):
        row = _row()
        row[field] += 1
        add("validate-duplicated-" + field, "validate", row)
        add("reread-duplicated-" + field, "prepare", _base([_entry(_row(), row)]))
    add("reread-id-mismatch", "prepare", _base([_entry(_row(), _row(id=2))]))
    add("reread-newly-held", "prepare", _base([_entry(_row(), _row(hold=1))]))
    add("reread-newly-unexpired", "prepare", _base([_entry(_row(), _row(expiry=6))]))
    high = _row(id=(1 << 63) - 1, expiry=4102444800, owner=1000000, units=1000000, status=0)
    add("production-high-timestamp-id", "prepare", {**_base([_entry(high)]), "clock": 4102444800})
    add("production-high-clock", "prepare", {**_base([_entry(high)]), "clock": (1 << 63) - 1})
    add("unbounded-binary-not-wire-range", "checkedNatural", 1 << 128,
        scope="library-only; production adapter must enforce signed i64")
    for value in (-1, -(1 << 63), 0, 1, 4102444800, (1 << 63) - 1):
        add("signed-clock-" + str(value), "checkedNatural", value)
    for field in ("id", "expiry", "hold"):
        row = _row()
        row[field] = -1
        add("signed-row-negative-" + field, "admitRow", row)
    add("signed-row-valid", "admitRow", high)
    row = _row(owner=-1)
    add("admission-is-not-payload-validation", "admitRow", row)
    add("admitted-negative-payload-rejected", "validate", row)
    for count in (0, 1, 127, 128, 129):
        add(f"unsorted-batch-frontier-{count}", "prepare",
            _base([_entry(_row(id=id)) for id in range(count, 0, -1)]))
    for value in (0, 1, 2, 3, 9):
        add("commit-observation-" + str(value), "resolve", value,
            definitely_applied=value == 1,
            scope="classifier only; even 1 requires truthful CommitEvidence")
    entries = [_entry(_row(id=id)) for id in range(129, 0, -1)] + [_entry(_row(id=130, hold=1))]
    state = _base(entries)
    previous = None
    for batch in range(3):
        name = f"repeated-batch-{batch}"
        add(name, "prepare", state, **({"state_from": previous} if previous else {}), lifecycle=True)
        result = oracle("prepare", state)
        deleted = set(result["ids"])
        state = {**state, "entries": [e for e in state["entries"] if e["source"]["id"] not in deleted],
                 "tombstones": state["tombstones"] + result["ids"]}
        previous = name
    add("repeated-reinsert-tombstoned-id", "prepare",
        {**state, "entries": state["entries"] + [_entry(_row(id=1))]},
        resurrection_from=previous)
    # Failed/unknown observations allow both atomic pre/post states, neither is
    # definitely applied. Exercise retries against each explicit possibility.
    before = _base([_entry(_row())])
    after = {**before, "entries": [], "tombstones": [1]}
    for outcome in (0, 2):
        for label, state in (("before", before), ("after", after)):
            add(f"commit-{outcome}-possible-{label}-retry", "prepare", state,
                commit_observation=outcome, possible_actual_state=label)
    return rows


def _decode_number(value):
    if value == ["left", "unit"]:
        return 0
    if value[0] != "right":
        raise ValueError("invalid binary natural")
    result, place, node = 0, 1, value[1]
    while node != ["roll", ["left", "unit"]]:
        if node[0] != "roll" or node[1][0] != "right" or node[1][1][0] != "pair":
            raise ValueError("invalid positive spine")
        bit, node = node[1][1][1:]
        if bit not in (["left", "unit"], ["right", "unit"]):
            raise ValueError("invalid bit")
        result += place * (bit[0] == "left")
        place *= 2
    return result + place


def _decode_ids(value):
    result = []
    while value != ["roll", ["left", "unit"]]:
        if value[0] != "roll" or value[1][0] != "right" or value[1][1][0] != "pair":
            raise ValueError("invalid proposal sequence")
        item, value = value[1][1][1:]
        result.append(_decode_number(item))
    return result


def check_retention(root, output, lean, environment, manifest, execute, require):
    """Standard evidence callbacks; execute owns environment, never log its secrets.

    No retries, warning suppression, smaller batch caps or altered process limits.
    The first failing prerequisite/command stops while preserving the complete plan.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "retention"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {
        "sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
        "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
        "passed_case_count": 0, "completed": False,
        "scope": "finite actual certified Records policy/admission/preparation/commit classifier clients; "
                 "independent scalar Python oracle; no actual database/restore/keyed replay execution",
        "cost_units": "exact CEK steps and cumulative logical cells, not physical allocations",
        "remaining_premises": [
            "Complete table-scoped source and actual reread vectors, IDs and tombstones from the same "
            "IMMEDIATE transaction; reject decode/read failures rather than dropping rows.",
            "Faithful injective schema identity from actual validated schema; exact Option-history identity "
            "and current restored generation; arbitrary supplied facts are not authentication.",
            "Signed ingress must call checkedNatural/admitRow and reject the WHOLE snapshot on None; "
            "production signed-i64 wire bounds are enforced by the adapter, not a small P0 Nat cap.",
            "SQLite primary-key uniqueness and authenticated administrative authority are external.",
            "Atomic tombstone insertion plus deletion in one transaction, durable commit acknowledgement "
            "and truthful CommitEvidence; failed/unknown commits permit either pre or post state.",
            "No resurrection and repeated batches use explicit atomic application of observed proposals; "
            "real purge replay/history restore guards still require the unchanged migration_smoke corpus.",
            "Lean compiler, Rust/BigUint/Arc/JSON renderer/toolchain refinement is conditional; finite "
            "agreement is not universal refinement or a physical-memory/time guarantee.",
        ],
        "cases": [{"name": row["name"] + "_" + mode, "fixture": row["name"],
                   "client": row["client"], "mode": mode, "status": "pending"}
                  for row in rows for mode in BUDGET_MODES],
    }
    manifest["retention_clients"] = report

    def checkpoint():
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def compact_save(path, value):
        path.write_text(_compact(value) + "\n", encoding="utf-8")
        artifact(path)

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        report["active_command"] = name
        checkpoint()
        try:
            receipt = execute(name, argv, timeout=timeout)
            report["receipts"][name] = receipt
        finally:
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "retention command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "retention command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/retention_checks.py", "proofs/storage_checks.py", "proofs/value_checks.py",
                         "bootstrap_support/evidence.py", "examples/evolution.ral", "tests/smoke/migration_smoke.py",
                         "runtime/src/evolution.rs", "runtime/src/lib.rs"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.RetentionRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            source = output / (module.replace(".", "/") + ".lean")
            checkpoint()
            require(source.is_file() and source.read_bytes() == data,
                    "retention compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        runner = [lean, "--run", str(output / "Ral/RetentionRun.lean")]
        schemas, modules, dispatch = {}, [], []
        for client in CLIENTS:
            emitted = json_command("retention_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "retention renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs"))
            report["programs"].append({"client": client,
                "source_bytes": (corpus / (client + ".rs")).stat().st_size})
            modules.append((client, client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, '
                            f'include_str!("{client}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "retention")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("retention_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "retention native executable missing")
        artifact(binary)
        observed_states = {}
        for index, row in enumerate(rows):
            client, name, data = row["client"], row["name"], row["data"]
            report["active_fixture"] = name
            if "state_from" in row:
                require(row["state_from"] in observed_states and observed_states[row["state_from"]] == data,
                        "retention lifecycle predecessor mismatch: " + name)
            if "resurrection_from" in row:
                prior = observed_states[row["resurrection_from"]]
                require(prior["tombstones"] == data["tombstones"] and 1 in prior["tombstones"],
                        "retention resurrection lacks observed tombstone: " + name)
            schema, value = schemas[client], _input_wire(client, data)
            expected = _expected_wire(client, row["expected"])
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            compact_save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            cost = json_command("retention_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "retention invalid positive costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            compact_save(budget_path, [[s, c] for _, s, c in budgets])
            reference_name = "retention_models_" + name
            reference = json_command(reference_name,
                runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == len(budgets),
                    "retention reference batch omitted observations: " + name)
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                native_name = "retention_native_" + case["name"]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_steps=steps, exact_cells=cells, world=str(path.relative_to(output)),
                            native_stdout=str((output / "commands" / native_name / "stdout").relative_to(output)),
                            reference_stdout=str((output / "commands" / reference_name / "stdout").relative_to(output)),
                            reference_index=mode_index)
                report["active_case"] = case["name"]
                checkpoint()
                native = json_command(native_name,
                    [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
                require(_equal(native, models[mode_index]), "retention native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "pure retention client changed world: " + case["name"])
                require(native.get("status") == "executed", "retention execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, {"kind": "success", "type": schema["result"],
                            "value": expected, "memory": [value], "events": events}),
                            "retention independent result mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells),
                            "retention exact credit mismatch: " + case["name"])
                    if row.get("lifecycle") and mode == "exact":
                        proposal = observation["value"][1]
                        deleted = _decode_ids(proposal[1])
                        require(deleted == _decode_ids(proposal[2]) and len(deleted) <= 128,
                                "retention mismatched paired proposal: " + name)
                        state = deepcopy(data)
                        state["entries"] = [e for e in state["entries"] if e["source"]["id"] not in deleted]
                        state["tombstones"] += deleted
                        require(all(e["source"]["id"] not in state["tombstones"] for e in state["entries"]),
                                "retention lifecycle resurrection: " + name)
                        observed_states[name] = state
                        case["observed_deleted_ids"] = deleted
                        case["atomic_application"] = "explicit adapter premise, not an executed database commit"
                else:
                    require(observation["kind"] == "resource" and observation["resource"] ==
                            ("steps" if mode == "short_steps" else "cells"),
                            "retention budget boundary: " + case["name"])
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        report.pop("active_command", None)
        report.pop("active_fixture", None)

    compact_save(directory / "fixtures.json", rows)
    checkpoint()
    try:
        perform()
    except Exception as error:
        report["failure"] = {"type": type(error).__name__, "message": str(error)}
        for case in report["cases"]:
            if case["status"] == "running":
                case["status"] = "failed"
        checkpoint()
        raise
    checkpoint()
    return report
