"""Actual source multirow proposal -> complete constraints -> one packed publication.

The scalar oracle below follows unique-swap.ral and multi.rs, independently of
Lean evaluation. Receipt payloads contain complete-row internal witnesses; the
HTTP participant-only result projection is an explicit external boundary, not a
claim that these wire packets are SQL rows or public source HTTP responses.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.reference_build import compile_reference
from proofs import transaction_checks as tx
from proofs.table_constraint_checks import row, physical, validate, rows_wire, decode_rows

CLIENTS = ("swap", "advance", "swap_publish", "advance_publish")


def state(rows=None, **kwargs):
    value = tx.state(**kwargs)
    del value["accounts"]
    value["rows"] = deepcopy([row(0, 1, 1), row(0, 2, 2)] if rows is None else rows)
    return value


def receipt(identity, rows):
    return {"identity": deepcopy(identity), "historical": deepcopy(rows)}


def encode_receipt(value):
    return tx.pair(tx.encode_identity(value["identity"], True), rows_wire(value["historical"]))


def decode_receipt(value):
    return {"identity": tx.decode_identity(value[1], True), "historical": decode_rows(value[2])}


def encode_audit(value):
    return tx.pair(tx.encode_identity(value["identity"], True),
                   tx.pair(rows_wire(value["before"]), rows_wire(value["after"])))


def decode_audit(value):
    return {"identity": tx.decode_identity(value[1], True),
            "before": decode_rows(value[2][1]), "after": decode_rows(value[2][2])}


def encode_state(value):
    return tx.pair(tx.pair(tx.nat(value["generation"]), tx.table(value["ordinary"], lambda _: "unit")),
        tx.pair(rows_wire(value["rows"]), tx.pair(tx.table(value["keyed"], encode_receipt),
          tx.pair(tx.table(value["inbox"], encode_receipt), tx.pair(tx.table(value["outbox"], encode_receipt),
            tx.sequence([encode_audit(a) for a in value["audits"]]))))))


def decode_state(value):
    header, body = value[1:]
    rows, histories = body[1:]
    keyed, rest = histories[1:]
    inbox, rest = rest[1:]
    outbox, audits = rest[1:]
    return state(decode_rows(rows), generation=header[1][1],
                 ordinary=tx.decode_table(header[2], lambda _: None),
                 keyed=tx.decode_table(keyed, decode_receipt), inbox=tx.decode_table(inbox, decode_receipt),
                 outbox=tx.decode_table(outbox, decode_receipt),
                 audits=[decode_audit(a) for a in tx.unsequence(audits)])


def outcome(kind, rows=None, diagnostic=None):
    if kind in ("fresh", "replay"):
        result = ["left", ["left", ["left" if kind == "fresh" else "right", rows_wire(rows)]]]
    else:
        result = tx.source_result(kind)
    return tx.pair(result, ["left", "unit"] if diagnostic is None else ["right", tx.nat(diagnostic)])


def request(operation="swap", **changes):
    # The decoder binds the route name/zero-argument declaration to these full
    # immutable bytes. No digest replaces identity equality. SourceTransaction
    # retains its independent producer provenance checks.
    identity = tx.identity(operation=tx.source_code("plain_swap" if operation == "swap" else "advance"),
                           amount=0, payload=[], **changes)
    return tx.request(identity)


def transition(operation, old, value):
    """Owner/tenant/row -> UNIQUE -> FK occur inside fresh business, before outbox."""
    value = deepcopy(value)
    identity = value["identity"]
    source_rows = [[r for r in old["rows"] if physical(r) == (0, identity[k])]
                   for k in ("source", "target")]
    value["facts"]["active"] = value["facts"]["active"] and all(len(rs) == 1 for rs in source_rows)
    if value["key"] is None:
        return deepcopy(old), outcome("rejected")
    if not tx.allowed(value):
        return deepcopy(old), outcome("denied")
    if old["generation"] != value["generation"]:
        return deepcopy(old), outcome("stale")

    def historical(previous, register=False, event_namespace=False):
        if tx.replay_identity(previous["identity"]) != tx.replay_identity(identity):
            return deepcopy(old), outcome("event_conflict" if event_namespace else "conflict")
        after = deepcopy(old)
        if register and value["event"] is not None:
            after["inbox"].insert(0, (value["event"], receipt(identity, previous["historical"])))
        return after, outcome("replay", previous["historical"])

    previous = tx.lookup(old["inbox"], value["event"])
    if previous is not None:
        return historical(previous, event_namespace=True)
    previous = tx.lookup(old["keyed"], value["key"])
    if previous is not None:
        return historical(previous, register=True)
    if any(k == value["key"] for k, _ in old["ordinary"]):
        return deepcopy(old), outcome("conflict")
    left, right = source_rows[0][0], source_rows[1][0]
    if left["fields"][0] == right["fields"][0]:
        return deepcopy(old), outcome("rejected")
    if operation == "advance" and not 0 <= right["fields"][0] <= 2:
        return deepcopy(old), outcome("rejected")
    participants = [left, right]
    final = deepcopy(participants + [r for r in old["rows"] if physical(r) not in
                                     ((0, identity["source"]), (0, identity["target"]))])
    final[0]["fields"][0] = right["fields"][0]
    final[1]["fields"][0] = left["fields"][0] if operation == "swap" else right["fields"][0] + 1
    code = validate("swap", old["rows"], final, participants)
    if code:
        return deepcopy(old), outcome("rejected", diagnostic=code)
    if tx.lookup(old["outbox"], identity["outbox"]) is not None:
        return deepcopy(old), outcome("event_conflict", diagnostic=0)
    after = deepcopy(old)
    after["rows"] = final
    saved = receipt(identity, final)
    after["keyed"].insert(0, (value["key"], deepcopy(saved)))
    if value["event"] is not None:
        after["inbox"].insert(0, (value["event"], deepcopy(saved)))
    if identity["outbox"] is not None:
        after["outbox"].insert(0, (identity["outbox"], deepcopy(saved)))
    after["audits"].insert(0, {"identity": deepcopy(identity), "before": deepcopy(old["rows"]),
                              "after": deepcopy(final)})
    return after, outcome("fresh", final, 0)


def fixtures():
    initial, req = state(), request()
    rows = []
    def add(name, operation="swap", old=None, req_value=None, provenance="valid source snapshot"):
        rows.append(dict(name=name, operation=operation, old=deepcopy(initial if old is None else old),
                         request=deepcopy(req if req_value is None else req_value), provenance=provenance))
    add("simultaneous-unique-swap")
    add("physical-order-from-request-not-list-position", old=state([row(0, 2, 2), row(0, 1, 1)]))
    add("unrelated-fk-preserved", old=state([row(0, 1, 1), row(0, 2, 2), row(0, 3, 3), row(1, 7, 3, 3)]))
    add("original-orphan-composite-fk", old=state([row(0, 1, 1), row(0, 2, 2), row(1, 7, 1, 1)]))
    add("advance-valid", "advance", req_value=request("advance"))
    add("advance-nonparticipant-unique-collision", "advance",
        state([row(0, 1, 1), row(0, 2, 2), row(0, 3, 3)]), request("advance"))
    add("advance-room-guard-before-validation", "advance", state([row(0, 1, 1), row(0, 2, 3)]), request("advance"))
    add("distinct-source-guard", old=state([row(0, 1, 1), row(0, 2, 1)]),
        provenance="corrupt snapshot: duplicate UNIQUE already present")
    add("row-before-unique-before-fk", old=state([row(0, 1, 0), row(0, 2, 2), row(0, 3, 2), row(1, 7, 8, 3)]),
        provenance="corrupt snapshot: row, UNIQUE and FK violations coexist")
    add("unique-before-fk", "advance", state([row(0, 1, 1), row(0, 2, 2), row(0, 3, 3), row(1, 7, 1, 1)]), request("advance"))
    saved = receipt(req["identity"], initial["rows"])
    occupied = state(outbox=[(req["identity"]["outbox"], saved)])
    add("late-outbox-refuses-entire-packet", old=occupied)
    occupied_bad = state([row(0, 1, 1), row(0, 2, 2), row(0, 3, 3)],
                         outbox=[(req["identity"]["outbox"], saved)])
    add("unique-precedes-late-outbox", "advance", occupied_bad, request("advance"))
    occupied_fk = state([row(0, 1, 1), row(0, 2, 2), row(1, 7, 1, 1)], outbox=[(9, saved)])
    add("fk-precedes-late-outbox", old=occupied_fk)
    add("ordinary-namespace-precedes-constraints", old=state(ordinary=[(7, None)]))
    add("aliased-source-ids-before-business", req_value=request(target=1))
    add("missing-current-source", old=state([row(0, 1, 1)]))
    revoked = deepcopy(req); revoked["facts"]["active"] = False
    add("revoked-before-invalid-constraints", old=occupied_fk, req_value=revoked)
    stale = deepcopy(req); stale["generation"] -= 1
    add("generation-before-invalid-constraints", old=occupied_fk, req_value=stale)
    absent = deepcopy(req); absent["key"] = None; absent["identity"]["key"] = None
    add("required-key-shape-before-business", req_value=absent)
    add("absent-events-do-not-reserve-identifiers", req_value=request(inbox=None, outbox=None))
    return rows


def check_table_transactions(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "table-transactions"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True, exist_ok=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "cases": [], "chains": [],
        "scope": "unique-swap.ral plain_swap/orphan and advance; inbox-first keyed audited source transaction; actual complete-table P0 validation and one packed publication",
        "boundaries": ["complete locked SQLite snapshots and canonical source decoding are adapter premises",
          "authenticated current credential/policy/ancestry facts remain external; source existence is computed from actual packet rows before replay",
          "complete-row historical payloads are private witnesses, not the source participant-only HTTP response; exact public projection remains external",
          "constraint diagnostics 1..7 preserve physical-participant/final-key/owner/tenant/row/UNIQUE/FK ordering; source guard failures retain normalized rejected with no diagnostic",
          "optional identities use full binary values and exact immutable payloads; route-to-declaration/zero-argument decoding is external",
          "multirow validates simultaneous final UNIQUE, unlike sequential relational batch; the existing table corpus separately covers sequential rejection",
          "P0 packed put is not a proof of SQLite durable acknowledgment or unknown-commit recovery"],
        "toolchain_premise": "Frozen Lean source is compiled through generated C and its compiler; Rust renderer/runtime/toolchain are explicit premises. Finite agreement is not universal host refinement."}
    manifest["table_transactions"] = report

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def checkpoint():
        save(directory / "results.json", report)

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        destination = directory / "frozen" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        artifact(destination)
        return data

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt_value = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt_value
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        require(receipt_value["returncode"] == 0, "table transaction command failed: " + name)
        return receipt_value

    def json_command(name, argv):
        command(name, argv)
        return json.loads((output / "commands" / name / "stdout").read_text())

    try:
        for relative in ("proofs/table_transaction_checks.py", "proofs/transaction_checks.py",
                         "proofs/table_constraint_checks.py", "proofs/retention_checks.py",
                         "proofs/value_checks.py", "proofs/storage_checks.py", "proofs/evolution_checks.py",
                         "proofs/reference_build.py", "proofs/native_build.py", "proofs/lean-toolchain",
                         "bootstrap_support/evidence.py", "examples/unique-swap.ral", "tests/smoke/unique_swap_smoke.py",
                         "runtime/src/multi.rs", "runtime/src/relational.rs"):
            freeze(relative)
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.TableTransactionRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            relative = module.replace(".", "/") + ".lean"
            data = freeze("proofs/" + relative)
            frozen = output / relative
            require(frozen.is_file() and frozen.read_bytes() == data,
                    "table transaction compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split()
                               if (root / "proofs" / (name.replace(".", "/") + ".lean")).is_file())
        report["reference_build"] = compile_reference(root, output, lean, "Ral.TableTransactionRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch = {}, [], []
        for client in CLIENTS:
            emitted = json_command("table_transaction_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "table transaction renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs")); artifact(corpus / (client + ".json"))
            modules.append((client, client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
        imports = stage_native_modules(corpus, modules, command, require, artifact, "table_transaction")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(imports) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        target = corpus / "target"
        command("table_transaction_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline",
            "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        executable = target / "debug/ral-native"
        artifact(executable)

        def run_case(case, publish=False, observed=None, suffix=""):
            name = case["name"] + suffix
            client = case["operation"] + ("_publish" if publish else "")
            old = deepcopy(case["old"]) if observed is None else decode_state(observed)
            raw_old = encode_state(old) if observed is None else observed
            require(encode_state(old) == raw_old, "observed table packet failed exact roundtrip: " + name)
            request_value = case["request"]
            raw_request = tx.encode_request(request_value, True)
            after, expected = transition(case["operation"], old, request_value)
            raw_after = encode_state(after)
            argument = tx.pair(raw_old, raw_request)
            memory = [raw_old, raw_request] if publish else [argument]
            value = expected if publish else tx.pair(raw_after, expected)
            events = ["unit", "unit"]
            schema = schemas[client]
            label = name + "_" + client
            path = directory / "worlds" / (label + ".json")
            path.parent.mkdir(exist_ok=True)
            save(path, {"memory": [[ty, v] for ty, v in zip(schema["store"], memory)],
                        "event": "Unit", "events": events})
            artifact(path)
            cost = json_command("table_transaction_cost_" + label, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            modes = [("exact", steps, cells), ("spare", steps + 7, cells + 11),
                     ("step_short", steps - 1, cells), ("cell_short", steps, cells - 1)]
            if publish:
                modes += [("before_put", cost["before_put_steps"], cells),
                          ("after_put", cost["after_put_steps"], cells),
                          ("publication_cells", steps, cost["publication_cells"])]
            budgets = directory / "worlds" / (label + "_budgets.json")
            save(budgets, [[s, c] for _, s, c in modes]); artifact(budgets)
            refs = json_command("table_transaction_reference_" + label,
                                runner + ["--batch", client, str(path), str(budgets)])["observations"]
            require(len(refs) == len(modes), "reference omitted resource mode: " + label)
            observed_modes = {}
            for (mode, step_budget, cell_budget), reference in zip(modes, refs):
                native = json_command("table_transaction_native_" + label + "_" + mode,
                    [str(executable), client, str(path), str(step_budget), str(cell_budget)])
                report["cases"].append({"name": label + "_" + mode, "cost": cost,
                    "native": native, "reference": reference, "oracle_value": value,
                    "provenance": case.get("provenance", "observed native packet continuation")})
                checkpoint()
                require(native == reference, "table transaction native/reference mismatch: " + label + "_" + mode)
                observation = native["observation"]
                expected_memory = [raw_after, raw_request] if publish and mode not in ("before_put", "publication_cells") else memory
                require(observation["memory"] == expected_memory and observation["events"] == events,
                        "packed row/history/audit/inbox/outbox frame mismatch: " + label + "_" + mode)
                if mode in ("exact", "spare"):
                    require(observation == {"kind": "success", "type": schema["result"], "value": value,
                                            "memory": expected_memory, "events": events},
                            "independent constrained source oracle mismatch: " + label + "_" + mode)
                    require((native["steps_left"], native["cells_left"]) == ((0, 0) if mode == "exact" else (7, 11)),
                            "exact/spare credits mismatch: " + label)
                else:
                    resource = "cells" if mode in ("cell_short", "publication_cells") else "steps"
                    require(observation["kind"] == "resource" and observation["resource"] == resource,
                            "resource classification mismatch: " + label + "_" + mode)
                    cuts = {"before_put": (0, 4), "after_put": (0, 2), "publication_cells": (4, 1)}
                    if mode in cuts:
                        require((native["steps_left"], native["cells_left"]) == cuts[mode],
                                "publication cut credits mismatch: " + label + "_" + mode)
                observed_modes[mode] = native
            return observed_modes

        observations = {}
        for case in fixtures():
            run_case(case)
            observations[case["name"]] = run_case(case, publish=True)
        original = dict(name="observed-first", operation="swap", old=state(), request=request())
        first = observations["simultaneous-unique-swap"]["exact"]["observation"]["memory"][0]
        repeated = run_case(original, True, first, "_repeat")["exact"]["observation"]
        require(repeated["memory"][0] == first, "same-key retry repeated constrained business")
        second_case = dict(original, name="observed-second", request=request(key=17, inbox=19, outbox=19))
        second = run_case(second_case, True, first)["exact"]["observation"]["memory"][0]
        historical = run_case(original, True, second, "_historical_after_second")["exact"]["observation"]
        require(historical["memory"][0] == second and historical["value"] ==
                outcome("replay", decode_state(first)["rows"]),
                "historical replay replaced current rows or returned recomputed business")
        revoked = deepcopy(original)
        revoked["name"] = "observed-current-authority-before-history"
        revoked["request"]["facts"]["active"] = False
        run_case(revoked, True, first)
        changed = deepcopy(original)
        changed["name"] = "observed-identity-conflict-before-business"
        changed["request"]["identity"]["payload"] = [1]
        run_case(changed, True, first)
        other = deepcopy(original)
        other["name"] = "observed-current-authorized-different-principal"
        other["request"]["identity"]["subject"] = 8
        other["request"]["facts"] = tx.facts(principal=(8, 4))
        run_case(other, True, first)
        for cut in ("before_put", "after_put", "publication_cells"):
            actual = observations["simultaneous-unique-swap"][cut]["observation"]["memory"][0]
            retry = run_case(original, True, actual, "_retry_" + cut)["exact"]["observation"]
            require(retry["memory"][0] == first, "fault-cut retry diverged or duplicated constrained effect: " + cut)
            report["chains"].append({"kind": "native fault-cut packet retry", "cut": cut,
                "observed_input_sha256": digest(json.dumps(actual, separators=(",", ":")).encode()),
                "observed_final_sha256": digest(json.dumps(retry["memory"][0], separators=(",", ":")).encode())})
        report["chains"].append({"kind": "native fresh -> repeat -> second fresh -> historical first",
            "first": encode_state(decode_state(first)), "current": encode_state(decode_state(second))})
        report["fixture_count"] = len(fixtures())
        report["status"] = "passed"
    except Exception as error:
        report["status"] = "failed"
        report["failure"] = str(error)
        raise
    finally:
        checkpoint()
