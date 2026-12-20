"""Source-derived transaction oracle and imported/P0-publication native corpus.

This does not execute SQLite or authenticate facts. It preserves the original
TransactionComposition keyed-first policy and runtime/src/multi.rs inbox-first
policy separately, including inbox insertion on keyed replay. Source strings
use reversible marker-prefixed base-256 integers stored as binary P0 values;
there is no hash equality or unary-magnitude comparison of source identifiers.

Reports reference complete command stdout (with a zero-based observations
batch index for the reference) and one compact oracle artifact per fixture.
Deep wire values never enter the pretty-printed report; artifact hashes bind
the retained bytes without replacing the full in-memory equality checks.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re
import sys

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.storage_checks import _compact


LIMIT = 1_000_000


def pair(a, b):
    return ["pair", a, b]


def nat(n):
    return ["nat", n]


def boolean(value):
    return ["left" if value else "right", "unit"]


def sequence(values):
    out = ["roll", ["left", "unit"]]
    for value in reversed(values):
        out = ["roll", ["right", pair(value, out)]]
    return out


def unsequence(value):
    out = []
    while value != ["roll", ["left", "unit"]]:
        assert value[0] == "roll" and value[1][0] == "right"
        head, value = value[1][1][1:]
        out.append(head)
    return out


def binary(value):
    assert isinstance(value, int) and value >= 0
    if value == 0:
        return ["left", "unit"]
    digits = []
    while value > 1:
        digits.append(boolean(bool(value & 1)))
        value >>= 1
    return ["right", sequence(digits)]


def unbinary(value):
    if value == ["left", "unit"]:
        return 0
    assert value[0] == "right"
    out = 1
    for bit in reversed(unsequence(value[1])):
        assert bit in (["left", "unit"], ["right", "unit"])
        out = out * 2 + (bit[0] == "left")
    return out


def source_code(text):
    raw = text.encode("utf-8")
    assert 1 <= len(raw) <= 128
    encoded = int.from_bytes(b"\x01" + raw, "big")
    # Exact inverse, including leading zero bytes: no hashes or normalization.
    assert encoded.to_bytes((encoded.bit_length() + 7) // 8, "big") == b"\x01" + raw
    return encoded


def identity(**changes):
    value = dict(operation=11, key=7, inbox=9, outbox=9, source=1, target=2,
                 subject=3, tenant=4, amount=3, payload=[65, 66])
    value.update(changes)
    return value


def replay_identity(value):
    # multi.rs identity_bytes includes operation/ordered rows/args/key/inbox/
    # outbox, but not principal; producer metadata is a disclosure obligation.
    return tuple(value[name] if name != "payload" else tuple(value[name]) for name in
                 ("operation", "key", "inbox", "outbox", "source", "target", "amount", "payload"))


def optional_binary(value):
    return ["left", "unit"] if value is None else ["right", binary(value)]


def unoptional_binary(value):
    return None if value == ["left", "unit"] else unbinary(value[1])


def encode_identity(value, source=False):
    key_codec = optional_binary if source else binary
    return pair(pair(binary(value["operation"]), pair(key_codec(value["key"]),
                pair(key_codec(value["inbox"]), key_codec(value["outbox"])))),
                pair(pair(binary(value["source"]), binary(value["target"])),
                     pair(pair(nat(value["subject"]), nat(value["tenant"])),
                          pair(binary(value["amount"]), sequence([nat(n) for n in value["payload"]])))))


def decode_identity(value, source=False):
    key_codec = unoptional_binary if source else unbinary
    metadata, content = value[1:]
    operation, ids = metadata[1:]
    key, events = ids[1:]
    inbox, outbox = events[1:]
    sources, rest = content[1:]
    producer, body = rest[1:]
    amount, payload = body[1:]
    return identity(operation=unbinary(operation), key=key_codec(key), inbox=key_codec(inbox),
                    outbox=key_codec(outbox), source=unbinary(sources[1]), target=unbinary(sources[2]),
                    subject=producer[1][1], tenant=producer[2][1], amount=unbinary(amount),
                    payload=[n[1] for n in unsequence(payload)])


def balances(value):
    return pair(binary(value[0]), binary(value[1]))


def unbalances(value):
    return (unbinary(value[1]), unbinary(value[2]))


def receipt(id_value=None, historical=(7, 23)):
    return dict(identity=deepcopy(id_value if id_value is not None else identity()), historical=historical)


def encode_receipt(value, source=False):
    return pair(encode_identity(value["identity"], source), balances(value["historical"]))


def decode_receipt(value, source=False):
    return dict(identity=decode_identity(value[1], source), historical=unbalances(value[2]))


def table(values, encode):
    return sequence([pair(binary(key), encode(value)) for key, value in values])


def decode_table(value, decode):
    return [(unbinary(row[1]), decode(row[2])) for row in unsequence(value)]


def state(accounts=(10, 20), keyed=(), inbox=(), outbox=(), ordinary=(), generation=5, audits=()):
    return deepcopy(dict(accounts=accounts, keyed=list(keyed), inbox=list(inbox), outbox=list(outbox),
                         ordinary=list(ordinary), generation=generation, audits=list(audits)))


def encode_audit(value, source=False):
    return pair(encode_identity(value["identity"], source), pair(balances(value["before"]), balances(value["after"])))


def decode_audit(value, source=False):
    return dict(identity=decode_identity(value[1], source), before=unbalances(value[2][1]), after=unbalances(value[2][2]))


def encode_state(value, source=False):
    encode_record = lambda record: encode_receipt(record, source)
    return pair(pair(nat(value["generation"]), table(value["ordinary"], lambda _: "unit")),
                pair(balances(value["accounts"]), pair(table(value["keyed"], encode_record),
                     pair(table(value["inbox"], encode_record), pair(table(value["outbox"], encode_record),
                          sequence([encode_audit(a, source) for a in value["audits"]]))))))


def decode_state(value, source=False):
    decode_record = lambda record: decode_receipt(record, source)
    header, body = value[1:]
    accounts, histories = body[1:]
    keyed, rest = histories[1:]
    inbox, rest = rest[1:]
    outbox, audits = rest[1:]
    return state(unbalances(accounts), decode_table(keyed, decode_record),
                 decode_table(inbox, decode_record), decode_table(outbox, decode_record),
                 decode_table(header[2], lambda _: None), header[1][1],
                 [decode_audit(a, source) for a in unsequence(audits)])


def row(who=(3, 4), owner=None, exists=True, permitted=True):
    return dict(who=who, owner=who if owner is None else owner, exists=exists, permitted=permitted)


def facts(active=True, source_one=True, source_two=True, principal=(3, 4)):
    # Source ownership and authorization-policy facts are distinct from the
    # credential row. A second currently authorized principal can access the
    # same physical sources; it does not become the historical producer.
    return dict(active=active, principal=row(principal), ancestors=[],
                sources=[row(permitted=source_one), row(permitted=source_two)])


def encode_row(value):
    ident = lambda who: pair(nat(who[0]), nat(who[1]))
    return pair(pair(ident(value["who"]), ident(value["owner"])),
                pair(boolean(value["exists"]), boolean(value["permitted"])))


def encode_facts(value):
    return pair(boolean(value["active"]), pair(encode_row(value["principal"]),
                pair(sequence([boolean(n) for n in value["ancestors"]]),
                     sequence([encode_row(r) for r in value["sources"]]))))


def request(id_value=None, current=None, generation=5, key=None, event=None):
    id_value = deepcopy(identity() if id_value is None else id_value)
    return dict(identity=id_value, facts=deepcopy(facts() if current is None else current), generation=generation,
                key=id_value["key"] if key is None else key, event=id_value["inbox"] if event is None else event)


def encode_request(value, source=False):
    key_codec = optional_binary if source else binary
    return pair(encode_facts(value["facts"]), pair(nat(value["generation"]),
                pair(key_codec(value["key"]), pair(key_codec(value["event"]), encode_identity(value["identity"], source)))))


def allowed(value):
    id_value, current = value["identity"], value["facts"]
    live = lambda r: r["who"] == r["owner"] and r["exists"] and r["permitted"]
    return (value["key"] == id_value["key"] and value["event"] == id_value["inbox"] and
            current["active"] and live(current["principal"]) and len(current["ancestors"]) <= 16 and
            all(current["ancestors"]) and len(current["sources"]) == 2 and all(map(live, current["sources"])) and
            current["principal"]["who"] == (id_value["subject"], id_value["tenant"]) and
            id_value["source"] != id_value["target"])


def lookup(rows, key):
    if key is None:
        return None
    return next((value for name, value in rows if name == key), None)


def result(kind, value=None):
    if kind in ("fresh", "replay"):
        return ["left", ["left" if kind == "fresh" else "right", balances(value)]]
    tags = {"conflict": ("left", "left"), "rejected": ("left", "right"),
            "denied": ("right", "left"), "stale": ("right", "right")}
    one, two = tags[kind]
    return ["right", [one, [two, "unit"]]]


def source_result(kind, value=None):
    return ["right", "unit"] if kind == "event_conflict" else ["left", result(kind, value)]


def transition(policy, old, value, requires_key=True, audited=True, source_mode=False):
    """Independent source oracle; baseline and source retain distinct outcomes."""
    outcome = source_result if source_mode else result
    if (value["key"] is not None) != requires_key:
        return deepcopy(old), outcome("rejected")
    if not allowed(value):
        return deepcopy(old), outcome("denied")
    if old["generation"] != value["generation"]:
        return deepcopy(old), outcome("stale")
    id_value = value["identity"]
    stored_key = lookup(old["keyed"], value["key"])
    stored_event = lookup(old["inbox"], value["event"])

    def historical(previous, register=False, event_namespace=False):
        if replay_identity(previous["identity"]) != replay_identity(id_value):
            return deepcopy(old), outcome("event_conflict" if source_mode and event_namespace else "conflict")
        after = deepcopy(old)
        if register and value["event"] is not None:
            after["inbox"].insert(0, (value["event"], receipt(id_value, previous["historical"])))
        return after, outcome("replay", previous["historical"])

    if policy == "inbox" and stored_event is not None:
        return historical(stored_event, event_namespace=True)
    if stored_key is not None:
        return historical(stored_key, register=policy == "inbox")
    if lookup(old["ordinary"], value["key"]) is not None or any(k == value["key"] for k, _ in old["ordinary"]):
        return deepcopy(old), outcome("conflict")
    if policy == "keyed" and stored_event is not None:
        return historical(stored_event, event_namespace=True)
    source, target = old["accounts"]
    amount = id_value["amount"]
    occupied = id_value["outbox"] is not None and lookup(old["outbox"], id_value["outbox"]) is not None
    if not source_mode and occupied:
        return deepcopy(old), outcome("rejected")
    if not (1 <= amount <= LIMIT and 0 <= source <= LIMIT and 0 <= target <= LIMIT and
            amount <= source and target + amount <= LIMIT):
        return deepcopy(old), outcome("rejected")
    next_accounts = (source - amount, target + amount)
    # multi.rs executes the business body before its outbox INSERT; that
    # INSERT's uniqueness failure is event_conflict, rolling back everything.
    if occupied:
        return deepcopy(old), outcome("event_conflict")
    after = deepcopy(old)
    after["accounts"] = next_accounts
    new_receipt = receipt(id_value, after["accounts"])
    if value["key"] is not None:
        after["keyed"].insert(0, (value["key"], new_receipt))
    if value["event"] is not None:
        after["inbox"].insert(0, (value["event"], new_receipt))
    if id_value["outbox"] is not None:
        after["outbox"].insert(0, (id_value["outbox"], new_receipt))
    if audited:
        after["audits"].insert(0, dict(identity=deepcopy(id_value), before=old["accounts"], after=after["accounts"]))
    assert sum(after["accounts"]) == sum(old["accounts"])
    assert all(0 <= n <= LIMIT <= 9223372036854775807 for n in after["accounts"])
    return after, outcome("fresh", after["accounts"])


def disclose(old, value, audit=None, source=False):
    if not allowed(value):
        return ["left", "unit"]
    record = audit if audit is not None else lookup(old["outbox"], value["identity"]["outbox"])
    provenance = lambda ident: tuple(ident[k] for k in ("source", "target", "subject", "tenant"))
    if record is None or provenance(record["identity"]) != provenance(value["identity"]):
        return ["left", "unit"]
    return ["right", encode_audit(record, source) if audit is not None else encode_receipt(record, source)]


def fixtures():
    """Retain 29 transaction/five read names; provenance means sources/producer."""
    initial, req = state(), request()
    committed, _ = transition("inbox", initial, req)
    historical = receipt()
    changed = identity(payload=[65, 67])
    keyed = state((0, 30), [(7, historical)])
    divergent = state((0, 30), [(7, receipt(changed))], [(9, historical)])
    blocked = state((0, 30), [(7, historical)], [(9, receipt(changed))])
    rows = []
    def add(name, policy="inbox", old=None, request_value=None):
        rows.append(dict(name=name, policy=policy, old=deepcopy(initial if old is None else old),
                         request=deepcopy(req if request_value is None else request_value)))
    add("baseline-fresh", "keyed")
    add("production-fresh")
    add("baseline-replay-unchanged", "keyed", keyed)
    add("production-replay-register-inbox", old=keyed)
    add("baseline-key-conflict-precedes-inbox", "keyed", divergent)
    add("production-inbox-precedes-key-conflict", old=divergent)
    add("baseline-key-precedes-inbox-conflict", "keyed", blocked)
    add("production-inbox-conflict-precedes-key", old=blocked)
    add("retry-no-second-effect", old=committed)
    add("zero-amount", request_value=request(identity(amount=0)))
    add("unfunded", old=state((2, 20)))
    add("destination-source-bound", old=state((10, LIMIT)))
    add("invalid-old-source-range", old=state((LIMIT + 1, 20)))
    add("amount-above-i64", request_value=request(identity(amount=9223372036854775808, payload=[])))
    add("immutable-payload-conflict", old=committed, request_value=request(changed))
    add("ordinary-key-namespace-conflict", old=state(ordinary=[(7, None)]))
    add("occupied-outbox", old=state(outbox=[(9, historical)]))
    add("revoked-before-history", old=committed, request_value=request(current=facts(active=False)))
    add("source-revoked-before-history", old=committed, request_value=request(current=facts(source_one=False)))
    add("stale-generation-before-history", old=committed, request_value=request(generation=4))
    add("aliased-participants", request_value=request(identity(target=1, payload=[])))
    add("different-producer", request_value=request(identity(subject=8, payload=[])))
    add("distinct-inbox-outbox-identifiers", request_value=request(identity(outbox=12)))
    add("changed-outbox-identity", old=committed, request_value=request(identity(outbox=12)))
    add("changed-operation-identity", old=committed, request_value=request(identity(operation=12)))
    add("changed-participant-identity", old=committed, request_value=request(identity(target=8)))
    add("changed-amount-identity", old=committed, request_value=request(identity(amount=4)))
    add("request-inbox-metadata-mismatch", old=committed, request_value=request(event=10))
    add("exact-declared-boundary", old=state((3, 999997)))
    assert len(rows) == 29
    reads = [dict(name="authorized-immutable-outbox", old=committed, request=req),
             dict(name="revoked-outbox-reader", old=committed, request=request(current=facts(active=False))),
             dict(name="revoked-outbox-source", old=committed, request=request(current=facts(source_two=False))),
             dict(name="absent-outbox", old=initial, request=req),
             dict(name="different-immutable-outbox-provenance",
                  old=state((7, 23), outbox=[(9, receipt(identity(target=8)))]), request=req)]
    return rows, reads


def check_transactions(root, output, lean, environment, manifest, execute, require):
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    root, output = Path(root).resolve(), Path(output).resolve()
    directory, corpus = output / "transactions", output / "transactions" / "corpus"
    corpus.mkdir(parents=True, exist_ok=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "cases": [], "chains": [],
              "scope": "two named policies; binary identifiers; P0 publication only; authenticated complete snapshots and SQLite durability external",
              "toolchain_premise": "Frozen Lean reference is compiled through generated C and its compiler; Rust renderer/runtime/toolchain remain conditional. Finite agreement is not universal refinement."}
    manifest["transactions"] = report

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def wire_artifact(path, value):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(_compact(value) + "\n")
        artifact(path)

    def checkpoint():
        save(directory / "results.json", report)

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        target = directory / "frozen" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        artifact(target)
        return data

    for relative in ("proofs/transaction_checks.py", "proofs/reference_build.py",
                     "proofs/storage_checks.py", "proofs/lean-toolchain", "bootstrap_support/evidence.py",
                     "runtime/src/multi.rs", "examples/transfer.ral", "proofs/TransactionComposition.lean",
                     "proofs/Observability.lean"):
        freeze(relative)
    freeze("proofs/native_build.py")
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    pending, seen = ["Ral.TransactionRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = "proofs/" + module.replace(".", "/") + ".lean"
        data = freeze(relative)
        require((output / (module.replace(".", "/") + ".lean")).read_bytes() == data,
                "transaction compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split()
                           if (root / "proofs" / (name.replace(".", "/") + ".lean")).is_file())

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt_value = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt_value
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        require(receipt_value["returncode"] == 0, "transaction command failed: " + name)
        return receipt_value

    def json_command(name, argv):
        command(name, argv)
        return json.loads((output / "commands" / name / "stdout").read_text())

    from proofs.reference_build import compile_reference
    report["reference_build"] = compile_reference(
        root, output, lean, "Ral.TransactionRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    schemas, modules, dispatch, lengths = {}, [], [], []
    clients = ("keyed", "inbox", "keyed_publish", "inbox_publish", "read_outbox", "read_audit",
               "production", "production_publish", "production_observed", "production_observed_publish",
               "unkeyed", "unkeyed_publish", "unkeyed_observed", "unkeyed_observed_publish",
               "source_read_outbox", "source_read_audit")
    for client in clients:
        emitted = json_command("transaction_emit_" + client, runner + ["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "transaction renderer rejected " + client)
        schemas[client] = emitted["schema"]
        (corpus / (client + ".rs")).write_text(emitted["program"])
        wire_artifact(corpus / (client + ".json"), emitted["schema"])
        artifact(corpus / (client + ".rs"))
        lengths.append(len(emitted["program"]))
        modules.append((client, client + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    modules = stage_native_modules(
        corpus, modules, command, require, artifact, "transaction",
        recursion_limit=max(lengths) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths) + 256) + '"]\nuse ral_native_runtime as rt;\n' +
        '\n'.join(modules) + '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
        '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    target = corpus / "target"
    command("transaction_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=900)
    executable = target / "debug/ral-native"
    artifact(executable)

    def run_case(row, publish=False, read=False, audit=None, suffix="", observed_state=None, source=False,
                 collector_events=None):
        events = ["unit", "unit"] if collector_events is None else list(collector_events)
        name = row["name"] + suffix
        declaration = row.get("declaration", "production_observed")
        if read or audit is not None:
            client = ("source_" if source else "") + ("read_audit" if audit is not None else "read_outbox")
        else:
            client = (declaration if source else row["policy"]) + ("_publish" if publish else "")
        old = deepcopy(row["old"]) if observed_state is None else decode_state(observed_state, source)
        raw_old = encode_state(old, source) if observed_state is None else observed_state
        require(encode_state(old, source) == raw_old, "transaction observed packet did not roundtrip: " + name)
        req = row["request"]
        raw_request = encode_request(req, source)
        argument = pair(raw_old, raw_request)
        if read or audit is not None:
            after, expected = old, disclose(old, req, audit, source)
        else:
            after, expected = transition("inbox" if source else row["policy"], old, req,
                                        requires_key=not source or not declaration.startswith("unkeyed"),
                                        audited=not source or declaration.endswith("observed"), source_mode=source)
        raw_after = encode_state(after, source)
        if audit is not None:
            argument = pair(argument, encode_audit(audit, source))
        if publish:
            memory, output_value = [raw_old, raw_request], expected
        else:
            memory = [argument]
            output_value = expected if read or audit is not None else pair(raw_after, expected)
        schema = schemas[client]
        path = directory / "worlds" / (name + "_" + client + ".json")
        wire_artifact(path, {"memory": [[ty, value] for ty, value in zip(schema["store"], memory)],
                             "event": "Unit", "events": events})
        label = name + "_" + client
        oracle_path = directory / "worlds" / (label + "_oracle.json")
        wire_artifact(oracle_path, output_value)
        cost_name = "transaction_cost_" + label
        cost = json_command(cost_name, runner + ["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        modes = [("exact", steps, cells), ("spare", steps + 7, cells + 11),
                 ("step_short", steps - 1, cells), ("cell_short", steps, cells - 1)]
        if publish:
            modes.extend([( "before_put", cost["before_put_steps"], cells),
                          ("after_put", cost["after_put_steps"], cells),
                          ("publication_cells", steps, cost["publication_cells"])])
        budgets_path = directory / "worlds" / (label + "_budgets.json")
        save(budgets_path, [[s, c] for _, s, c in modes]); artifact(budgets_path)
        reference_name = "transaction_reference_" + label
        references = json_command(reference_name,
                                  runner + ["--batch", client, str(path), str(budgets_path)])["observations"]
        require(len(references) == len(modes), "transaction reference omitted budgets: " + label)
        observed = {}
        for batch_index, ((mode, supplied_steps, supplied_cells), reference) in enumerate(zip(modes, references)):
            native_name = "transaction_native_" + label + "_" + mode
            native = json_command(native_name,
                                  [str(executable), client, str(path), str(supplied_steps), str(supplied_cells)])
            report["cases"].append({
                "name": label + "_" + mode,
                "cost": {"stdout": "commands/" + cost_name + "/stdout"},
                "native": {"stdout": "commands/" + native_name + "/stdout"},
                "reference": {"stdout": "commands/" + reference_name + "/stdout",
                              "field": "observations", "batch_index": batch_index},
                "oracle_value": {"path": str(oracle_path.relative_to(output))},
                "world": str(path.relative_to(output)),
                "supplied_steps": supplied_steps, "supplied_cells": supplied_cells})
            checkpoint()
            require(native == reference, "transaction native/reference mismatch: " + label + "_" + mode)
            observation = native["observation"]
            expected_memory = [raw_after, raw_request] if publish and mode not in ("before_put", "publication_cells") else memory
            require(observation["memory"] == expected_memory and observation["events"] == events,
                    "transaction complete publication/frame mismatch: " + label + "_" + mode)
            if mode in ("exact", "spare"):
                require(observation == {"kind": "success", "type": schema["result"], "value": output_value,
                                       "memory": expected_memory, "events": events},
                        "transaction independent source oracle mismatch: " + label + "_" + mode)
                require((native["steps_left"], native["cells_left"]) == ((0, 0) if mode == "exact" else (7, 11)),
                        "transaction exact/spare credits mismatch: " + label)
            else:
                resource = "cells" if mode in ("cell_short", "publication_cells") else "steps"
                require(observation["kind"] == "resource" and observation["resource"] == resource,
                        "transaction exhaustion classification mismatch: " + label + "_" + mode)
                cutpoints = {"before_put": (0, 4), "after_put": (0, 2), "publication_cells": (4, 1)}
                if mode in cutpoints:
                    require((native["steps_left"], native["cells_left"]) == cutpoints[mode],
                            "transaction publication credits mismatch: " + label + "_" + mode)
            observed[mode] = native
        return observed

    rows, reads = fixtures()
    observations = {}
    for row_value in rows:
        run_case(row_value)
        observations[row_value["name"]] = run_case(row_value, publish=True)
    for row_value in reads:
        run_case(row_value, read=True)

    # Preserve the original 29+5 corpus above, and independently exercise the
    # optional source ABI. These entries always use the runtime's inbox-first
    # order; they do not assert equivalence with the keyed-first baseline.
    source_observations = {}
    for row_value in rows:
        run_case(row_value, source=True)
        source_observations[row_value["name"]] = run_case(row_value, publish=True, source=True)
    for row_value in reads:
        run_case(row_value, read=True, source=True)

    declarations = ("production", "production_observed", "unkeyed", "unkeyed_observed")
    for declaration in declarations:
        for has_inbox in (False, True):
            for has_outbox in (False, True):
                id_value = identity(
                    key=None if declaration.startswith("unkeyed") else source_code("key"),
                    inbox=source_code("inbox") if has_inbox else None,
                    outbox=source_code("outbox") if has_outbox else None,
                    payload=[65, 66] if has_outbox else [])
                row_value = dict(name=f"optional-{declaration}-inbox-{has_inbox}-outbox-{has_outbox}",
                                 declaration=declaration, old=state(), request=request(id_value))
                run_case(row_value, source=True)
                seen = run_case(row_value, publish=True, source=True)
                current = seen["exact"]["observation"]["memory"][0]
                # No key and no inbox means no exactly-once promise. With only
                # outbox present its uniqueness guard rejects the second call;
                # with no identifiers a second business effect is intentional.
                run_case(row_value, publish=True, source=True, suffix="_repeat", observed_state=current)
    for declaration, bad_key in (("production", None), ("unkeyed", source_code("forbidden"))):
        run_case(dict(name="declaration-key-shape-" + declaration, declaration=declaration,
                      old=state(), request=request(identity(key=bad_key, inbox=None, outbox=None, payload=[]))),
                 publish=True, source=True)

    for declaration in ("production", "production_observed"):
        for amount in (3, 0):
            row_value = dict(name=f"source-occupied-outbox-{declaration}-amount-{amount}", declaration=declaration,
                             old=state(outbox=[(9, receipt())]), request=request(identity(amount=amount)))
            run_case(row_value, source=True)
            actual = run_case(row_value, publish=True, source=True)["exact"]["observation"]
            expected_collision = ["right", "unit"] if amount == 3 else ["left", result("rejected")]
            require(actual["value"] == expected_collision and actual["memory"][0] == encode_state(row_value["old"], True),
                    "source must distinguish late event_conflict from earlier business rejection and roll back the whole packet")

    key_only = dict(name="key-only-first", declaration="production", old=state(),
                    request=request(identity(key=source_code("first"), inbox=None, outbox=None, payload=[])))
    first = run_case(key_only, publish=True, source=True)["exact"]["observation"]["memory"][0]
    second_request = request(identity(key=source_code("second"), inbox=None, outbox=None, payload=[]))
    second = run_case(dict(key_only, name="key-only-second-distinct-key", request=second_request),
                      publish=True, source=True, observed_state=first)["exact"]["observation"]["memory"][0]
    second_packet = decode_state(second, True)
    require(second_packet["accounts"] == (4, 26) and len(second_packet["keyed"]) == 2 and
            not second_packet["inbox"] and not second_packet["outbox"] and not second_packet["audits"],
            "key-only source consumed an absent event or manufactured an audit row")
    for field in ("inbox", "outbox"):
        changed = deepcopy(key_only["request"]["identity"])
        changed[field] = source_code("new-" + field)
        run_case(dict(key_only, name="presence-is-immutable-" + field, request=request(changed)),
                 publish=True, source=True, observed_state=first)
    # A typed-library Option probe, not a claim that source text accepts an
    # empty key: absence must remain distinct even from an occupied numeric zero.
    zero_receipt = receipt(identity(key=0, inbox=0, outbox=0))
    run_case(dict(key_only, name="library-none-does-not-alias-some-zero",
                  old=state(inbox=[(0, zero_receipt)], outbox=[(0, zero_receipt)])),
             publish=True, source=True)

    # Producer does not participate in historical request equality. Both policies
    # must allow a new *currently authorized* principal to replay identical work;
    # that principal still cannot read the original producer's outbox/audit.
    produced = observations["production-fresh"]["exact"]["observation"]["memory"][0]
    other_request = request(identity(subject=8), current=facts(principal=(8, 4)))
    for policy in ("keyed", "inbox"):
        other = dict(name="different-authorized-principal-" + policy, policy=policy, old=state(), request=other_request)
        run_case(other, publish=True, observed_state=produced)
    keyed_only = observations["baseline-replay-unchanged"]["exact"]["observation"]["memory"][0]
    run_case(dict(name="different-principal-registers-missing-inbox", policy="inbox",
                  old=state(), request=other_request), publish=True, observed_state=keyed_only)
    other = dict(name="different-authorized-principal-outbox", old=state(), request=other_request)
    run_case(other, read=True, observed_state=produced)
    actual_audit = decode_state(produced)["audits"][0]
    run_case(other, audit=actual_audit, observed_state=produced, suffix="_audit")
    run_case(dict(name="original-principal-audit", old=state(), request=request()),
             audit=actual_audit, observed_state=produced)
    run_case(dict(name="outbox-does-not-require-historical-arguments", old=state(),
                  request=request(identity(operation=99, amount=0, payload=[]))),
             read=True, observed_state=produced)

    source_produced = source_observations["production-fresh"]["exact"]["observation"]["memory"][0]
    source_audit = decode_state(source_produced, True)["audits"][0]
    run_case(dict(name="source-authorized-different-producer-replay", old=state(), request=other_request),
             publish=True, source=True, observed_state=source_produced)
    run_case(dict(name="source-old-producer-outbox-denied", old=state(), request=other_request),
             read=True, source=True, observed_state=source_produced)
    run_case(dict(name="source-old-producer-audit-denied", old=state(), request=other_request),
             audit=source_audit, source=True, observed_state=source_produced)
    run_case(dict(name="source-original-producer-audit", old=state(), request=request()),
             audit=source_audit, source=True, observed_state=source_produced)
    run_case(dict(name="source-outbox-current-provenance-not-old-arguments", old=state(),
                  request=request(identity(operation=99, amount=0, payload=[]))),
             read=True, source=True, observed_state=source_produced)
    run_case(dict(name="source-outbox-without-operation-key-or-inbox", old=state(),
                  request=request(identity(operation=99, key=None, inbox=None, amount=0, payload=[]))),
             read=True, source=True, observed_state=source_produced)
    collector_absent = run_case(dict(name="source-collector-absent", old=state(), request=request()),
                               publish=True, source=True, collector_events=[])
    collector_present = source_observations["production-fresh"]
    for mode in collector_absent:
        absent_observation = collector_absent[mode]["observation"]
        present_observation = collector_present[mode]["observation"]
        require({k: v for k, v in absent_observation.items() if k != "events"} ==
                {k: v for k, v in present_observation.items() if k != "events"},
                "optional collector changed transaction outcome or complete packet: " + mode)

    # Real source widths: 128 UTF-8 bytes in each key/event, full operation name,
    # and maximum positive signed-i64 row IDs. No modulo, hash, or toy bound.
    for text in ("k" * 128, "é" * 64):
        key_value, event_value, outbox_value = source_code(text), source_code("i" * 128), source_code("o" * 128)
        id_value = identity(operation=source_code("transfer"), key=key_value, inbox=event_value,
                            outbox=outbox_value, source=9223372036854775806, target=9223372036854775807,
                            payload=list('{"kind":"transfer","note":"é"}'.encode("utf-8")))
        row_value = dict(name="production-source-width-" + ("ascii" if text[0] == "k" else "utf8"),
                         policy="inbox", old=state(), request=request(id_value))
        initial_observation = run_case(row_value, publish=True)
        next_state = initial_observation["after_put"]["observation"]["memory"][0]
        run_case(row_value, publish=True, suffix="_retry", observed_state=next_state)
        source_initial = run_case(row_value, publish=True, source=True)
        source_next = source_initial["after_put"]["observation"]["memory"][0]
        run_case(row_value, publish=True, source=True, suffix="_retry", observed_state=source_next)

    # Continuation state comes from native output, never a model replacement.
    # The after-put resource failure is not called a confirmed abort.
    for policy, source_name in (("keyed", "baseline-fresh"), ("inbox", "production-fresh")):
        current = observations[source_name]["after_put"]["observation"]["memory"][0]
        start_digest = digest(_compact(current).encode())
        chain = []
        for label, req in (("lost-response-replay", request()),
                           ("conflicting-immutable-payload", request(identity(payload=[65, 67]))),
                           ("revoked-before-replay", request(current=facts(active=False))),
                           ("reauthorized-replay", request())):
            row_value = dict(name=policy + "_chain_" + label, policy=policy, old=state(), request=req)
            seen = run_case(row_value, publish=True, observed_state=current)
            current = seen["exact"]["observation"]["memory"][0]
            chain.append(label)
        # Explicit external restore/fence input: preserving native account state
        # while changing generation and dropping histories cannot authorize the
        # old request. Such a restore is outside the append-only Trace theorem.
        restored = decode_state(current)
        restored.update(generation=6, keyed=[], inbox=[], outbox=[])
        restored_raw = encode_state(restored)
        run_case(dict(name=policy + "_chain_restore-fence", policy=policy, old=state(), request=request()),
                 publish=True, observed_state=restored_raw)
        report["chains"].append({"policy": policy, "initial_native_digest": start_digest,
                                 "initial_observation": "after_put resource; acknowledgement unknown",
                                 "steps": chain + ["explicit-restore-stale-generation"]})
    current = source_observations["production-fresh"]["after_put"]["observation"]["memory"][0]
    source_digest = digest(_compact(current).encode())
    source_chain = []
    for label, req in (("lost-response-replay", request()),
                       ("conflicting-immutable-payload", request(identity(payload=[65, 67]))),
                       ("revoked-before-replay", request(current=facts(active=False))),
                       ("reauthorized-replay", request())):
        seen = run_case(dict(name="source_chain_" + label, old=state(), request=req),
                        publish=True, source=True, observed_state=current)
        current = seen["exact"]["observation"]["memory"][0]
        source_chain.append(label)
    restored = decode_state(current, True)
    restored.update(generation=6, keyed=[], inbox=[], outbox=[])
    run_case(dict(name="source_chain_restore-fence", old=state(), request=request()), publish=True,
             source=True, observed_state=encode_state(restored, True))
    report["chains"].append({"policy": "source-inbox-first", "initial_native_digest": source_digest,
                             "initial_observation": "after_put resource; acknowledgement unknown",
                             "steps": source_chain + ["explicit-restore-stale-generation"]})
    report["source_declaration_combinations"] = 16
    report["source_identifier_absence"] = "real Option tags; no sentinel; key shape follows declaration"
    report["source_audit_selection"] = "only observed declarations append durable audit"
    report["source_codec_premise"] = "source adapter supplies [] payload when outbox is absent"
    report["original_transaction_cases"] = 29
    report["original_outbox_cases"] = 5
    report["completed"] = True
    checkpoint()
