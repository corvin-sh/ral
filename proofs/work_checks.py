"""Finite imported work preparation evidence; no SQLite/effect-success claim.

Expected snapshots below are manual witnesses independent of the Lean interpreter.
Production lease and signed-machine limits are deliberately not scaled down: a cost
query that cannot traverse those guards is failed evidence, not a skipped success.
"""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.domain_checks import _facts, _list, _nat, _pair, _row
from proofs.value_checks import _natural


MACHINE_MAX = 9223372036854775807
MAX_DURATION = 86400000
OPERATIONS = ("claim", "renew", "ack", "nack", "checkpoint", "cancel", "stop", "finish")
BUDGET_MODES = ("exact", "spare", "short_steps", "short_cells")
SNAPSHOT_FIELDS = ("tenant", "subject", "name", "key", "target", "ordinal", "payload",
                   "version", "generation", "kind", "status", "token", "expires", "attempts",
                   "maxAttempts", "due", "checkpoint", "origin", "cycle", "period", "id")
REQUEST_FIELDS = ("tenant", "subject", "history", "currentHistory", "version", "token",
                  "now", "leaseBase", "duration", "delay", "checkpoint", "finalNow")


def snapshot(**changes):
    return dict(tenant=1, subject=2, name=3, key=4, target=5, ordinal=2, payload=6,
                version=1, generation=1, kind=0, status=1, token=4, expires=20,
                attempts=1, maxAttempts=3, due=7, checkpoint=8, origin=8,
                cycle=0, period=0, id=9) | changes


def request(**changes):
    return dict(tenant=1, subject=2, history=1, currentHistory=1, version=1, token=4,
                now=10, leaseBase=10, duration=10, delay=2, checkpoint=9, finalNow=11) | changes


def _record(fields, values):
    encoded = [_natural(values[field]) for field in fields]
    result = encoded[-1]
    for value in reversed(encoded[:-1]):
        result = _pair(value, result)
    return result


def _snapshot(state):
    return _record(SNAPSHOT_FIELDS, state)


def _decode_natural(value):
    """Decode the canonical binary spine without a fixed-width cutoff."""
    if value == ["left", "unit"]:
        return 0
    if not isinstance(value, list) or len(value) != 2 or value[0] != "right":
        raise ValueError("malformed observed work binary natural")
    value = value[1]
    result, place = 0, 1
    while True:
        if not isinstance(value, list) or len(value) != 2 or value[0] != "roll":
            raise ValueError("malformed observed work positive spine")
        branch = value[1]
        if branch == ["left", "unit"]:
            return result + place
        if not isinstance(branch, list) or len(branch) != 2 or branch[0] != "right":
            raise ValueError("malformed observed work positive branch")
        pair = branch[1]
        if not isinstance(pair, list) or len(pair) != 3 or pair[0] != "pair":
            raise ValueError("malformed observed work positive bit")
        digit, value = pair[1:]
        if digit == ["left", "unit"]:
            result += place
        elif digit != ["right", "unit"]:
            raise ValueError("malformed observed work binary digit")
        place <<= 1


def _decode_snapshot(value):
    """Decode observed native state for the next call, not the expected fixture."""
    result = {}
    for field in SNAPSHOT_FIELDS[:-1]:
        if not isinstance(value, list) or len(value) != 3 or value[0] != "pair":
            raise ValueError("malformed observed work snapshot pair")
        number, value = value[1:]
        result[field] = _decode_natural(number)
    result[SNAPSHOT_FIELDS[-1]] = _decode_natural(value)
    return result


def _input(state, req, rows=(), facts=None):
    return _pair(_facts() if facts is None else facts,
                 _pair(_snapshot(state), _pair(_record(REQUEST_FIELDS, req),
                                              _list([_snapshot(row) for row in rows]))))


def _prepared(state, source=None):
    intent = ["left", "unit"] if source is None else ["right", _snapshot(source)]
    return ["right", ["right", _pair(_snapshot(state), intent)]]


def _rejected(state, reason):
    return ["right", ["left", _pair(_nat(reason), _snapshot(state))]]


def fixtures():
    """Manual expected results for all supported preparation operations."""
    cases = []
    def add(name, op, state, req, expected, rows=(), facts=None):
        cases.append({"name": name, "client": op, "value": _input(state, req, rows, facts),
                      "expected": expected, "snapshot": state, "request": req,
                      "queue_scope": list(rows)})
    def accept(name, op, state, req=None, changes=None, effect=False, rows=()):
        add(name, op, state, request() if req is None else req,
            _prepared(state | (changes or {}), state if effect else None), rows)
    def reject(name, op, state, reason, req=None, rows=()):
        add(name, op, state, request() if req is None else req, _rejected(state, reason), rows)

    ready = snapshot(status=0, token=0, expires=0, attempts=0)
    leased = snapshot()
    job = snapshot(kind=1)
    pending = job | {"status": 4}
    # Ordinary positive claim traverses the REAL duration and machineMax guards.
    for kind, family in ((0, "queue"), (1, "job")):
        state = ready | {"kind": kind}
        accept(family+"-claim-current", "claim", state,
               changes={"status": 1, "token": 1, "attempts": 1, "expires": 20})
        accept(family+"-claim-max-duration", "claim", state, request(duration=MAX_DURATION),
               {"status": 1, "token": 1, "attempts": 1, "expires": 10+MAX_DURATION})
        accept(family+"-claim-deadline-machine-max", "claim", state,
               request(leaseBase=MACHINE_MAX-MAX_DURATION, duration=MAX_DURATION),
               {"status": 1, "token": 1, "attempts": 1, "expires": MACHINE_MAX})
        for label, req in (("zero-duration", request(duration=0)),
                           ("duration-over-day", request(duration=MAX_DURATION+1)),
                           ("deadline-overflow", request(leaseBase=MACHINE_MAX, duration=1))):
            reject(family+"-claim-"+label, "claim", state, 4, req)
        reject(family+"-claim-future-due", "claim", state | {"due": 11}, 1)
        reject(family+"-claim-live-lease", "claim", leased | {"kind": kind}, 1)
        for expires in (9, 10):
            expired = leased | {"kind": kind, "expires": expires}
            accept(family+f"-reclaim-expiry-{expires}", "claim", expired,
                   changes={"token": 5, "attempts": 2, "expires": 20})
        for status in (2, 3, 5):
            reject(family+f"-claim-terminal-{status}", "claim", state | {"status": status}, 1)
        accept(family+"-claim-attempts-exhausted", "claim", state | {"attempts": 3},
               changes={"status": 3, "expires": 0})
        accept(family+"-claim-over-attempts-dead", "claim", state | {"attempts": 4},
               changes={"status": 3, "expires": 0})
        reject(family+"-claim-token-exhausted", "claim", state | {"token": MACHINE_MAX}, 5)
        accept(family+"-claim-last-token", "claim", state | {"token": MACHINE_MAX-1},
               changes={"status": 1, "token": MACHINE_MAX, "attempts": 1, "expires": 20})
        accept(family+"-claim-last-attempt", "claim",
               state | {"attempts": MACHINE_MAX-1, "maxAttempts": MACHINE_MAX},
               changes={"status": 1, "token": 1, "attempts": MACHINE_MAX, "expires": 20})
        accept(family+"-claim-machine-attempts-dead", "claim",
               state | {"attempts": MACHINE_MAX, "maxAttempts": MACHINE_MAX},
               changes={"status": 3, "expires": 0})
        for maximum in (0, MACHINE_MAX+1):
            reject(family+f"-claim-invalid-max-attempts-{maximum}", "claim",
                   state | {"maxAttempts": maximum}, 4)
    reject("queue-message-version", "claim", ready, 7, request(version=2))
    reject("claim-invalid-kind", "claim", ready | {"kind": 2}, 3)
    accept("job-cancel-requested-expired-cleanup", "claim", pending | {"expires": 10, "due": 99},
           changes={"status": 5, "expires": 0})
    reject("job-cancel-requested-live-not-reclaimable", "claim", pending | {"due": 99}, 1)

    # Complete creator/name/key scope: any earlier ready/leased row blocks even
    # if not due, targeting another object, or not at the front of the input list.
    earlier = ready | {"ordinal": 1, "id": 10, "due": 999, "target": 11}
    for status in (0, 1):
        blocker = earlier | {"status": status}
        reject(f"ordering-earlier-{status}", "claim", ready, 6, rows=[blocker])
        reject(f"ordering-blocker-at-end-{status}", "claim", ready, 6,
               rows=[earlier | {"key": 99}, ready, blocker])
    for field in ("tenant", "subject", "name", "key"):
        accept("ordering-independent-"+field, "claim", ready,
               changes={"status": 1, "token": 1, "attempts": 1, "expires": 20},
               rows=[earlier | {field: 99}])
    for status in (2, 3, 4, 5, 6):
        accept(f"ordering-nonblocking-status-{status}", "claim", ready,
               changes={"status": 1, "token": 1, "attempts": 1, "expires": 20},
               rows=[earlier | {"status": status}])
    for ordinal in (2, 3):
        accept(f"ordering-not-earlier-{ordinal}", "claim", ready,
               changes={"status": 1, "token": 1, "attempts": 1, "expires": 20},
               rows=[earlier | {"ordinal": ordinal}])

    for state, family in ((leased, "queue"), (job, "job")):
        for label, duration, expiry in (("does-not-shorten", 1, 20), ("equal", 10, 20),
                                         ("extends", 15, 25), ("production-day", MAX_DURATION, 10+MAX_DURATION)):
            accept(family+"-renew-"+label, "renew", state, request(duration=duration), {"expires": expiry})
        accept(family+"-renew-machine-max", "renew", state,
               request(leaseBase=MACHINE_MAX-1, duration=1), {"expires": MACHINE_MAX})
        for label, req in (("zero", request(duration=0)), ("over-day", request(duration=MAX_DURATION+1)),
                           ("overflow", request(leaseBase=MACHINE_MAX, duration=1))):
            reject(family+"-renew-"+label, "renew", state, 4, req)
    accept("queue-ack-intent-source", "ack", leased, changes={"status": 2, "expires": 0}, effect=True)
    reject("queue-repeat-ack-stale-claim", "ack", leased | {"status": 2, "expires": 0}, 1)
    for op, state in (("ack", leased), ("finish", job)):
        reject(op+"-final-expiry", op, state, 1, request(finalNow=20))
        accept(op+"-last-final-tick", op, state, request(finalNow=19),
               {"status": 2, "expires": 0} | ({"attempts": 0} if op == "finish" else {}), True)
    accept("queue-nack-retry", "nack", leased, changes={"status": 0, "expires": 0, "due": 12})
    accept("queue-nack-deadletter", "nack", leased | {"attempts": 3},
           changes={"status": 3, "expires": 0, "due": 12})
    accept("queue-nack-zero-delay", "nack", leased, request(delay=0),
           {"status": 0, "expires": 0, "due": 10})
    accept("queue-nack-machine-max-due", "nack", leased, request(delay=MACHINE_MAX-10),
           {"status": 0, "expires": 0, "due": MACHINE_MAX})
    reject("queue-nack-due-overflow", "nack", leased, 4, request(delay=MACHINE_MAX-9))
    for op in ("renew", "ack", "nack"):
        reject("queue-"+op+"-version-stale-claim", op, leased, 1, request(version=2))
    for op, state in (("renew", leased), ("ack", leased), ("nack", leased),
                      ("renew", job), ("checkpoint", job), ("stop", pending), ("finish", job)):
        family = "queue" if state["kind"] == 0 else "job"
        reject(family+"-"+op+"-stale-token", op, state, 1, request(token=3))
        reject(family+"-"+op+"-at-expiry", op, state, 1, request(now=20))

    accept("job-checkpoint-update", "checkpoint", job, changes={"checkpoint": 9})
    accept("job-checkpoint-idempotent", "checkpoint", job | {"checkpoint": 9}, changes={"checkpoint": 9})
    accept("job-cancel-ready", "cancel", ready | {"kind": 1}, changes={"status": 5})
    accept("job-cancel-leased", "cancel", job, changes={"status": 4})
    accept("job-cancel-idempotent", "cancel", pending)
    accept("job-stop-requested", "stop", pending, changes={"status": 5, "expires": 0})
    reject("job-stop-without-cancellation", "stop", job, 3)
    for op in ("renew", "checkpoint", "finish", "stop"):
        reject(op+"-cancelled-is-stale-claim", op, job | {"status": 5}, 1)
        reject(op+"-cancel-requested-stale-token-first", op, pending, 1, request(token=3))
        reject(op+"-cancel-requested-expiry-first", op, pending, 1, request(now=20))
        if op != "stop":
            reject(op+"-cancel-requested-live-invalid-state", op, pending, 3)
    for op in ("checkpoint", "finish", "stop"):
        reject(op+"-compensating-live-invalid-state", op, job | {"status": 6}, 3)
    accept("job-compensating-heartbeat", "renew", job | {"status": 6}, request(duration=15), {"expires": 25})
    reject("job-cancel-terminal", "cancel", job | {"status": 5}, 3)
    accept("job-finish-single-intent-source", "finish", job,
           changes={"status": 2, "expires": 0, "attempts": 0}, effect=True)
    periodic = job | {"period": 5, "cycle": 2, "checkpoint": 9, "attempts": 2}
    reset = {"status": 0, "expires": 0, "attempts": 0, "due": 12, "cycle": 3, "checkpoint": 8}
    accept("job-periodic-reset-origin-due-cycle", "finish", periodic, changes=reset, effect=True)
    accept("job-periodic-due-not-now", "finish", periodic | {"due": 1},
           changes=reset | {"due": 6}, effect=True)
    accept("job-periodic-last-due", "finish", periodic | {"due": MACHINE_MAX-5},
           changes=reset | {"due": MACHINE_MAX}, effect=True)
    accept("job-periodic-last-cycle", "finish", periodic | {"cycle": MACHINE_MAX-1},
           changes=reset | {"cycle": MACHINE_MAX}, effect=True)
    reject("job-periodic-due-overflow", "finish", periodic | {"due": MACHINE_MAX-4}, 5)
    reject("job-periodic-cycle-overflow", "finish", periodic | {"cycle": MACHINE_MAX}, 5)
    reject("job-periodic-retry-consumed", "finish", periodic | reset, 1)

    # Current authority must hide stale claims/history and immutable source data.
    for op in OPERATIONS:
        state = ready if op == "claim" else (leased if op in ("ack", "nack") else job)
        req = request()
        for field in ("tenant", "subject"):
            add(op+"-wrong-creator-"+field, op, state, req | {field: 99}, ["left", "unit"])
        for field in ("history", "currentHistory"):
            reject(op+"-stale-"+field, op, state, 2, req | {field: 2})
        for label, facts in (("revoked-session", _facts(session=False)),
                             ("revoked-target", _facts(row=_row(policy=False))),
                             ("missing-target", _facts(row=_row(exists=False))),
                             ("revoked-source", _facts(sources=[_row(), _row(policy=False)]))):
            add(op+"-"+label+"-before-data", op, state,
                req | {"history": 99, "token": 99, "duration": 0}, ["left", "unit"], facts=facts)
        hidden = state | {"payload": MACHINE_MAX, "checkpoint": MACHINE_MAX, "status": 99}
        add(op+"-denial-nondisclosure", op, hidden, req, ["left", "unit"], facts=_facts(session=False))
    return cases


def check_work(root, output, lean, environment, manifest, execute, require):
    """Same caller/executor contract as check_domains and check_values."""
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "work"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "completed": False, "sequences": [],
              "scope": "finite pure single-candidate queue/job preparation via actual Module imports; "
                       "complete queue-scope fixtures, not DB candidate enumeration, compensation "
                       "initiation/finalization, SQLite atomicity, clocks, authentication, effect execution, "
                       "inbox/audit durability, fairness, or universal native refinement",
              "intent_scope": "optional source Snapshot is an effect/receipt/audit intent, never a commit receipt",
              "cost_units": "exact CEK steps and cumulative logical cells, not physical allocation/time",
              "native_refinement": "conditional Rust/BigUint/Arc/JSON/toolchain boundary",
              "production_limits": {"duration_ms": MAX_DURATION, "machine_max": MACHINE_MAX}}
    manifest["work_clients"] = report

    def checkpoint():
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data

    rows = fixtures()
    report["fixture_count"] = len(rows)
    report["planned_fixture_case_count"] = len(rows) * len(BUDGET_MODES)
    report["planned_sequence_steps"] = ["claim", "renew", "checkpoint", "checkpoint-repeat",
                                         "finish", "finish-retry", "old-token-retry"]
    save(directory / "fixtures.json", rows)
    artifact(directory / "fixtures.json")
    checkpoint()
    for relative in ("proofs/work_checks.py", "proofs/domain_checks.py", "proofs/value_checks.py",
                     "bootstrap_support/evidence.py", "runtime/src/work.rs"):
        freeze(relative)
    freeze("proofs/native_build.py")
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    pending, seen = ["Ral.WorkRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/"+module.replace(".", "/")+".lean")
        source = output / (module.replace(".", "/")+".lean")
        checkpoint()
        require(source.is_file() and source.read_bytes() == data,
                "work compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        report["active_command"] = {"name": name, "argv": [str(arg) for arg in argv], "timeout": timeout}
        checkpoint()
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
        require(receipt["returncode"] == 0, "work command failed: "+name)
        report.pop("active_command", None)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "work command omitted object: "+name)
        return value

    runner = [lean, "--run", str(output / "Ral/WorkRun.lean")]
    schemas, modules, dispatch, lengths = {}, [], [], []
    for client in OPERATIONS:
        emitted = json_command("work_emit_"+client, runner+["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "work renderer rejected "+client)
        schemas[client] = emitted["schema"]
        (corpus / (client+".rs")).write_text(emitted["program"])
        save(corpus / (client+".json"), emitted["schema"])
        artifact(corpus / (client+".rs"))
        artifact(corpus / (client+".json"))
        lengths.append(len(emitted["program"]))
        report["programs"].append({"client": client, "source_bytes": (corpus / (client+".rs")).stat().st_size})
        modules.append((client, client + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    modules = stage_native_modules(
        corpus, modules, command, require, artifact, "work",
        recursion_limit=max(lengths) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "'+str(max(lengths)+256)+'"]\nuse ral_native_runtime as rt;\n'+
        '\n'.join(modules)+'\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n'+
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n'+
        '\n'.join(dispatch)+'\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    command("work_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    require(binary.is_file(), "work native executable missing")
    artifact(binary)

    def exercise(row, index):
        client, name, value = row["client"], row["name"], row["value"]
        schema = schemas[client]
        path = directory / "worlds" / (name+".json")
        path.parent.mkdir(exist_ok=True)
        events = ["unit"] * (1 + index % 3)
        save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
        artifact(path)
        report["active_fixture"] = {"name": name, "client": client, "world": str(path.relative_to(output)),
                                    "expected": row["expected"]}
        checkpoint()
        # No small-policy fallback: an impractical Nat-fold leaves this command,
        # partial stdout/stderr and fixture recorded, and fails the acceptance run.
        cost = json_command("work_cost_"+name, runner+["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                "work invalid positive costs: "+name)
        report["active_fixture"]["exact_cost"] = cost
        checkpoint()
        budgets = (("exact", steps, cells), ("spare", steps+17, cells+19),
                   ("short_steps", steps-1, cells), ("short_cells", steps, cells-1))
        budget_path = directory / "worlds" / (name+"-budgets.json")
        save(budget_path, [[step_budget, cell_budget] for _, step_budget, cell_budget in budgets])
        artifact(budget_path)
        reference_name = "work_models_"+name
        reference = json_command(reference_name,
                                 runner+["--batch", client, str(path), str(budget_path)])
        models = reference.get("observations")
        require(isinstance(models, list) and len(models) == len(budgets),
                "work reference batch omitted budget observations: "+name)
        observed = None
        for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
            label = name+"_"+mode
            arguments = [client, str(path), str(supplied_steps), str(supplied_cells)]
            native = json_command("work_native_"+label, [str(binary)]+arguments)
            model = models[mode_index]
            report["cases"].append({"name": label, "steps": supplied_steps, "cells": supplied_cells,
                                    "exact_cost": cost,
                                    "native_stdout": str((output / "commands" /
                                        ("work_native_"+label) / "stdout").relative_to(output)),
                                    "reference_stdout": str((output / "commands" /
                                        reference_name / "stdout").relative_to(output)),
                                    "reference_index": mode_index})
            checkpoint()
            require(native == model, "work native/reference mismatch: "+label)
            observation = native["observation"]
            require(observation["memory"] == [value] and observation["events"] == events,
                    "pure work client changed world: "+label)
            require(native.get("status") == "executed", "work execution status mismatch: "+label)
            if mode in ("exact", "spare"):
                require(observation == {"kind": "success", "type": schema["result"], "value": row["expected"],
                        "memory": [value], "events": events}, "work independent result mismatch: "+label)
                require((native["steps_left"], native["cells_left"]) ==
                        (supplied_steps-steps, supplied_cells-cells), "work exact credit mismatch: "+label)
                if mode == "exact":
                    observed = observation["value"]
            else:
                require(observation["kind"] == "resource" and observation["resource"] ==
                        ("steps" if mode == "short_steps" else "cells"), "work budget boundary: "+label)
        report.pop("active_fixture", None)
        checkpoint()
        return observed

    for index, row in enumerate(rows):
        exercise(row, index)

    # Each next state below is decoded from the native exact-budget result. The
    # harness supplying a prepared snapshot models an adapter handoff, NOT a DB
    # commit or successful effect. Independent expected changes remain manual.
    state = snapshot(kind=1, status=0, token=0, expires=0, attempts=0)
    sequence = {"name": "observed-job-claim-renew-checkpoint-finish", "steps": [],
                "adapter_assumption": "feed prepared snapshot forward; no external commit/effect is exercised"}
    report["sequences"].append(sequence)
    for index, (label, op, req_changes, changes, effect, reason) in enumerate((
            ("claim", "claim", {}, {"status": 1, "token": 1, "expires": 20, "attempts": 1}, False, None),
            ("renew", "renew", {"duration": 15}, {"expires": 25}, False, None),
            ("checkpoint", "checkpoint", {}, {"checkpoint": 9}, False, None),
            ("checkpoint-repeat", "checkpoint", {}, {}, False, None),
            ("finish", "finish", {}, {"status": 2, "expires": 0, "attempts": 0}, True, None),
            ("finish-retry", "finish", {}, {}, False, 1),
            ("old-token-retry", "renew", {"token": 0}, {}, False, 1))):
        req = request(token=state["token"]) | req_changes
        expected = _rejected(state, reason) if reason is not None else _prepared(
            state | changes, state if effect else None)
        row = {"name": "sequence-"+label, "client": op, "value": _input(state, req), "expected": expected}
        save(directory / ("sequence-"+label+".json"), row)
        artifact(directory / ("sequence-"+label+".json"))
        observed = exercise(row, len(rows)+index)
        before = state
        state = _decode_snapshot(observed[1][1][1] if reason is None else observed[1][1][2])
        sequence["steps"].append({"name": label, "input_snapshot": before, "request": req,
                                  "observed_snapshot": state, "observed_outcome": observed})
        checkpoint()
    sequence["completed"] = True
    report["completed"] = True
    checkpoint()
