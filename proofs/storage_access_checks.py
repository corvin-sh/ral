"""Independent storage-access oracle and real imported-P0/native clients.

The fixture adapter supplies canonical parsed values, a consistent clock, current
complete authority rows and a verifier observation for the exact request. No DB,
filesystem or MAC implementation executes here. Observed native proposals feed
subsequent native worlds; fixture persistence is an explicit premise, not a claim
about transactions. Four credit modes are checked for every fixture.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence
from proofs.storage_checks import _facts, _facts_wire, _boolean, _slots, _compact, _load_json, _equal

OPERATIONS = ("linkIssue", "linkOpen", "cacheGet", "cacheFetch", "cachePut", "cacheCas",
              "cacheDelete", "cacheInvalidate", "flightClaim", "flightRelease", "rate")
MAXIMUM = 2**63 - 1
OK, FRESH, STALE, MISS, LEADER, FOLLOWER, RELEASED, NOT_RELEASED = range(8)
INVALID, GENERATION, FLIGHT, CAS, EXHAUSTED, LIMITED, LINK, SIGNATURE, IDENTITY = range(100, 109)


def oracle(operation, state, request, verified, facts):
    """Ordinary integer/byte semantics, independent of the Lean combinators."""
    def row_live(row):
        return row["requester"] == row["owner"] and row["exists"] and row["policy"]
    s, t, r, u = state["fields"], state["texts"], request["fields"], request["texts"]
    if not (facts["session"] and row_live(facts["row"])
            and len(facts["history"]) <= 16 and all(facts["history"])
            and all(map(row_live, facts["sources"])) and facts["row"]["owner"] == s[:2]):
        return None
    def answer(code=OK, receipt=0, changes=None, value=None):
        result = deepcopy(state)
        for index, number in (changes or {}).items():
            result["fields"][index] = number
        if value is not None:
            result["texts"][5] = list(value)
        return [code, receipt, result]
    if t[:2] != u[:2]:
        return answer(IDENTITY)
    cache_live = s[7] == 1 and s[8] == s[4] and r[0] < s[10]
    fresh = cache_live and r[0] < s[9]
    flight_live = s[11] == 1 and s[12] == s[4] and r[0] < s[14]
    lease_valid = 1 <= r[12] <= 60
    def claim():
        if not lease_valid:
            return answer(INVALID)
        if flight_live:
            return answer(FOLLOWER, s[14])
        if s[11] != 0 and s[13] >= MAXIMUM:
            return answer(EXHAUSTED)
        if r[0] + r[12] > MAXIMUM:
            return answer(INVALID)
        token = s[13] + 1 if s[11] == 1 else 1
        return answer(LEADER, token, {11: 1, 12: s[4], 13: token, 14: r[0] + r[12]})
    if operation == "linkIssue":
        if s[6] != 1:
            return answer(LINK)
        if not 1 <= r[12] <= 3600 or r[0] + r[12] > MAXIMUM:
            return answer(INVALID)
        return answer(OK, r[0] + r[12])
    if operation == "linkOpen":
        if r[7] != s[3] or r[1] != s[4] or r[3] <= r[0] or len(u[7]) != 32:
            return answer(LINK)
        if r[2] != s[5] or s[6] != 1:
            return answer(LINK)
        if r[4:8] != s[:4] or u[:5] != t[:5] or not verified:
            return answer(SIGNATURE)
        return answer()
    if operation == "cacheGet":
        return answer(FRESH if fresh else STALE if cache_live else MISS)
    if operation == "cacheFetch":
        if not lease_valid:
            return answer(INVALID)
        return answer(FRESH) if fresh else claim()
    if operation in ("cachePut", "cacheCas"):
        if not (1 <= r[8] <= 86400 and r[9] <= 86400):
            return answer(INVALID)
        if r[1] != s[4]:
            return answer(GENERATION)
        until = r[0] + r[8] + r[9]
        if until > MAXIMUM:
            return answer(INVALID)
        if r[11] != 0 and not (flight_live and r[10] == s[13]):
            return answer(FLIGHT)
        if operation == "cacheCas" and not (cache_live and t[5] == u[6]):
            return answer(CAS)
        return answer(OK, until, {7: 1, 8: s[4], 9: r[0] + r[8], 10: until,
                                  14: s[14] if r[11] == 0 else 0}, u[5])
    if operation == "cacheDelete":
        return answer(OK, changes={7: 0}, value=[])
    if operation == "cacheInvalidate":
        if s[4] >= MAXIMUM:
            return answer(EXHAUSTED)
        return answer(OK, s[4] + 1, {4: s[4] + 1})
    if operation == "flightClaim":
        return claim()
    if operation == "flightRelease":
        if s[11] == 1 and s[12] == s[4] and s[13] == r[10]:
            return answer(RELEASED, changes={11: 0})
        return answer(NOT_RELEASED)
    if operation == "rate":
        if not (1 <= r[13] <= 1000000 and 1 <= r[12] <= 86400):
            return answer(INVALID)
        window = r[0] // r[12]
        count = s[17] if s[15] == 1 and s[16] == window else 0
        if count >= r[13]:
            return answer(LIMITED)
        return answer(OK, window, {15: 1, 16: window, 17: count + 1})
    raise ValueError(operation)


def _texts(values):
    wire = "unit"
    for value in reversed(values):
        wire = _pair(_sequence(list(map(_nat, value))), wire)
    return wire


def _state_wire(state):
    return _pair(_slots(state["fields"]), _texts(state["texts"]))


def _input_wire(row, state_wire=None):
    request = _pair(_slots(row["request"]["fields"]), _texts(row["request"]["texts"]))
    return _pair(_facts_wire(row["facts"]), _pair(
        _state_wire(row["state"]) if state_wire is None else state_wire,
        _pair(request, _boolean(row["verified"]))))


def _expected_wire(expected):
    if expected is None:
        return ["left", "unit"]
    code, receipt, state = expected
    return ["right", _pair(_nat(code), _pair(_natural(receipt), _state_wire(state)))]


def fixtures():
    now = 1800000000
    state = {"fields": [1, 2, 4, 19, 7, 3, 1, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0],
             "texts": [list(b"Assets"), list(b"invoice"), list(b"history-2026-11-26"),
                       list(range(32)), list(range(31, -1, -1)), []]}
    request = {"fields": [now, 7, 3, now + 60, 1, 2, 4, 19, 10, 20, 1, 0, 30, 2],
               "texts": deepcopy(state["texts"][:5]) + [list(b"new-cache"), [], [7] * 32]}
    rows, by_name = [], {}
    def add(name, op, *, predecessor=None, sf=None, st=None, rf=None, rt=None,
            verified=True, facts=None):
        before = deepcopy(by_name[predecessor]["expected"][2] if predecessor else state)
        req = deepcopy(request)
        for index, value in (sf or {}).items():
            before["fields"][index] = value
        for index, value in (st or {}).items():
            before["texts"][index] = list(value)
        for index, value in (rf or {}).items():
            req["fields"][index] = value
        for index, value in (rt or {}).items():
            req["texts"][index] = list(value)
        row = {"name": name, "client": op, "state": before, "request": req,
               "verified": verified, "facts": deepcopy(_facts() if facts is None else facts)}
        if predecessor:
            if sf or st:
                raise ValueError("observed-state chains cannot patch their predecessor")
            row["state_from"] = predecessor
        row["expected"] = oracle(op, before, req, verified, row["facts"])
        rows.append(row)
        by_name[name] = row
        return name
    add("issue", "linkIssue")
    add("valid_link", "linkOpen")
    for name, field, value in (("expired", 3, now), ("future_expiry", 3, now + 1),
                               ("old_generation", 1, 6), ("old_version", 2, 2),
                               ("wrong_subject", 4, 8), ("wrong_tenant", 5, 8),
                               ("old_epoch", 6, 3), ("wrong_namespace", 7, 18)):
        add("link_" + name, "linkOpen", rf={field: value})
    for index, name in enumerate(("store", "object", "history", "bearer", "capability")):
        changed = request["texts"][index][:]
        changed[-1] ^= 1
        add("link_wrong_" + name, "linkOpen", rt={index: changed})
    add("link_bad_mac", "linkOpen", verified=False)
    add("link_short_tag_before_mac", "linkOpen", rt={7: [7] * 31}, verified=False)
    add("link_long_tag_before_version", "linkOpen", rt={7: [7] * 33}, rf={2: 1})
    add("link_not_ready", "linkOpen", sf={6: 0})
    add("link_version_before_mac", "linkOpen", rf={2: 1}, verified=False)
    add("link_expiry_before_version", "linkOpen", rf={3: now, 2: 1}, verified=False)
    for seconds in (0, 3601):
        add(f"issue_seconds_{seconds}", "linkIssue", rf={12: seconds})
    add("issue_overflow", "linkIssue", rf={0: MAXIMUM, 12: 1})
    add("issue_not_ready_precedence", "linkIssue", sf={6: 0}, rf={12: 0})
    leader = add("flight_leader", "flightClaim")
    follower = add("flight_follower", "flightClaim", predecessor=leader)
    add("flight_wrong_release", "flightRelease", predecessor=follower, rf={10: 2})
    put = add("owned_cache_put", "cachePut", predecessor=follower, rf={11: 1})
    get = add("cache_fresh", "cacheGet", predecessor=put)
    add("cache_fetch_fresh", "cacheFetch", predecessor=get)
    add("cache_fetch_bad_lease_before_hit", "cacheFetch", predecessor=get, rf={12: 0})
    stale = add("cache_stale_boundary", "cacheGet", predecessor=get, rf={0: now + 10})
    miss = add("cache_expiry_boundary", "cacheGet", predecessor=stale, rf={0: now + 30})
    fetched = add("cache_fetch_reclaims", "cacheFetch", predecessor=miss, rf={0: now + 30})
    add("cache_old_owner_rejected", "cachePut", predecessor=fetched, rf={0: now + 30, 11: 1, 10: 1})
    add("cache_cas_bad_value", "cacheCas", predecessor=put, rt={6: b"wrong"})
    cas = add("cache_cas_exact", "cacheCas", predecessor=put, rt={6: b"new-cache", 5: b"replacement"})
    add("cache_cas_expired", "cacheCas", predecessor=cas, rf={0: now + 30}, rt={6: b"replacement"})
    deleted = add("cache_delete", "cacheDelete", predecessor=cas)
    add("cache_deleted_miss", "cacheGet", predecessor=deleted)
    invalidated = add("invalidate", "cacheInvalidate", predecessor=cas)
    add("invalidated_miss", "cacheGet", predecessor=invalidated)
    add("invalidated_put", "cachePut", predecessor=invalidated)
    add("invalidated_link", "linkOpen", predecessor=invalidated)
    add("flight_expiry_reclaims", "flightClaim", predecessor=leader, rf={0: now + 30})
    released = add("flight_release_after_expiry", "flightRelease", predecessor=leader, rf={0: now + 30})
    add("released_claim_resets_token", "flightClaim", predecessor=released)
    add("flight_generation_reclaims", "flightClaim", sf={11: 1, 12: 6, 13: 7, 14: now + 60})
    add("flight_token_exhausted", "flightClaim", sf={11: 1, 13: MAXIMUM})
    add("flight_live_precedes_exhausted", "flightClaim", sf={11: 1, 13: MAXIMUM, 14: now + 60})
    add("flight_overflow", "flightClaim", rf={0: MAXIMUM})
    add("flight_invalid_lease", "flightClaim", rf={12: 61})
    add("cache_ttl_zero", "cachePut", rf={8: 0, 1: 6})
    add("cache_ttl_max", "cachePut", rf={8: 86400, 9: 86400})
    add("cache_ttl_exceeded", "cachePut", rf={8: 86401})
    add("cache_stale_exceeded", "cachePut", rf={9: 86401})
    add("cache_overflow", "cachePut", rf={0: MAXIMUM - 9})
    add("cache_generation_precedes_flight", "cachePut", rf={1: 6, 11: 1})
    add("cache_flight_precedes_cas", "cacheCas", rf={11: 1}, rt={6: b"wrong"})
    add("cache_invalidate_exhausted", "cacheInvalidate", sf={4: MAXIMUM})
    rate1 = add("rate_first", "rate")
    rate2 = add("rate_last_allowed", "rate", predecessor=rate1)
    limited = add("rate_exhausted", "rate", predecessor=rate2)
    add("rate_new_window", "rate", predecessor=limited, rf={0: now + 30})
    for field, value, label in ((12, 0, "zero_window"), (12, 86401, "large_window"),
                               (13, 0, "zero_limit"), (13, 1000001, "large_limit")):
        add("rate_" + label, "rate", rf={field: value})
    for n, d in ((0, 1), (1, 1), (1, 2), (31, 7), (32, 7), (33, 7),
                 (MAXIMUM, 86400), (MAXIMUM, 1), (2**53 + 1, 59)):
        add(f"rate_division_{n}_{d}", "rate", rf={0: n, 12: d, 13: 1000000})
    for name, patch in (("revoked_session", lambda f: f.update(session=False)),
                        ("revoked_ancestor", lambda f: f["history"].append(False)),
                        ("too_deep_ancestry", lambda f: f.update(history=[True] * 17)),
                        ("missing_source", lambda f: f["sources"][0].update(exists=False)),
                        ("stale_authority_binding", lambda f: (f["row"].update(requester=[3, 2], owner=[3, 2])))):
        facts = _facts()
        patch(facts)
        add(name, "linkOpen", facts=facts, rf={3: now}, verified=False)
    for op in OPERATIONS:
        facts = _facts()
        facts["session"] = False
        add("denied_" + op, op, facts=facts)
    return rows


def check_storage_access(root, output, lean, environment, manifest, execute, require):
    """Parent owns environment, compilation orchestration and command evidence."""
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "storage_access"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
              "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
              "passed_case_count": 0, "completed": False,
              "scope": "finite imported storage access P0/native execution with independent Python oracle",
              "cost_units": "exact P0 steps and cumulative logical cells, not native resources",
              "remaining_premises": [
                  "Canonical parser supplies nonnegative i64 numeric fields, octets, full store/key and issuer digests; namespace encoding is injective.",
                  "Fresh current authority, issuer epoch/bearer/capability, complete ancestry/provenance; omitted sources cannot be detected from Facts alone.",
                  "Verifier observation authenticates this exact full structured request and literal read action; MAC, key custody and message serialization are external.",
                  "Clock observations are a consistent snapshot. Runtime cache_get samples wall time twice; a faithful snapshot adapter is a premise.",
                  "Atomic writer/CAS transaction persists precisely a successful proposal; failed rate decisions roll back. No SQLite/filesystem refinement.",
                  "linkIssue prepares expiry/binding, not cryptographic signature bytes. linkOpen proves admission only, not the subsequent file read.",
                  "cacheFetch returns leader/follower plus full state; fresh/stale/miss can be derived from that state and timestamp, not a transport response refinement.",
                  "Conditional Lean/C reference compiler/native renderer/Rust runtime boundary; finite agreement is not universal native refinement."],
              "cases": [{"name": row["name"] + "_" + mode, "fixture": row["name"],
                         "client": row["client"], "mode": mode, "status": "pending"}
                        for row in rows for mode in BUDGET_MODES]}
    manifest["storage_access_clients"] = report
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
        require(receipt["returncode"] == 0, "storage access command failed: " + name)
        return receipt
    def json_command(name, argv):
        command(name, argv)
        result = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(result, dict), "storage access omitted JSON object: " + name)
        return result
    def perform():
        for relative in ("proofs/storage_access_checks.py", "proofs/storage_checks.py",
                         "proofs/value_checks.py", "proofs/reference_build.py",
                         "proofs/lean-toolchain", "bootstrap_support/evidence.py"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.StorageAccessRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            relative = "proofs/" + module.replace(".", "/") + ".lean"
            data = freeze(relative)
            compiled = output / (module.replace(".", "/") + ".lean")
            require(compiled.is_file() and compiled.read_bytes() == data,
                    "storage access compiled source mismatch: " + module)
            for line in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in line.split() if name.startswith("Ral.") or name == "Storage")
        from proofs.reference_build import compile_reference
        report["reference_build"] = compile_reference(
            root, output, lean, "Ral.StorageAccessRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch = {}, [], []
        for client in OPERATIONS:
            emitted = json_command("storage_access_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "storage access renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs"))
            report["programs"].append({"client": client, "source_bytes": len(emitted["program"].encode())})
            modules.append((client, client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, '
                            f'include_str!("{client}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "storage_access")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("storage_access_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline",
                "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "storage access native executable missing")
        artifact(binary)
        observed = {}
        for index, row in enumerate(rows):
            name, client = row["name"], row["client"]
            report["active_fixture"] = name
            state_wire = _state_wire(row["state"])
            if "state_from" in row:
                predecessor = row["state_from"]
                require(predecessor in observed and _equal(observed[predecessor], state_wire),
                        "storage access observed chain mismatch: " + name)
                state_wire = observed[predecessor]
            value, expected = _input_wire(row, state_wire), _expected_wire(row["expected"])
            schema = schemas[client]
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            compact_save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            cost = json_command("storage_access_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "storage access costs invalid: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            for mode_index, (mode, sb, cb) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                case.update(status="running", steps=sb, cells=cb, exact_steps=steps,
                            exact_cells=cells, world=str(path.relative_to(output)))
                report["active_case"] = case["name"]
                checkpoint()
                arguments = [client, str(path), str(sb), str(cb)]
                native_name, model_name = "storage_access_native_" + case["name"], "storage_access_model_" + case["name"]
                native = json_command(native_name, [str(binary)] + arguments)
                model = json_command(model_name, runner + arguments)
                case["native_stdout"] = str((output / "commands" / native_name / "stdout").relative_to(output))
                case["reference_stdout"] = str((output / "commands" / model_name / "stdout").relative_to(output))
                require(_equal(native, model), "storage access native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(native.get("status") == "executed", "storage access not executed: " + case["name"])
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "storage access changed world: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, {"kind": "success", "type": schema["result"],
                            "value": expected, "memory": [value], "events": events}),
                            "storage access independent oracle mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) == (sb - steps, cb - cells),
                            "storage access credit mismatch: " + case["name"])
                    if row["expected"] is not None:
                        case["decision"] = row["expected"][0]
                        if mode == "exact":
                            observed[name] = observation["value"][1][2][2]
                else:
                    resource = "steps" if mode == "short_steps" else "cells"
                    require(observation["kind"] == "resource" and observation["resource"] == resource,
                            "storage access budget boundary: " + case["name"])
                    case["resource"] = resource
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        report.pop("active_command", None)
        report.pop("active_fixture", None)
    checkpoint()
    try:
        compact_save(directory / "fixtures.json", rows)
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
