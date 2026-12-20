"""Complete-poststate P0 constraints for the original two constrained schemas.

The oracle uses Python scalar tuples/sets, never the Lean checker as its expected
result. SQLite decoding, a complete locked snapshot, and atomic publication are
explicit premises. These are not SQL-parser, authorization or engine-fault tests.
"""
from __future__ import annotations

from copy import deepcopy
from functools import lru_cache
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence
from proofs.storage_checks import _compact, _load_json, _equal
from proofs.reference_build import compile_reference
from proofs.retention_checks import _signed, _tuple, _decode_number
from proofs import evolution_checks as evolution_wire

CLIENTS = ("swap", "protected", "inventory", "migration", "retention", "checked_retention",
           "plain_swap", "sequential", "evolve_accounts", "evolve_reservations")
SCHEMA = ("Accounts{owner_id:Int[0,1000000];tenant_id:Int[0,1000000];available:Int[0,1000000];"
          "expires_at:Int[0,4102444800];legal_hold:Bool;owned_by:owner_id;tenant_by:tenant_id;"
          "version:2;unique:(tenant_id,expires_at);retention:expires_at,legal_hold}")


def row(table, id, *fields):
    return {"table": table, "id": id, "fields": list(fields) + [0] * (5 - len(fields))}


def physical(r):
    return r["table"], r["id"]


def valid(kind, r):
    t, i, f = r["table"], r["id"], r["fields"]
    if t not in (0, 1) or not 0 <= i <= 9223372036854775807 or len(f) != 5:
        return False
    if kind == "inventory":
        return (t == 0 and 0 <= f[0] <= 10 and 0 <= f[1] <= 10
                and 0 <= f[2] <= 1000 and f[3:] == [0, 0] and f[0] + f[1] == 10)
    if kind == "swap":
        return ((1 <= f[0] <= 3 and f[1:] == [0] * 4) if t == 0 else
                (0 <= f[0] <= 10 and 1 <= f[1] <= 3 and f[2:] == [0] * 3))
    limits = [1000000, 1000000, 1000000, 4102444800, 1] if t == 0 else [1000000] * 4 + [0]
    return all(0 <= value <= limit for value, limit in zip(f, limits))


def unique(kind, rows):
    """All declared complete tuples, in declaration order (including implicit id)."""
    if kind == "inventory":
        return True
    specs = [(0, lambda r: (r["fields"][0],)), (0, lambda r: (r["id"], r["fields"][0]))] if kind == "swap" else [
        (0, lambda r: (r["fields"][1], r["fields"][3])),
        (1, lambda r: (r["fields"][0], r["fields"][2]))]
    for table, key in specs:
        keys = [key(r) for r in rows if r["table"] == table]
        if len(set(keys)) != len(keys):
            return False
    return True


def foreign(kind, rows):
    if kind == "inventory":
        return True
    if kind == "swap":
        targets = {(r["id"], r["fields"][0]) for r in rows if r["table"] == 0}
        return all(tuple(r["fields"][:2]) in targets for r in rows if r["table"] == 1)
    targets = {r["id"] for r in rows if r["table"] == 0}
    return all(r["fields"][2] in targets for r in rows if r["table"] == 1)


def validate(kind, old, final, participants=(), defer_foreign=False):
    ids = [physical(r) for r in participants]
    if len(set(ids)) != len(ids):
        return 1
    ids = [physical(r) for r in final]
    if len(set(ids)) != len(ids):
        return 2
    # Participant-first row order, owner then tenant then validate_row, as multi.rs.
    for r in final:
        previous = [p for p in old if physical(p) == physical(r)]
        if kind == "protected":
            if any(p["fields"][0] != r["fields"][0] for p in previous):
                return 3
            if any(p["fields"][1] != r["fields"][1] for p in previous):
                return 4
        if kind == "inventory" and any(p["fields"][2] != r["fields"][2] for p in previous):
            return 3
        if not valid(kind, r):
            return 5
    if not unique(kind, final):
        return 6
    if not defer_foreign and not foreign(kind, final):
        return 7
    return 0


def retention_data(rows, now=500):
    entries = []
    for r in rows:
        if r["table"] == 0:
            e = {"id": r["id"], "expiry": r["fields"][3], "hold": r["fields"][4], "row": deepcopy(r)}
            entries.append({"source": e, "reread": deepcopy(e)})
    return {"old": deepcopy(rows), "clock": now, "schema": SCHEMA,
            "history": [0], "presented": [0], "tombstones": [], "entries": entries}


def selected(data):
    if data["clock"] < 0 or data["schema"] != SCHEMA or data["history"] != data["presented"]:
        return None
    entries = sorted((e for e in data["entries"] if e["source"]["expiry"] <= data["clock"]
                      and e["source"]["hold"] == 0), key=lambda e: e["source"]["id"])[:128]
    for e in entries:
        s, r = e["source"], e["reread"]
        rr = r["row"]
        if (rr["table"] != 0 or not valid("protected", rr) or r["id"] != rr["id"]
                or r["expiry"] != rr["fields"][3] or r["hold"] != rr["fields"][4]
                or r["expiry"] > data["clock"] or r["hold"] != 0
                or s["id"] != r["id"] or s["id"] in data["tombstones"]):
            return None
    return [e["source"]["id"] for e in entries]


def oracle(client, data):
    if client.startswith("evolve_"):
        return evolution_oracle(client, data)
    old = deepcopy(data["old"])
    if client == "migration":
        final, participants, kind = old, [], "protected"
    elif client in ("retention", "checked_retention"):
        ids = data["ids"] if client == "retention" else selected(data)
        if ids is None:
            return {"state": old, "error": 8}
        final = [r for r in old if not (r["table"] == 0 and r["id"] in ids)]
        participants, kind = [], "protected"
    elif client == "plain_swap":
        if physical(old[0]) != physical(old[1]) and (
                old[0]["table"] != 0 or old[1]["table"] != 0
                or old[0]["fields"][0] == old[1]["fields"][0]):
            return {"state": old, "error": 8}
        final = deepcopy(old)
        final[0]["fields"][0], final[1]["fields"][0] = old[1]["fields"][0], old[0]["fields"][0]
        participants, kind = old[:2], "swap"
    elif client == "sequential":
        first = validate("swap", old, data["first"], defer_foreign=True)
        error = first or validate("swap", data["first"], data["final"])
        return {"state": old if error else deepcopy(data["final"]), "error": error}
    else:
        final, participants, kind = data["final"], data["participants"], client
    error = validate(kind, old, final, participants)
    return {"state": old if error else deepcopy(final), "error": error}


def row_wire(r):
    return _tuple([_nat(r["table"]), _natural(r["id"]), _tuple(list(map(_signed, r["fields"])) )])


def rows_wire(rows):
    return _sequence(list(map(row_wire, rows)))


def entry_wire(e):
    def value(r):
        return _tuple([_natural(r["id"]), _natural(r["expiry"]), _natural(r["hold"]), row_wire(r["row"])])
    return _pair(value(e["source"]), value(e["reread"]))


def input_wire(client, data):
    if client.startswith("evolve_"):
        return evolution_input_wire(data)
    old = rows_wire(data["old"])
    if client == "migration":
        return old
    if client == "retention":
        return _pair(old, _sequence(list(map(_natural, data["ids"]))))
    if client == "checked_retention":
        ident = lambda xs: _sequence(list(map(_nat, xs)))
        request = _tuple([_signed(data["clock"]), ident(list(map(ord, data["schema"]))),
                          ident(data["history"]), ident(data["presented"]), ident([]) if not data["tombstones"] else
                          _sequence(list(map(_natural, data["tombstones"]))),
                          _sequence(list(map(entry_wire, data["entries"])) )])
        return _pair(old, request)
    if client == "plain_swap":
        return _tuple([row_wire(data["old"][0]), row_wire(data["old"][1]), rows_wire(data["old"][2:])])
    if client == "sequential":
        return _tuple([old, rows_wire(data["first"]), rows_wire(data["final"])])
    return _tuple([old, rows_wire(data["final"]), rows_wire(data["participants"])])


def output_wire(result, client=None):
    if client and client.startswith("evolve_"):
        return evolution_result_wire(result)
    return _pair(rows_wire(result["state"]), _nat(result["error"]))


def decode_rows(value):
    rows = []
    while value != ["roll", ["left", "unit"]]:
        r, value = value[1][1][1:]
        tag, rest = r[1:]
        id, payload = rest[1:]
        fields = []
        for _ in range(4):
            signed, payload = payload[1:]
            fields.append(_decode_number(signed[1]) if signed[0] == "right" else -1 - _decode_number(signed[1]))
        fields.append(_decode_number(payload[1]) if payload[0] == "right" else -1 - _decode_number(payload[1]))
        rows.append(row(tag[1], _decode_number(id), *fields))
    return rows


# Lossless source bindings for examples/protected-migration.ral. Unlike a hash,
# every declared field, protection, tuple and map remains in the signature.
EVOLUTION_DECLARATIONS = (
    "Accounts;previous_version=1;version=2;owner=owner_id:Int[0,1000000];tenant=tenant_id:Int[0,1000000];read_role=1;write_role=1;map=owner_id:owner_id,tenant_id:tenant_id,balance:available:Int[0,1000000],expires_absolute:expires_at:Int[0,4102444800],hold_flag:legal_hold:Bool;unique=tenant_id,expires_absolute:expires_at;index=balance:available;keyed=take(q:Int[0,1000000]){require balance/available>=q;set balance/available=balance/available-q};retention=expires_at,legal_hold",
    "Reservations;previous_version=1;version=2;owner=owner_id:Int[0,1000000];tenant=tenant_id:Int[0,1000000];read_role=1;write_role=1;map=owner_id:owner_id,tenant_id:tenant_id,account_id:account_id:Int[0,1000000],units:units:Int[0,1000000];unique=owner_id,account_id;foreign=account_id:Accounts.id;keyed=[]",
)

EVOLUTION_AUXILIARY_TABLES = (
    "ral_internal_capabilities", "ral_internal_challenges", "ral_internal_credentials",
    "ral_internal_revocations", "ral_internal_sessions", "ral_internal_snapshots",
)
EVOLUTION_INTERNAL_TABLES = tuple(sorted(EVOLUTION_AUXILIARY_TABLES + (
    "ral_internal_backfill", "ral_internal_migrations", "ral_internal_operations",
    "ral_internal_retained_ids",
)))


@lru_cache(maxsize=1)
def evolution_identities():
    """Derive SQL identities independently from frozen Rust DDL and source fields."""
    root = Path(__file__).resolve().parents[1]
    sources = {name: (root / "runtime/src" / name).read_text()
               for name in ("lib.rs", "evolution.rs", "security.rs")}
    def constant(file, name):
        match = re.search(r"\bconst " + name + r': &str = ("(?:[^"\\]|\\.)*");', sources[file])
        if match is None:
            raise ValueError("missing source DDL constant " + name)
        return _load_json(match.group(1))
    def inline_ddl(file, name):
        match = re.search(r'("CREATE TABLE \\"' + re.escape(name) + r'\\"(?:[^"\\]|\\.)*")', sources[file])
        if match is None:
            raise ValueError("missing mandatory source DDL " + name)
        return _load_json(match.group(1))
    def scalar(name, maximum):
        return (f', "{name}" INTEGER NOT NULL CHECK (typeof("{name}") = \'integer\' '
                f'AND "{name}" >= 0 AND "{name}" <= {maximum})')
    def accounts(old):
        fields = [("owner_id", 1000000), ("tenant_id", 1000000),
                  ("balance" if old else "available", 1000000),
                  ("expires_absolute" if old else "expires_at", 4102444800),
                  ("hold_flag" if old else "legal_hold", 1)]
        return ('CREATE TABLE "Accounts" ("id" INTEGER PRIMARY KEY CHECK ("id" >= 0)'
                + "".join(scalar(*field) for field in fields) + ")")
    reservations = ('CREATE TABLE "Reservations" ("id" INTEGER PRIMARY KEY CHECK ("id" >= 0)'
                    + "".join(scalar(name, 1000000) for name in ("owner_id", "tenant_id", "account_id", "units"))
                    + ', FOREIGN KEY ("account_id") REFERENCES "Accounts" ("id") ON UPDATE NO ACTION ON DELETE NO ACTION)')
    frame = evolution_wire._frame
    def schema(old):
        objects = [
            ("table", "Accounts", "Accounts", accounts(old)),
            ("table", "Reservations", "Reservations", reservations),
            ("index", "ral_index_Accounts_0", "Accounts",
             'CREATE INDEX "ral_index_Accounts_0" ON "Accounts" ("' + ("balance" if old else "available") + '")'),
            ("table", "ral_internal_operations", "ral_internal_operations", constant("lib.rs", "OPERATIONS_SCHEMA")),
            ("index", "ral_unique_Accounts_0", "Accounts",
             'CREATE UNIQUE INDEX "ral_unique_Accounts_0" ON "Accounts" ("tenant_id", "'
             + ("expires_absolute" if old else "expires_at") + '")'),
            ("index", "ral_unique_Reservations_0", "Reservations",
             'CREATE UNIQUE INDEX "ral_unique_Reservations_0" ON "Reservations" ("owner_id", "account_id")'),
        ]
        for name, key in (("ral_internal_backfill", "BACKFILL_SQL"), ("ral_internal_migrations", "MIGRATIONS_SQL"),
                          ("ral_internal_retained_ids", "TOMBSTONES_SQL")):
            objects.append(("table", name, name, constant("evolution.rs", key)))
        for name in EVOLUTION_AUXILIARY_TABLES:
            file = "lib.rs" if name == "ral_internal_snapshots" else "security.rs"
            objects.append(("table", name, name, inline_ddl(file, name)))
        return [value for obj in sorted(objects, key=lambda obj: obj[1]) for field in obj for value in frame(field)]
    return {"old": schema(True), "current": schema(False),
            "signatures": [frame(EVOLUTION_DECLARATIONS[0]) + frame(accounts(True)) + frame(accounts(False)),
                           frame(EVOLUTION_DECLARATIONS[1]) + frame(reservations) + frame(reservations)]}


def _without_schema_object(identity, name):
    """Remove one complete framed object to model a missing mandatory SQL table."""
    result, offset, removed = [], 0, False
    while offset < len(identity):
        start, fields = offset, []
        for _ in range(4):
            count = identity[offset]
            offset += 1
            if count < 0 or offset + count > len(identity):
                raise ValueError("malformed framed schema identity")
            fields.append("".join(map(chr, identity[offset:offset + count])))
            offset += count
        if fields[1] == name:
            removed = True
        else:
            result.extend(identity[start:offset])
    if not removed:
        raise ValueError("fixture could not remove mandatory SQL object " + name)
    return result


def evolution_metadata(which, phase=0, cursor=None):
    return {"presence": 1, "signature": deepcopy(evolution_identities()["signatures"][which]),
            "phase": phase, "cursor": cursor}


def evolution_row(r):
    return {"id": r["id"], "payload": deepcopy(r)}


def evolution_stage(r):
    return {"id": r["id"], "old": deepcopy(r["payload"]), "new": deepcopy(r["payload"])}


def evolution_context(d):
    return {key: deepcopy(d[key]) for key in
            ("other_metadata", "catalog", "other_staged", "other_rows", "keys")} | {"bound_metadata": deepcopy(d["metadata"])}


def evolution_proposal(d, action, **changes):
    result = {"action": action, "metadata": deepcopy(d["metadata"]), "inserts": [], "deletes": [], "rows": [],
              "header": deepcopy(d["header"]), "context": evolution_context(d), "outbox": deepcopy(d["outbox"])}
    result.update(changes)
    return result


def evolution_oracle(client, d):
    """Independent scalar/keyset/SQL-order algorithm for the actual two policies."""
    which = 0 if client == "evolve_accounts" else 1
    ids, m, other = evolution_identities(), d["metadata"], d["other_metadata"]
    if d["outbox"] != {"layout": 0, "events": []}:
        return {"error": 10}
    if d["history"][0] != d["history"][1]:
        return {"error": 1}
    expected_catalog = [m, other] if which == 0 else [other, m]
    other_ok = (other == evolution_metadata(1) if which == 0 else
                other["presence"] == 1 and other["signature"] == ids["signatures"][0] and other["phase"] == 1)
    if (m["presence"] != 1 or d["catalog"] != expected_catalog or not other_ok or d["other_staged"]
            or any(r["table"] != 1 - which for r in d["other_rows"])):
        return {"error": 2}
    if m["signature"] != ids["signatures"][which]:
        return {"error": 5}
    if m["phase"] not in (0, 1):
        return {"error": 6}
    if m["phase"] == 1:
        if d["header"] != [ids["current"], 1 if which == 0 else 2]:
            return {"error": 4}
        return {"error": 9} if d["staged"] else evolution_proposal(d, 5)
    if d["header"] != [ids["old"] if which == 0 else ids["current"], 1]:
        return {"error": 4}
    valid_row = lambda r: r["table"] == which and valid("protected", r)
    backfill = sorted((r for r in d["source"] if m["cursor"] is None or r["id"] > m["cursor"]),
                      key=lambda r: r["id"])[:128]
    if backfill:
        if not all(valid_row(r["payload"]) for r in backfill):
            return {"error": 7}
        metadata = deepcopy(m); metadata["cursor"] = backfill[-1]["id"]
        return evolution_proposal(d, 1, metadata=metadata, inserts=list(map(evolution_stage, backfill)))
    live_ids = {r["id"] for r in d["source"]}
    obsolete = [s for s in d["staged"] if s["id"] not in live_ids][:128]
    if obsolete:
        return evolution_proposal(d, 2, deletes=[s["id"] for s in obsolete])
    unchanged = lambda r, s: r["id"] == s["id"] and r["payload"] == s["old"]
    refresh = sorted((r for r in d["source"] if not any(unchanged(r, s) for s in d["staged"])),
                     key=lambda r: r["id"])[:128]
    if refresh:
        if not all(valid_row(r["payload"]) for r in refresh):
            return {"error": 7}
        return evolution_proposal(d, 3, inserts=list(map(evolution_stage, refresh)))
    reconciled = (all(any(unchanged(r, s) for s in d["staged"]) for r in d["source"])
                  and all(any(unchanged(r, s) for r in d["source"]) for s in d["staged"]))
    stages_ok = all(valid_row(s["old"]) and valid_row(s["new"]) and s["new"] == s["old"] for s in d["staged"])
    source_ids = [r["id"] for r in d["source"]]
    stage_ids = [s["id"] for s in d["staged"]]
    keys_ok = all(k["table"] == list(map(ord, "Accounts")) and k["transition"] == list(map(ord, "take"))
                  and len(k["params"]) == 1 and 0 <= k["params"][0] <= 1000000 for k in d["keys"])
    target = [s["new"] for s in d["staged"]]
    constraints_ok = (all(s["id"] == s["new"]["id"] for s in d["staged"])
                      and validate("protected", [], target + d["other_rows"]) == 0)
    if not (reconciled and stages_ok and len(set(source_ids)) == len(source_ids)
            and len(set(stage_ids)) == len(stage_ids) and keys_ok and constraints_ok):
        return {"error": 8}
    metadata = deepcopy(m); metadata["phase"] = 1
    return evolution_proposal(d, 4, metadata=metadata,
                              rows=[{"id": s["id"], "payload": deepcopy(s["new"])} for s in d["staged"]],
                              header=[deepcopy(ids["current"]), 1 if which == 0 else 2])


def evolution_row_wire(r):
    return _pair(_natural(r["id"]), row_wire(r["payload"]))


def evolution_stage_wire(s):
    return _tuple([_natural(s["id"]), row_wire(s["old"]), row_wire(s["new"])])


def evolution_context_wire(d, bound=False):
    result = _tuple([evolution_wire._meta_wire(d["other_metadata"]),
                     _sequence(list(map(evolution_wire._meta_wire, d["catalog"]))),
                     _sequence(list(map(evolution_stage_wire, d["other_staged"]))),
                     rows_wire(d["other_rows"]), _sequence(list(map(evolution_wire._key_wire, d["keys"])))])
    return _pair(evolution_wire._meta_wire(d["bound_metadata"]), result) if bound else result


def evolution_input_wire(d):
    return _tuple([evolution_wire._header_wire(d["header"]), evolution_wire._history_wire(d["history"]),
                   evolution_wire._meta_wire(d["metadata"]),
                   _pair(_sequence(list(map(evolution_row_wire, d["source"]))),
                         _sequence(list(map(evolution_stage_wire, d["staged"])))),
                   evolution_context_wire(d), evolution_wire._box_wire(d["outbox"])])


def evolution_result_wire(result):
    if "error" in result:
        return ["left", _nat(result["error"])]
    return ["right", _tuple([_nat(result["action"]), evolution_wire._meta_wire(result["metadata"]),
                             _sequence(list(map(evolution_stage_wire, result["inserts"]))),
                             _sequence(list(map(_natural, result["deletes"]))),
                             _sequence(list(map(evolution_row_wire, result["rows"]))),
                             evolution_wire._header_wire(result["header"]),
                             evolution_context_wire(result["context"], bound=True),
                             evolution_wire._box_wire(result["outbox"])])]


def decode_evolution_result(value):
    if value[0] == "left":
        return {"error": value[1][1]}
    unpack, items = evolution_wire._unpair, evolution_wire._items
    def decoded_row(raw):
        i, payload = unpack(raw, 2)
        return {"id": _decode_number(i), "payload": decode_rows(_sequence([payload]))[0]}
    def decoded_stage(raw):
        i, old, new = unpack(raw, 3)
        return {"id": _decode_number(i), "old": decode_rows(_sequence([old]))[0],
                "new": decode_rows(_sequence([new]))[0]}
    def decoded_key(raw):
        table_name, transition, args, immutable = unpack(raw, 4)
        return {"table": evolution_wire._decode_identity(table_name),
                "transition": evolution_wire._decode_identity(transition),
                "params": [_decode_number(a[1]) if a[0] == "right" else -1 - _decode_number(a[1]) for a in items(args)],
                "immutable": evolution_wire._decode_identity(immutable)}
    action, metadata, inserts, deletes, rows, header, context, box = unpack(value[1], 8)
    bound, raw = unpack(context, 2)
    other, catalog, other_staged, other_rows, keys = unpack(raw, 5)
    schema, version = unpack(header, 2)
    layout, events = unpack(box, 2)
    return {"action": action[1], "metadata": evolution_wire._decode_metadata(metadata),
            "inserts": list(map(decoded_stage, items(inserts))), "deletes": list(map(_decode_number, items(deletes))),
            "rows": list(map(decoded_row, items(rows))),
            "header": [evolution_wire._decode_identity(schema), _decode_number(version)],
            "context": {"bound_metadata": evolution_wire._decode_metadata(bound),
                        "other_metadata": evolution_wire._decode_metadata(other),
                        "catalog": list(map(evolution_wire._decode_metadata, items(catalog))),
                        "other_staged": list(map(decoded_stage, items(other_staged))),
                        "other_rows": decode_rows(other_rows), "keys": list(map(decoded_key, items(keys)))},
            "outbox": {"layout": _decode_number(layout), "events": list(map(evolution_wire._decode_identity, items(events)))}}


def apply_evolution_result(before, result):
    """Python atomic-publication model consuming native output; no SQLite commit."""
    state = deepcopy(before)
    if "error" in result:
        return state
    for key in ("other_metadata", "catalog", "other_staged", "other_rows", "keys"):
        state[key] = deepcopy(result["context"][key])
    state["metadata"], state["header"], state["outbox"] = (
        deepcopy(result[key]) for key in ("metadata", "header", "outbox"))
    staged = {s["id"]: deepcopy(s) for s in state["staged"] if s["id"] not in result["deletes"]}
    staged.update((s["id"], deepcopy(s)) for s in result["inserts"])
    state["staged"] = [staged[i] for i in sorted(staged)]
    if result["action"] == 4:
        state["source"] = deepcopy(result["rows"])
        state["staged"] = []
    state["catalog"][state["which"]] = deepcopy(result["metadata"])
    return state


def evolution_changes(before, changes):
    """Python simulation of old-writer requests/table switching, not native SQLite execution."""
    state = deepcopy(before)
    for change in changes:
        kind = change["kind"]
        if kind == "old_take":
            target = next(r for r in state["source"] if r["id"] == change["id"])
            fields, q = target["payload"]["fields"], change["q"]
            if state["which"] != 0 or not 0 <= q <= 1000000 or fields[2] < q:
                raise ValueError("intervening old take violates the original source guard")
            fields[2] -= q
            historical = {"id": target["id"], "owner_id": fields[0], "tenant_id": fields[1],
                          "balance": fields[2], "expires_absolute": fields[3], "hold_flag": bool(fields[4])}
            immutable = (evolution_wire._frame(change["key"]) + evolution_wire._frame(str(target["id"]))
                         + [8] + list(q.to_bytes(8, "big", signed=True))
                         + evolution_wire._frame(_compact(historical)))
            state["keys"].append({"table": list(map(ord, "Accounts")), "transition": list(map(ord, "take")),
                                  "params": [q], "immutable": immutable})
        elif kind == "delete_source":
            state["source"] = [r for r in state["source"] if r["id"] != change["id"]]
        elif kind == "next_table":
            if state["which"] != 0 or state["metadata"]["phase"] != 1 or state["staged"]:
                raise ValueError("Reservations must follow observed completed Accounts")
            state.update(which=1, source=[evolution_row(r) for r in before["other_rows"]],
                         staged=deepcopy(before["other_staged"]), metadata=deepcopy(before["other_metadata"]),
                         other_metadata=deepcopy(before["metadata"]), other_staged=deepcopy(before["staged"]),
                         other_rows=[deepcopy(r["payload"]) for r in before["source"]])
        else:
            raise ValueError("unknown explicit evolution input change " + kind)
    return state


def evolution_fixtures():
    result, states = [], {}
    ids = evolution_identities()
    accounts = [row(0, 0, 7, 10, 1000, 101, 0), row(0, 2, 7, 10, 1000, 102, 1),
                row(0, 99, 7, 10, 1000, 199, 0)]
    reservations = [row(1, 7, 7, 10, 2, 4)]
    first, second = evolution_metadata(0), evolution_metadata(1)
    base = {"which": 0, "header": [deepcopy(ids["old"]), 1], "history": [[0], [0]],
            "metadata": first, "source": list(map(evolution_row, accounts)), "staged": [],
            "other_metadata": second, "catalog": deepcopy([first, second]), "other_staged": [],
            "other_rows": reservations, "keys": [],
            "outbox": {"layout": 0, "events": []}}
    def add(name, data=None, predecessor=None, changes=(), boundary=None,
            physical_internal_tables=EVOLUTION_INTERNAL_TABLES):
        if predecessor is not None:
            data = evolution_changes(states[predecessor], changes)
        client = "evolve_accounts" if data["which"] == 0 else "evolve_reservations"
        expected = oracle(client, data)
        # Independent physical-table observation; malformed identity bytes must
        # not be decoded to manufacture this catalog. Optional HISTORY is separate.
        fixture = {"name": name, "client": client, "data": deepcopy(data), "expected": expected,
                   "physical_internal_tables": [list(table.encode("utf-8")) for table in physical_internal_tables]}
        if predecessor is not None:
            fixture.update(evolution_from=predecessor, evolution_changes=deepcopy(changes))
        if boundary is not None:
            fixture["boundary"] = boundary
        result.append(fixture)
        states[name] = apply_evolution_result(data, expected)
        return states[name]
    add("engine-accounts-backfill-includes-zero", base)
    add("engine-accounts-refresh-old-native-write", predecessor="engine-accounts-backfill-includes-zero",
        changes=[{"kind": "old_take", "id": 0, "q": 1, "key": "old-writer' OR 1=1 --"}])
    add("engine-accounts-prune-old-native-delete", predecessor="engine-accounts-refresh-old-native-write",
        changes=[{"kind": "delete_source", "id": 99}])
    add("engine-accounts-cutover-constrained", predecessor="engine-accounts-prune-old-native-delete")
    add("engine-accounts-completed", predecessor="engine-accounts-cutover-constrained")
    add("engine-reservations-backfill", predecessor="engine-accounts-cutover-constrained",
        changes=[{"kind": "next_table"}])
    add("engine-reservations-cutover-constrained", predecessor="engine-reservations-backfill")
    add("engine-reservations-completed", predecessor="engine-reservations-cutover-constrained")
    for name in EVOLUTION_AUXILIARY_TABLES:
        for phase, data in (("old", base), ("current", states["engine-reservations-completed"])):
            missing_object = deepcopy(data)
            missing_object["header"][0] = _without_schema_object(data["header"][0], name)
            add("engine-" + phase + "-missing-" + name, missing_object,
                boundary="corrupt complete schema: mandatory protected/relational auxiliary table is missing",
                physical_internal_tables=[table for table in EVOLUTION_INTERNAL_TABLES if table != name])
    # Rejection fixtures deliberately inject corrupt complete snapshots/staging.
    # The rename preserves declared keys: these are NOT claimed reachable from
    # an intact SQLite database with all old constraints continuously enforced.
    ready = deepcopy(base)
    ready["metadata"]["cursor"] = 99
    ready["catalog"][0] = deepcopy(ready["metadata"])
    ready["staged"] = list(map(evolution_stage, ready["source"]))
    corrupt = "corrupt complete snapshot; target row types and stage/source correspondence remain valid"
    duplicate = deepcopy(ready)
    duplicate["source"][1]["payload"]["fields"][3] = duplicate["source"][0]["payload"]["fields"][3]
    duplicate["staged"] = list(map(evolution_stage, duplicate["source"]))
    add("engine-accounts-cutover-unique-rejected", duplicate, boundary=corrupt)
    missing = deepcopy(ready); missing["other_rows"][0]["fields"][2] = 2000
    add("engine-accounts-cutover-fk-rejected", missing, boundary=corrupt)
    res_ready = deepcopy(states["engine-reservations-backfill"])
    duplicate = deepcopy(res_ready)
    duplicate["source"].append(evolution_row(row(1, 8, 7, 10, 2, 9)))
    duplicate["metadata"]["cursor"] = 8
    duplicate["catalog"][1] = deepcopy(duplicate["metadata"])
    duplicate["staged"] = list(map(evolution_stage, duplicate["source"]))
    add("engine-reservations-cutover-unique-rejected", duplicate, boundary=corrupt)
    missing = deepcopy(res_ready); missing["source"][0]["payload"]["fields"][2] = 2000
    missing["staged"] = list(map(evolution_stage, missing["source"]))
    add("engine-reservations-cutover-fk-rejected", missing, boundary=corrupt)
    malformed = deepcopy(ready)
    malformed["source"][0]["payload"]["id"] = 1
    malformed["staged"] = list(map(evolution_stage, malformed["source"]))
    add("engine-wrapper-physical-id-binding", malformed, boundary="malformed canonical row wrapper")
    tampered = deepcopy(ready); tampered["staged"][0]["new"]["fields"][0] = 8
    add("engine-staged-owner-map-rejected", tampered,
        boundary="corrupt staged new bytes; proof engine rejects more strongly than the original SQLite runtime, which does not compare staged new bytes to the source map")
    tampered = deepcopy(ready); tampered["staged"][0]["new"]["fields"][1] = 11
    add("engine-staged-tenant-map-rejected", tampered,
        boundary="corrupt staged new bytes; proof engine rejects more strongly than the original SQLite runtime, which does not compare staged new bytes to the source map")
    invalid = deepcopy(base); invalid["source"][0]["payload"]["fields"][2] = -1
    add("engine-backfill-source-bound-rejected", invalid)
    malformed = deepcopy(base); malformed["source"][0]["payload"]["table"] = 1
    add("engine-backfill-wrong-source-table", malformed)
    key = {"table": list(map(ord, "Accounts")), "transition": list(map(ord, "take")),
           "params": [1], "immutable": [0, 255, 39, 0, 255]}
    for label, changes in (("arity", {"params": []}), ("negative", {"params": [-1]}),
                           ("above", {"params": [1000001]}), ("transition", {"transition": [120]}),
                           ("table", {"table": list(map(ord, "Reservations"))})):
        bad = deepcopy(ready); bad["keys"] = [dict(key, **changes)]
        add("engine-cutover-old-key-" + label, bad)
    good = deepcopy(ready); good["keys"] = [dict(key, params=[1000000])]
    add("engine-cutover-old-key-boundary", good)
    for label, mutate in (
            ("missing-catalog-entry", lambda d: d["catalog"].pop()),
            ("extra-catalog-entry", lambda d: d["catalog"].append(deepcopy(d["metadata"]))),
            ("foreign-staging", lambda d: d["other_staged"].append(evolution_stage(evolution_row(reservations[0])))),
            ("stale-history", lambda d: d["history"].__setitem__(1, [1, 42])),
            ("wrong-version", lambda d: d["header"].__setitem__(1, 2)),
            ("wrong-index-object", lambda d: d["header"][0].append(0)),
            ("undeclared-outbox", lambda d: d["outbox"].__setitem__("layout", 2))):
        bad = deepcopy(base); mutate(bad)
        add("engine-" + label, bad)
    for label, field, value in (("signature", "signature", [42]), ("phase", "phase", 2)):
        bad = deepcopy(base); bad["metadata"][field] = value
        bad["catalog"][0] = deepcopy(bad["metadata"])
        add("engine-own-" + label, bad)
    bad = deepcopy(res_ready); bad["other_metadata"]["phase"] = 0
    bad["catalog"][0] = deepcopy(bad["other_metadata"])
    add("engine-reservations-before-accounts-forbidden", bad)
    bad = deepcopy(states["engine-reservations-completed"])
    bad["staged"] = list(map(evolution_stage, bad["source"]))
    add("engine-completed-leftover-staging", bad)
    many = deepcopy(base)
    many["source"] = [evolution_row(row(0, i, 7, 10, 1000, i + 100, 0)) for i in range(129)]
    add("engine-real-backfill-limit-128-of-129", many)
    add("engine-observed-second-backfill-batch", predecessor="engine-real-backfill-limit-128-of-129")
    return result


def fixtures():
    cases = []
    def add(name, client, data, **facts):
        cases.append({"name": name, "client": client, "data": deepcopy(data), "expected": oracle(client, data), **facts})
    def post(old, final, participants=None):
        return {"old": deepcopy(old), "final": deepcopy(final), "participants": deepcopy(old if participants is None else participants)}
    items = [row(0, 1, 1), row(0, 2, 2)]
    add("original-plain-swap", "plain_swap", {"old": items})
    swapped = oracle("plain_swap", {"old": items})["state"]
    add("observed-swap-back", "plain_swap", {"old": swapped}, state_from="original-plain-swap")
    first = deepcopy(items); first[0]["fields"][0] = 2
    add("original-batch-swap-remains-sequential", "sequential", {"old": items, "first": first, "final": swapped})
    linked = [row(0, 1, 1), row(1, 11, 1, 1)]
    transient = [row(0, 1, 2), row(1, 11, 1, 1)]
    repaired = [row(0, 1, 2), row(1, 11, 1, 2)]
    add("sequential-fk-deferred-then-repaired", "sequential",
        {"old": linked, "first": transient, "final": repaired})
    add("sequential-final-fk-rolls-back-entire-batch", "sequential",
        {"old": linked, "first": transient, "final": transient})
    complete = items + [row(0, 3, 3), row(1, 11, 1, 1), row(1, 12, 2, 2)]
    add("original-orphan-composite-fk", "plain_swap", {"old": complete})
    advance = deepcopy(complete); advance[0]["fields"][0] = 2; advance[1]["fields"][0] = 3
    add("original-advance-nonparticipant-collision", "swap", post(complete, advance, complete[:2]))
    exchange = deepcopy(complete)
    exchange[0]["fields"][0], exchange[1]["fields"][0] = 2, 1
    exchange[3]["fields"][1], exchange[4]["fields"][1] = 2, 1
    add("original-exchange-preserves-composite-fk", "swap", post(complete, exchange, complete[:2] + complete[3:]))
    add("observed-exchange-revalidation", "swap", post(exchange, exchange, []), state_from="original-exchange-preserves-composite-fk")
    add("duplicate-physical-participant", "swap", post(items, swapped, [items[0], items[0]]))
    add("plain-duplicate-participant-before-guard", "plain_swap", {"old": [items[0], items[0]]})
    add("plain-declared-distinct-guard", "plain_swap", {"old": [items[0], row(0, 2, 1)]})
    add("plain-wrong-declared-table", "plain_swap", {"old": [items[0], row(1, 11, 2, 2)]})
    add("same-id-different-table-is-distinct", "swap", post([row(0, 1, 1), row(1, 1, 1, 1)], [row(0, 1, 1), row(1, 1, 1, 1)]))
    add("duplicate-final-physical-row", "swap", post(items, items + [items[0]], []))
    add("duplicate-final-identical-row-not-self-exempt", "swap", post([], [items[0], items[0]], []))
    for name, value in (("below", -1), ("zero", 0), ("minimum", 1), ("maximum", 3), ("above", 4)):
        add("source-code-" + name, "swap", post([], [row(0, 1, value)], []))
    for name, value in (("maximum", 10), ("above", 11)):
        target = row(0, value, 1)
        add("source-item-id-" + name, "swap", post([], [target, row(1, 1, value, 1)], []))
    add("full-tuple-not-component-membership", "swap", post([], items + [row(1, 11, 1, 2)], []))
    add("unknown-table", "swap", post([], [row(2, 1, 1)], []))
    add("physical-id-i64-maximum", "swap", post([], [row(0, 9223372036854775807, 1)], []))
    add("physical-id-i64-above", "swap", post([], [row(0, 9223372036854775808, 1)], []))
    accounts = [row(0, 1, 7, 10, 999, 101, 0), row(0, 2, 7, 10, 1000, 102, 1), row(1, 7, 7, 10, 2, 4)]
    add("original-protected-rename-migration", "migration", {"old": accounts})
    add("original-protected-held-reference-retained", "checked_retention", retention_data(accounts), state_from="original-protected-rename-migration")
    retained = oracle("checked_retention", retention_data(accounts))["state"]
    add("observed-retention-idempotent", "checked_retention", retention_data(retained), state_from="original-protected-held-reference-retained")
    unheld = deepcopy(accounts); unheld[1]["fields"][4] = 0
    add("retention-deleting-referenced-account-rejected", "checked_retention", retention_data(unheld))
    add("direct-retention-fk-rejected", "retention", {"old": accounts, "ids": [2]})
    add("direct-retention-unreferenced", "retention", {"old": accounts, "ids": [1]})
    for slot, maximum in enumerate((1000000, 1000000, 1000000, 4102444800, 1)):
        for label, value in (("negative", -1), ("at", maximum), ("above", maximum + 1)):
            r = deepcopy(accounts[0]); r["fields"][slot] = value
            add(f"source-accounts-field-{slot}-{label}", "protected", post([], [r], []))
    for slot, name in ((0, "owner"), (1, "tenant")):
        final = deepcopy(accounts); final[0]["fields"][slot] += 1
        add("immutable-" + name, "protected", post(accounts, final, accounts[:1]))
    final = deepcopy(accounts); final[0]["fields"][0] = -1; final[0]["fields"][1] = -1
    add("immutable-owner-before-tenant-and-type", "protected", post(accounts, final, accounts[:1]))
    final = deepcopy(accounts); final[0]["fields"][2] = -1; final[1]["fields"][0] += 1
    add("row-error-before-later-owner", "protected", post(accounts, final, accounts[:2]))
    collision = deepcopy(accounts); collision[1]["fields"][3] = 101
    add("migration-composite-unique-collision", "migration", {"old": collision})
    different = deepcopy(accounts); different[1]["fields"][3] = 101; different[1]["fields"][1] = 11
    add("migration-equal-expiry-different-tenant", "migration", {"old": different})
    missing = deepcopy(accounts); missing[-1]["fields"][2] = 2000
    add("original-protected-fk-2000-rejected", "migration", {"old": missing})
    duplicate = accounts + [row(1, 8, 7, 10, 2, 9)]
    add("reservation-composite-unique", "migration", {"old": duplicate})
    # The source retention boundary is 128, not an invented input/identifier cap.
    many = [row(0, i, 7, 10, 1000, i + 100, 0) for i in range(1, 130)]
    add("retention-real-limit-128-of-129", "checked_retention", retention_data(many))
    remainder = oracle("checked_retention", retention_data(many))["state"]
    add("observed-retention-next-batch", "checked_retention", retention_data(remainder), state_from="retention-real-limit-128-of-129")
    for name, change in (("negative-clock", {"clock": -1}), ("schema-mismatch", {"schema": SCHEMA + "!"}),
                         ("stale-history", {"presented": [1, 42]})):
        d = retention_data(accounts); d.update(change)
        add("retention-" + name, "checked_retention", d)
    d = retention_data(accounts); d["entries"][0]["reread"]["row"]["fields"][2] = -1
    add("retention-reread-type-rejection", "checked_retention", d)
    d = retention_data(accounts); d["tombstones"] = [1]
    add("retention-tombstone-no-resurrection", "checked_retention", d)
    inventory = [row(0, 1, 10, 0, 7)]
    add("declared-inventory-conservation-accepted", "inventory", post(inventory, [row(0, 1, 6, 4, 7)]))
    add("declared-inventory-conservation-rejected", "inventory", post(inventory, [row(0, 1, 6, 3, 7)]))
    add("inventory-owner-before-invariant", "inventory", post(inventory, [row(0, 1, 6, 3, 8)]))
    add("inventory-negative-is-not-natural-clamping", "inventory", post([], [row(0, 1, -1, 10, 7)], []))
    cases.extend(evolution_fixtures())
    return cases


def check_table_constraints(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "table-constraints"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
              "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
              "passed_case_count": 0, "completed": False,
              "scope": "actual P0 complete-poststate UNIQUE/FK/row/protected-value checks; unique-swap, protected-migration and audited-inventory sources; real Accounts/Reservations DomainEvolution backfill/reconciliation/cutover clients with native-output-fed lifecycle; computed swap/retention; sequential batch distinction",
              "remaining_premises": [
                  "Canonical source decoding preserves exact scalar, null and tuple semantics; these source instances contain only nonnullable scalar fields. Invalid wire types/NULL must be rejected, not replaced by zero. Padding slots are canonical zeros.",
                  "Complete authentic snapshot, actual participant identities, participant-first order and row rereads under a single SQLite IMMEDIATE writer lock; source guard/authz/expect checks occur before this stage.",
                  "Concrete evolution clients start after source bootstrap atomically creates both metadata rows. They execute complete catalog/signature/history/key checks and actual final target-plus-other-table constraints. The adapter binds decoded historical arguments to exact saved bytes and validates the optional HISTORY object's DDL separately, as check_objects does.",
                  "Evolution signatures here are normalized declaration-plus-DDL identities, not the exact stored strings constructed by runtime/src/evolution.rs::signature. Faithful binding of actual stored signatures to these lossless normalized identities is an external adapter/refinement premise; this helper does not execute the runtime signature builder.",
                  "Protected rename preserves declared unique/FK keys. Negative constrained-cutover snapshots explicitly inject corruption; they are not claimed reachable from an intact database that continuously enforces the previous constraints.",
                  "Staged owner/tenant corruption fixtures establish the proof engine's stronger new=map(old) rejection only. The original SQLite runtime reconciles staged old bytes and validates staged new rows without checking that equality; these rejection results are not claimed as source-runtime guarantees.",
                  "Rejected preparation publishes no state. Actual SQLite rows, receipts, audit, outbox and retention tombstones require one atomic commit; unknown commit is not proven rollback.",
                  "Intervening old-writer requests, historical result bytes and atomic publication are Python models. Native-output-fed migration chains do not execute SQLite locking/commit or the original old binary's historical-result serializer.",
                  "The C compiler, Lean generated C and reference executable, Rust/BigUint/Arc/JSON/native renderer and toolchains remain explicit refinement premises. Finite agreement is not universal SQL/native refinement.",
                  "Normalized validation errors preserve owner/tenant/type row order and UNIQUE before final FK, but do not claim SQLite index-internal ordering or database fault classification.",
              ],
              "cases": [{"name": r["name"] + "_" + mode, "fixture": r["name"], "client": r["client"],
                         "mode": mode, "status": "pending"} for r in rows for mode in BUDGET_MODES]}
    manifest["table_constraint_clients"] = report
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
        require(receipt["returncode"] == 0, "table constraint command failed: " + name)
        return receipt
    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "table constraint command omitted object: " + name)
        return value
    def perform():
        for relative in ("proofs/table_constraint_checks.py", "proofs/reference_build.py", "proofs/lean-toolchain",
                         "proofs/storage_checks.py", "proofs/value_checks.py", "proofs/retention_checks.py",
                         "proofs/evolution_checks.py",
                         "bootstrap_support/evidence.py", "examples/unique-swap.ral", "tests/smoke/unique_swap_smoke.py",
                         "examples/protected-migration.ral", "examples/protected-migration-legacy.ral",
                         "examples/audited-inventory.ral",
                         "tests/smoke/protected_migration_smoke.py", "runtime/src/relational.rs", "runtime/src/multi.rs",
                         "runtime/src/evolution.rs", "runtime/src/lib.rs", "runtime/src/security.rs"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.TableConstraintRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            source = output / (module.replace(".", "/") + ".lean")
            require(source.is_file() and source.read_bytes() == data, "constraint compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        reference = compile_reference(root, output, lean, "Ral.TableConstraintRun", command, require, artifact)
        report["compiled_reference"] = reference
        runner = reference["argv"]
        schemas, modules, dispatch = {}, [], []
        for client in CLIENTS:
            emitted = json_command("constraint_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "constraint renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs"))
            report["programs"].append({"client": client, "source_bytes": (corpus / (client + ".rs")).stat().st_size})
            modules.append((client, client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "constraint")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("constraint_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "constraint native executable missing")
        artifact(binary)
        observed = {}
        for index, fixture in enumerate(rows):
            client, name = fixture["client"], fixture["name"]
            data = deepcopy(fixture["data"])
            report["active_fixture"] = name
            if "state_from" in fixture:
                predecessor = observed[fixture["state_from"]]
                require(predecessor == data["old"], "constraint lifecycle predecessor mismatch: " + name)
                data["old"] = deepcopy(predecessor)
                if client == "checked_retention":
                    data = retention_data(predecessor, data["clock"])
            if "evolution_from" in fixture:
                predecessor = observed[fixture["evolution_from"]]
                data = evolution_changes(predecessor, fixture["evolution_changes"])
                require(data == fixture["data"], "evolution observed predecessor mismatch: " + name)
            expected = oracle(client, data)
            require(expected == fixture["expected"], "constraint fixture oracle mismatch: " + name)
            schema, value = schemas[client], input_wire(client, data)
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            compact_save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            cost = json_command("constraint_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0, "constraint invalid costs")
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            compact_save(budget_path, [[s, c] for _, s, c in budgets])
            reference_name = "constraint_models_" + name
            reference = json_command(reference_name, runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == 4, "constraint reference omitted modes")
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                native_name = "constraint_native_" + case["name"]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_steps=steps, exact_cells=cells, world=str(path.relative_to(output)),
                            native_stdout=str((output / "commands" / native_name / "stdout").relative_to(output)),
                            reference_stdout=str((output / "commands" / reference_name / "stdout").relative_to(output)),
                            reference_index=mode_index)
                report["active_case"] = case["name"]
                checkpoint()
                native = json_command(native_name, [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
                require(_equal(native, models[mode_index]), "constraint native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(native.get("status") == "executed", "constraint execution status")
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "constraint preparation published state: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, {"kind": "success", "type": schema["result"],
                            "value": output_wire(expected, client), "memory": [value], "events": events}),
                            "constraint independent oracle mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells), "constraint resource accounting")
                    if mode == "exact":
                        if client.startswith("evolve_"):
                            proposal = decode_evolution_result(observation["value"])
                            require(proposal == expected, "evolution native proposal decode mismatch: " + name)
                            observed[name] = apply_evolution_result(data, proposal)
                            require(observed[name] == apply_evolution_result(data, expected),
                                    "evolution observed application mismatch: " + name)
                            if "error" in proposal:
                                require(observed[name] == data, "rejected evolution changed snapshot: " + name)
                                case["rejection_preserved_whole_snapshot"] = True
                            else:
                                case["observed_action"] = proposal["action"]
                                require(proposal["context"]["keys"] == data["keys"],
                                        "evolution changed historical result bytes: " + name)
                            if "evolution_from" in fixture:
                                case["state_from"] = fixture["evolution_from"]
                                case["intervening_source_requests"] = fixture["evolution_changes"]
                                case["publication"] = "Python atomic-publication model, not SQLite execution; whole next snapshot derives from decoded native proposal"
                        else:
                            observed[name] = decode_rows(observation["value"][1])
                            require(observed[name] == expected["state"], "constraint output decode mismatch")
                        case["observed_state"] = observed[name]
                        if "state_from" in fixture:
                            case["state_from"] = fixture["state_from"]
                            case["publication"] = "explicit atomic adapter premise; next input derived from observed output"
                else:
                    require(observation["kind"] == "resource" and observation["resource"] ==
                            ("steps" if mode == "short_steps" else "cells"), "constraint resource boundary")
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        report.pop("active_fixture", None)
        report.pop("active_command", None)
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
