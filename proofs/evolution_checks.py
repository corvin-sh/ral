"""Certified evolution clients, independent oracle and chained native proposals.

This is NOT a SQLite proof or a production database migration driver. Applying an
observed proposal below is an explicit atomic-adapter premise; a pure return is
never a durable acknowledgement. No command runs merely by importing this file.
"""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence
from proofs.storage_checks import _compact, _load_json, _equal

CLIENTS = ("prepare", "validate", "map", "checkedId", "completed", "completedTwo",
           "install", "installCompleted", "installTwo", "outbox", "outboxWithTables",
           "outboxUndeclared", "resolve")
DECLARATION = ("Records;Units=Int[0,1000000];SubjectId=Int[0,1000000];"
    "UnixSecond=Int[0,4102444800];LegacyStatus={Active,Archived};Status={Archived,Active};"
    "previous_owner=owner_id;owner=owner_id;previous_tenant=None;tenant=None;"
    "previous_version=0;target_version=0;previous_policies=[];policies=[];"
    "previous_unique=[];unique=[];previous_index=[];index=[];previous_fk=[];fk=[];"
    "map={owner_id:owner_id,units:units,expires_absolute:expires_at,hold_flag:legal_hold,"
    "status:{Active:Active,Archived:Archived}};keyed=take(q:Units){require active:status=Active;"
    "require enough:units>=q;set units=units-q};retention={expires_at,legal_hold}")


def _text(value):
    return list(map(ord, value))


def _frame(value):
    return [len(value)] + _text(value)


def _object(name, ddl):
    return _frame("table") + _frame(name) + _frame(name) + _frame(ddl)


def _records_sql(old):
    fields = [("owner_id", 1000000), ("units", 1000000),
              ("expires_absolute" if old else "expires_at", 4102444800),
              ("hold_flag" if old else "legal_hold", 1), ("status", 1)]
    sql = 'CREATE TABLE "Records" ("id" INTEGER PRIMARY KEY CHECK ("id" >= 0)'
    for name, maximum in fields:
        sql += (f', "{name}" INTEGER NOT NULL CHECK (typeof("{name}") = \'integer\' '
                f'AND "{name}" >= 0 AND "{name}" <= {maximum})')
    return sql + ")"


# Complete DDL, not a digest-as-authentication shortcut. These constants are
# independently extracted from the frozen Rust source (not from emitted P0).
def identities(root):
    sources = {name: (Path(root) / "runtime/src" / name).read_text()
               for name in ("lib.rs", "evolution.rs")}
    def constant(file, name):
        match = re.search(r'\bconst ' + name + r': &str = ("(?:[^"\\]|\\.)*");', sources[file])
        if match is None:
            raise ValueError("missing exact Rust DDL constant " + name)
        return _load_json(match.group(1))
    operations = constant("lib.rs", "OPERATIONS_SCHEMA")
    migrations = constant("evolution.rs", "MIGRATIONS_SQL")
    backfill = constant("evolution.rs", "BACKFILL_SQL")
    tombstones = constant("evolution.rs", "TOMBSTONES_SQL")
    def schema(old, metadata):
        objects = [("Records", _records_sql(old)), ("ral_internal_operations", operations)]
        if metadata:
            objects += [("ral_internal_migrations", migrations), ("ral_internal_backfill", backfill),
                        ("ral_internal_retained_ids", tombstones)]
        return [n for name, ddl in sorted(objects) for n in _object(name, ddl)]
    return dict(signature=_frame(DECLARATION) + _frame(_records_sql(True)) + _frame(_records_sql(False)),
                initial=schema(True, False), active=schema(True, True), current=schema(False, True),
                legacy_box=_object("ral_internal_outbox", constant("evolution.rs", "LEGACY_OUTBOX_SQL")),
                current_box=_object("ral_internal_outbox", constant("lib.rs", "OUTBOX_SCHEMA")),
                second=_text("second-table-full-declaration"),
                two_schema=_text("generic-two-table-complete-schema"))


def _tuple(values):
    value = values[-1]
    for head in reversed(values[:-1]):
        value = _pair(head, value)
    return value


def _signed(value):
    return ["right", _natural(value)] if value >= 0 else ["left", _natural(-value - 1)]


def _identity(value):
    return _sequence([_nat(n) for n in value])


def _metadata(signature, phase=0, cursor=None, presence=1):
    return dict(presence=presence, signature=list(signature), phase=phase, cursor=cursor)


def _meta_wire(m):
    return _tuple([_natural(m["presence"]), _identity(m["signature"]), _natural(m["phase"]),
                   ["left", "unit"] if m["cursor"] is None else ["right", _natural(m["cursor"])]])


def _header_wire(h):
    return _pair(_identity(h[0]), _natural(h[1]))


def _payload_wire(p):
    return _tuple(list(map(_natural, p)))


def _row_wire(r):
    return _pair(_natural(r["id"]), _payload_wire(r["payload"]))


def _stage_wire(s):
    return _pair(_natural(s["id"]), _pair(_payload_wire(s["old"]), _payload_wire(s["new"])))


def _key_wire(k):
    return _tuple([_identity(k["table"]), _identity(k["transition"]),
                   _sequence(list(map(_signed, k["params"]))), _identity(k["immutable"])])


def _box_wire(box):
    return _pair(_natural(box["layout"]), _sequence(list(map(_identity, box["events"]))))


def _history_wire(history):
    return _pair(*map(_identity, history))


def _context_wire(d, bound=False):
    catalog = _sequence(list(map(_meta_wire, d["catalog"])))
    if bound:
        catalog = _pair(_meta_wire(d["metadata"]), catalog)
    return _pair(catalog, _sequence(list(map(_key_wire, d["keys"]))))


def _input_wire(client, d):
    if client in ("validate", "map"):
        return _payload_wire(d)
    if client == "checkedId":
        return _signed(d)
    if client == "resolve":
        return _nat(d)
    if client.startswith("install"):
        return "unit"
    if client.startswith("outbox"):
        return _tuple([_header_wire(d["header"]), _history_wire(d["history"]), _box_wire(d["outbox"])])
    if client.startswith("completed"):
        stages = ["unit"] * len(d["staged"]) if client == "completedTwo" else list(map(_stage_wire, d["staged"]))
        return _tuple([_header_wire(d["header"]), _sequence(list(map(_meta_wire, d["catalog"]))), _sequence(stages)])
    return _tuple([_header_wire(d["header"]), _history_wire(d["history"]), _meta_wire(d["metadata"]),
                   _pair(_sequence(list(map(_row_wire, d["source"]))), _sequence(list(map(_stage_wire, d["staged"])))),
                   _context_wire(d), _box_wire(d["outbox"])])


def valid(p):
    return all(type(v) is int and 0 <= v <= maximum
               for v, maximum in zip(p, (1000000, 1000000, 4102444800, 1, 1))) and len(p) == 5


def mapped(p):
    return p[:4] + [1 if p[4] == 0 else 0]


def key_valid(k):
    return (k["table"] == _text("Records") and k["transition"] == _text("take")
            and len(k["params"]) == 1 and 0 <= k["params"][0] <= 1000000)


def _stage(row):
    return dict(id=row["id"], old=list(row["payload"]), new=mapped(row["payload"]))


def _proposal(d, action, **changes):
    p = dict(action=action, metadata=deepcopy(d["metadata"]), inserts=[], deletes=[], rows=[],
             header=deepcopy(d["header"]), context=deepcopy(d), outbox=deepcopy(d["outbox"]))
    # Only the immutable context portion is serialized, not this convenience copy.
    p.update(changes)
    return p


def oracle(client, d, ids):
    """Scalar Python/SQL-order oracle; no replay of P0 folds or evaluator code."""
    if client == "validate":
        return valid(d)
    if client == "map":
        return mapped(d)
    if client == "checkedId":
        return None if d < 0 else d
    if client == "resolve":
        return d if d in (1, 2) else 0
    if client.startswith("install"):
        signatures = [ids["signature"], ids["second"]] if client == "installTwo" else [ids["signature"]]
        return [_metadata(s, phase=int(client == "installCompleted")) for s in signatures]
    if client.startswith("completed"):
        two = client == "completedTwo"
        signatures = [ids["signature"], ids["second"]] if two else [ids["signature"]]
        return (d["header"] == [ids["two_schema"] if two else ids["current"], 0]
                and [m["signature"] for m in d["catalog"]] == signatures
                and all(m["presence"] == 1 and m["phase"] == 1 for m in d["catalog"])
                and not d["staged"])
    if client.startswith("outbox"):
        if client != "outbox":
            return 10
        if d["history"][0] != d["history"][1]:
            return 1
        if d["header"][1] != 0:
            return 4
        if d["header"][0] == ids["current_box"] and d["outbox"]["layout"] == 2:
            return deepcopy(d)
        if d["header"][0] != ids["legacy_box"] or d["outbox"]["layout"] != 1:
            return 4
        if d["outbox"]["events"]:
            return 8
        after = deepcopy(d)
        after["header"][0] = ids["current_box"]
        after["outbox"]["layout"] = 2
        return after
    if d["outbox"] != dict(layout=0, events=[]):
        return 2
    m = d["metadata"]
    if d["history"][0] != d["history"][1]:
        return 1
    if d["catalog"] != ([] if m["presence"] == 0 else [m]):
        return 2
    if m["presence"] == 0:
        if d["header"] != [ids["initial"], 0]:
            return 4
        if not all(map(key_valid, d["keys"])):
            return 2
        return _proposal(d, 0, metadata=_metadata(ids["signature"]), header=[ids["active"], 0])
    if m["presence"] != 1:
        return 3
    if m["signature"] != ids["signature"]:
        return 5
    if m["phase"] not in (0, 1):
        return 6
    if m["phase"] == 1:
        if d["header"] != [ids["current"], 0]:
            return 4
        return 9 if d["staged"] else _proposal(d, 5)
    if d["header"] != [ids["active"], 0]:
        return 4
    rows = d["source"]
    selected = sorted((r for r in rows if m["cursor"] is None or r["id"] > m["cursor"]), key=lambda r: r["id"])[:128]
    if selected:
        if not all(valid(r["payload"]) and valid(mapped(r["payload"])) for r in selected):
            return 7
        return _proposal(d, 1, inserts=list(map(_stage, selected)),
                         metadata=_metadata(ids["signature"], cursor=selected[-1]["id"]))
    ids_present = {r["id"] for r in rows}
    obsolete = [s["id"] for s in d["staged"] if s["id"] not in ids_present][:128]
    if obsolete:
        return _proposal(d, 2, deletes=obsolete)
    refresh = sorted((r for r in rows if not any(s["id"] == r["id"] and s["old"] == r["payload"]
                       for s in d["staged"])), key=lambda r: r["id"])[:128]
    if refresh:
        if not all(valid(r["payload"]) and valid(mapped(r["payload"])) for r in refresh):
            return 7
        return _proposal(d, 3, inserts=list(map(_stage, refresh)))
    reconciled = all(any(r["id"] == s["id"] and r["payload"] == s["old"] for r in rows) for s in d["staged"])
    good_stage = all(valid(s["old"]) and valid(s["new"]) and s["new"] == mapped(s["old"]) for s in d["staged"])
    unique = len(ids_present) == len(rows) and len({s["id"] for s in d["staged"]}) == len(d["staged"])
    box = d["outbox"]
    box_ok = box["layout"] in (0, 2) or box["layout"] == 1 and not box["events"]
    if not (reconciled and good_stage and unique and all(map(key_valid, d["keys"])) and box_ok):
        return 8
    upgraded = deepcopy(box)
    if upgraded["layout"] == 1:
        upgraded["layout"] = 2
    return _proposal(d, 4, metadata=_metadata(ids["signature"], phase=1, cursor=m["cursor"]),
                     rows=[dict(id=s["id"], payload=s["new"]) for s in d["staged"]],
                     header=[ids["current"], 0], outbox=upgraded)


def _expected_wire(client, result):
    if client in ("validate", "completed", "completedTwo"):
        return ["left" if result else "right", "unit"]
    if client == "map":
        return _payload_wire(result)
    if client == "checkedId":
        return ["left", "unit"] if result is None else ["right", _natural(result)]
    if client == "resolve":
        return _nat(result)
    if client.startswith("install"):
        return _sequence(list(map(_meta_wire, result)))
    if type(result) is int:
        return ["left", _nat(result)]
    if client.startswith("outbox"):
        return ["right", _input_wire(client, result)]
    return ["right", _tuple([_nat(result["action"]), _meta_wire(result["metadata"]),
        _sequence(list(map(_stage_wire, result["inserts"]))), _sequence(list(map(_natural, result["deletes"]))),
        _sequence(list(map(_row_wire, result["rows"]))), _header_wire(result["header"]),
        _context_wire(result["context"], bound=True), _box_wire(result["outbox"])])]


def _row(id=0, payload=None):
    return dict(id=id, payload=[7, 9, 4102444800, 0, id % 2] if payload is None else list(payload))


def _key(q=9):
    # Opaque immutable bytes contain the operation key, row, decoded-argument
    # byte encoding and historical result; no result is recomputed by migration.
    return dict(table=_text("Records"), transition=_text("take"), params=[q],
                immutable=_text("key=old-operation;row=0;result={units:11};") + list(q.to_bytes(8, "big", signed=True)))


def _base(ids, source=(), phase=0, cursor=None, initialized=True):
    m = _metadata(ids["signature"], phase, cursor, int(initialized))
    return dict(header=[ids["current"] if phase == 1 else ids["active"] if initialized else ids["initial"], 0],
                history=[[0], [0]], metadata=m, catalog=[deepcopy(m)] if initialized else [],
                source=deepcopy(list(source)), staged=[], keys=[_key()], outbox=dict(layout=0, events=[]))


def fixtures(ids):
    cases = []
    def add(name, client, data, **extra):
        cases.append(dict(name=name, client=client, data=deepcopy(data), **extra))
    def prep(name, d):
        add(name, "prepare", d)
    for n in (-2**63, -1, 0, 1, 2**63 - 1, 2**64, 2**256):
        add("signed_id_" + ("negative_" + str(-n) if n < 0 else str(n)), "checkedId", n)
    for p in ([0, 0, 0, 0, 0], [1000000, 1000000, 4102444800, 1, 1]):
        add("validate_boundary_" + str(p[4]), "validate", p)
        add("named_enum_map_" + str(p[4]), "map", p)
    for slot, bound in enumerate((1000000, 1000000, 4102444800, 1, 1)):
        p = [7, 9, 20, 0, 0]
        p[slot] = bound + 1
        add("invalid_field_" + str(slot), "validate", p)
        d = _base(ids, [_row(payload=p)])
        prep("invalid_conversion_" + str(slot), d)
    for client in ("install", "installCompleted", "installTwo"):
        add(client, client, None)
    initial = _base(ids, initialized=False)
    prep("initialize", initial)
    for layout, events in ((1, []), (2, []), (0, [_text("undeclared-event")])):
        d = deepcopy(initial)
        d["outbox"] = dict(layout=layout, events=events)
        prep("records_reject_undeclared_box_" + str(layout), d)
    for field, value in (("signature", [999]), ("phase", 9), ("presence", 2)):
        d = _base(ids)
        d["metadata"][field] = value
        d["catalog"] = [deepcopy(d["metadata"])]
        prep("metadata_" + field, d)
    for label, mutate in (
            ("history", lambda d: d["history"].__setitem__(1, [1, 120])),
            ("schema", lambda d: d["header"][0].append(999)),
            ("version", lambda d: d["header"].__setitem__(1, 1)),
            ("extra_catalog", lambda d: d["catalog"].append(_metadata(ids["signature"]))),
            ("wrong_transition", lambda d: d["keys"][0].__setitem__("transition", _text("unknown"))),
            ("wrong_table", lambda d: d["keys"][0].__setitem__("table", _text("Other"))),
            ("missing_argument", lambda d: d["keys"][0].__setitem__("params", [])),
            ("extra_argument", lambda d: d["keys"][0].__setitem__("params", [0, 1])),
            ("negative_argument", lambda d: d["keys"].__setitem__(0, _key(-1))),
            ("large_argument", lambda d: d["keys"].__setitem__(0, _key(1000001)))):
        d = deepcopy(initial)
        mutate(d)
        prep("init_reject_" + label, d)
    for q in (0, 1000000):
        d = deepcopy(initial); d["keys"] = [_key(q)]
        prep("init_key_bound_" + str(q), d)
    for n in (0, 1, 127, 128, 129):
        prep("backfill_" + str(n), _base(ids, [_row(i * 2) for i in reversed(range(n))]))
    for label, catalog in (("missing", []), ("duplicate", [_metadata(ids["signature"])] * 2),
                           ("wrong_signature", [_metadata([999])]), ("wrong_cursor", [_metadata(ids["signature"], cursor=10)])):
        d = _base(ids); d["catalog"] = catalog
        prep("catalog_" + label, d)
    matched = _base(ids, [_row(0), _row(4)], cursor=4)
    matched["staged"] = list(map(_stage, matched["source"]))
    prep("exact_cutover", matched)
    d = deepcopy(matched); d["source"].append(_row(0)); prep("duplicate_source_id", d)
    d = deepcopy(matched); d["staged"].append(deepcopy(d["staged"][0])); prep("duplicate_staged_id", d)
    d = deepcopy(matched); d["staged"][0]["new"][4] = d["staged"][0]["old"][4]; prep("wrong_named_conversion", d)
    d = deepcopy(matched); d["staged"][0]["new"][1] = 1000001; prep("target_constraint", d)
    d = deepcopy(matched); d["keys"][0]["params"] = [1000001]; prep("cutover_protected_key", d)
    d = deepcopy(matched); d["staged"].pop(); prep("missing_staged_refresh", d)
    d = deepcopy(matched); d["source"].pop(); prep("deleted_source_cleanup", d)
    d = deepcopy(matched); d["source"][0]["payload"][1] = 13; prep("below_cursor_changed", d)
    d = deepcopy(matched); d["source"].append(_row(1)); prep("below_cursor_inserted", d)
    d = _base(ids, cursor=1000); d["staged"] = [_stage(_row(i)) for i in range(129)]
    prep("obsolete_cap_129", d)
    d = _base(ids, [_row(i) for i in range(129)], cursor=1000)
    prep("refresh_cap_129", d)
    for label, mutate in (("ok", lambda d: None),
                           ("leftover", lambda d: d["staged"].append(_stage(_row()))),
                           ("old_schema", lambda d: d["header"].__setitem__(0, ids["active"]))):
        d = _base(ids, phase=1); mutate(d); prep("per_table_done_" + label, d)
    complete = dict(header=[ids["current"], 0], catalog=[_metadata(ids["signature"], phase=1)], staged=[])
    add("global_complete", "completed", complete)
    for label, mutate in (("missing", lambda d: d["catalog"].clear()),
                           ("duplicate", lambda d: d["catalog"].append(deepcopy(d["catalog"][0]))),
                           ("active", lambda d: d["catalog"][0].__setitem__("phase", 0)),
                           ("signature", lambda d: d["catalog"][0].__setitem__("signature", [999])),
                           ("presence", lambda d: d["catalog"][0].__setitem__("presence", 0)),
                           ("staged", lambda d: d["staged"].append(_stage(_row()))),
                           ("schema", lambda d: d["header"].__setitem__(0, ids["active"])),
                           ("version", lambda d: d["header"].__setitem__(1, 1))):
        d = deepcopy(complete); mutate(d); add("global_reject_" + label, "completed", d)
    two = dict(header=[ids["two_schema"], 0], catalog=[_metadata(ids["signature"], 1), _metadata(ids["second"], 1)], staged=[])
    add("two_tables_complete", "completedTwo", two, scope="generic catalog only, not Records source")
    for label, mutate in (("first_only", lambda d: d["catalog"].pop()),
                           ("second_active", lambda d: d["catalog"][1].__setitem__("phase", 0)),
                           ("reversed", lambda d: d["catalog"].reverse()),
                           ("staged", lambda d: d["staged"].append(None))):
        d = deepcopy(two); mutate(d); add("two_tables_reject_" + label, "completedTwo", d,
                                        scope="generic catalog only, not Records source")
    box = dict(header=[ids["legacy_box"], 0], history=[[0], [0]], outbox=dict(layout=1, events=[]))
    for client in ("outbox", "outboxWithTables", "outboxUndeclared"):
        add(client + "_empty", client, box)
    for delivered in (0, 1):
        d = deepcopy(box); d["outbox"]["events"] = [_text(f"event=old;payload=complete;delivered={delivered};no_producer_or_source")]
        add("legacy_nonempty_" + str(delivered), "outbox", d)
    for label, mutate in (("history", lambda d: d["history"].__setitem__(1, [1, 120])),
                           ("version", lambda d: d["header"].__setitem__(1, 1)),
                           ("schema", lambda d: d["header"][0].append(999)),
                           ("layout", lambda d: d["outbox"].__setitem__("layout", 0))):
        d = deepcopy(box); mutate(d); add("outbox_reject_" + label, "outbox", d)
    d = deepcopy(box); d["header"][0] = ids["current_box"]; d["outbox"] = dict(layout=2, events=[
        _text("event=current;payload=complete;delivered=1;producer_subject=7;producer_tenant=2;source_rows=[Records:0]")])
    add("current_outbox_provenance_unchanged", "outbox", d)
    for code in (0, 1, 2, 3, 99):
        add("commit_observation_" + str(code), "resolve", code)
    # Data after the first node is populated ONLY by decoding the exact-budget
    # native predecessor output. No expected fixture is substituted for a state.
    add("chain_initialize", "prepare", _base(ids, [_row(i * 2) for i in reversed(range(129))], initialized=False),
        chain=True, action=0)
    previous = "chain_initialize"
    for name, action, mutation in (("chain_backfill128", 1, None), ("chain_backfill1", 1, None),
                                   ("chain_delete_stale", 2, "concurrent_changes"),
                                   ("chain_refresh", 3, None), ("chain_cutover", 4, None),
                                   ("chain_per_table_done", 5, None)):
        add(name, "prepare", None, chain=True, state_from=previous, action=action, mutation=mutation)
        previous = name
    add("chain_global_complete", "completed", None, state_from=previous, global_from=True)
    return cases


def _unpair(value, count):
    fields = []
    for _ in range(count - 1):
        if not isinstance(value, list) or len(value) != 3 or value[0] != "pair":
            raise ValueError("malformed product observation")
        fields.append(value[1]); value = value[2]
    return fields + [value]


def _items(value):
    rows = []
    while value != ["roll", ["left", "unit"]]:
        if value[0] != "roll" or value[1][0] != "right":
            raise ValueError("malformed sequence observation")
        head, value = _unpair(value[1][1], 2)
        rows.append(head)
    return rows


def _number(value):
    if value == ["left", "unit"]:
        return 0
    if value[0] != "right":
        raise ValueError("malformed binary natural")
    value = value[1]
    n, place = 0, 1
    while value != ["roll", ["left", "unit"]]:
        bit, value = _unpair(value[1][1], 2)
        if bit not in (["left", "unit"], ["right", "unit"]):
            raise ValueError("malformed binary digit")
        n += int(bit[0] == "left") * place
        place *= 2
    return n + place


def _decode_identity(value):
    values = _items(value)
    if any(v[0] != "nat" or type(v[1]) is not int for v in values):
        raise ValueError("malformed identity")
    return [v[1] for v in values]


def _decode_metadata(value):
    presence, signature, phase, cursor = _unpair(value, 4)
    return _metadata(_decode_identity(signature), _number(phase),
                     None if cursor == ["left", "unit"] else _number(cursor[1]), _number(presence))


def _decode_payload(value):
    return list(map(_number, _unpair(value, 5)))


def _decode_row(value):
    id, payload = _unpair(value, 2)
    return dict(id=_number(id), payload=_decode_payload(payload))


def _decode_stage(value):
    id, old, new = _unpair(value, 3)
    return dict(id=_number(id), old=_decode_payload(old), new=_decode_payload(new))


def apply_observed(before, value):
    """Explicit model adapter applied to ACTUAL native result; not SQLite commit."""
    if value[0] != "right":
        raise ValueError("cannot apply rejected migration")
    action, metadata, inserts, deletes, rows, header, context, box = _unpair(value[1], 8)
    if action[0] != "nat" or action[1] not in range(6):
        raise ValueError("unknown proposal action")
    if not _equal(context, _context_wire(before, bound=True)):
        raise ValueError("proposal changed protected catalog/key/result context")
    after = deepcopy(before)
    after["metadata"] = _decode_metadata(metadata)
    schema, version = _unpair(header, 2)
    after["header"] = [_decode_identity(schema), _number(version)]
    layout, events = _unpair(box, 2)
    after["outbox"] = dict(layout=_number(layout), events=list(map(_decode_identity, _items(events))))
    removed = set(map(_number, _items(deletes)))
    updated = list(map(_decode_stage, _items(inserts)))
    retained = [s for s in after["staged"] if s["id"] not in removed and s["id"] not in {r["id"] for r in updated}]
    after["staged"] = retained + updated
    if action[1] == 4:
        after["source"] = list(map(_decode_row, _items(rows)))
        after["staged"] = []
    after["catalog"] = [deepcopy(after["metadata"])]
    return action[1], after


def check_evolution(root, output, lean, environment, manifest, execute, require):
    """Same callbacks as check_retention/storage/work; caller owns environment.

    execute(name, argv, timeout=...) retains original stdout/stderr and returns a
    receipt with returncode. require(condition, message) aborts on false. All
    compilation/execution belongs to this explicit helper invocation, not import.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "evolution"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    ids = identities(root)
    rows = fixtures(ids)
    report = dict(sources={}, artifacts={}, receipts={}, programs=[], completed=False,
        fixture_count=len(rows), planned_case_count=len(rows) * len(BUDGET_MODES), passed_case_count=0,
        scope="actual P0 certified Records preparation plus generic all-table catalog and separate outbox-only clients; finite native agreement, not SQLite refinement",
        cost_units="exact CEK steps and cumulative logical cells; not physical allocations",
        remaining_premises=[
            "Authenticated complete snapshot of ALL schema objects, migration/staging rows, operation keys/argument bytes/results and events under one IMMEDIATE writer lock; omitted objects/rows are not authenticated by P0.",
            "Injective length-prefixed identities bind complete DDL and source declaration values, not hashes. Production runtime signature regeneration/decoding and correspondence to this canonical source descriptor remain adapter obligations.",
            "This concrete schema fixture uses the exact no-history-table object set and no outbox on Records. Optional HISTORY_SQL object admission is a production adapter obligation; history values are checked for exact equality, never authenticated by a wire claim.",
            "Key argument decoding must be exact signed-i64 big-endian, reject malformed lengths, and retain full immutable key/result bytes. Only source-declared take(q:Units) is accepted; no enum argument signature is exposed or attested.",
            "Each negative signed field/ID must be rejected through checkedId before constructing a natural payload; SQLite signed-i64 ingress bounds are external, pure binary naturals are not artificially capped.",
            "Records has no declared UNIQUE/FK constraints beyond primary-key uniqueness. Generic second-table completion checks only a metadata catalog, not a second Records table or a verified cross-table migration.",
            "Source/staged rows must satisfy actual SQLite uniqueness and primary-key insertion semantics. P0 proposals alone do not prove successful SQL INSERT, constraint execution, or complete schema replacement.",
            "Applying decoded native proposals in this corpus is an explicit atomic-adapter assumption. Real metadata/staging/schema/version/outbox writes must commit atomically; truthful acknowledgement evidence is required. Unknown/failed commits cannot claim persistence.",
            "Current event provenance is preserved as full opaque event encodings, not reconstructed or authenticated here. Nonempty legacy outboxes (including delivered events) are refused.",
            "Lean/C reference compiler, generated Rust, BigUint, runtime, renderer and toolchain refinement remain conditional. No finite corpus proves universal native refinement or production SQLite safety. Retain migration_smoke and negative source/proof suites.",
        ], cases=[dict(name=r["name"] + "_" + mode, fixture=r["name"], client=r["client"], mode=mode, status="pending")
                   for r in rows for mode in BUDGET_MODES])
    manifest["evolution_clients"] = report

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
        require(receipt["returncode"] == 0, "evolution command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "evolution command omitted JSON object: " + name)
        return value

    def perform():
        for relative in ("proofs/evolution_checks.py", "proofs/storage_checks.py", "proofs/value_checks.py",
                         "proofs/reference_build.py", "proofs/native_build.py", "proofs/lean-toolchain",
                         "bootstrap_support/evidence.py", "examples/evolution.ral", "tests/smoke/migration_smoke.py",
                         "runtime/src/evolution.rs", "runtime/src/lib.rs", "runtime/src/relational.rs"):
            freeze(relative)
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        for name in ("Cargo.toml", "Cargo.lock"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        (corpus / "runtime").mkdir()
        (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
        artifact(corpus / "runtime/Cargo.toml")
        pending, seen = ["Ral.EvolutionRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            compiled_source = output / (module.replace(".", "/") + ".lean")
            checkpoint()
            require(compiled_source.is_file() and compiled_source.read_bytes() == data,
                    "evolution compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        from proofs.reference_build import compile_reference
        report["reference_build"] = compile_reference(
            root, output, lean, "Ral.EvolutionRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch = {}, [], []
        for client in CLIENTS:
            emitted = json_command("evolution_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "evolution renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs"))
            report["programs"].append(dict(client=client, source_bytes=(corpus / (client + ".rs")).stat().st_size))
            modules.append((client, client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
        from proofs.native_build import stage_native_modules
        modules = stage_native_modules(corpus, modules, command, require, artifact,
                                       "evolution_native_modules")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock"):
            artifact(corpus / name)
        command("evolution_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "evolution native executable missing")
        artifact(binary)
        observed = {}
        worlds = directory / "worlds"
        worlds.mkdir()
        for index, row in enumerate(rows):
            client, name = row["client"], row["name"]
            report["active_fixture"] = name
            data = deepcopy(row["data"])
            if "state_from" in row:
                require(row["state_from"] in observed, "missing native predecessor: " + name)
                data = deepcopy(observed[row["state_from"]])
                if row.get("mutation") == "concurrent_changes":
                    data["source"] = [r for r in data["source"] if r["id"] != 4]
                    next(r for r in data["source"] if r["id"] == 0)["payload"][1] = 17
                    data["source"].append(_row(1))
                if row.get("global_from"):
                    data = {k: data[k] for k in ("header", "catalog", "staged")}
            expected_result = oracle(client, data, ids)
            expected = _expected_wire(client, expected_result)
            schema, value = schemas[client], _input_wire(client, data)
            path = worlds / (name + ".json")
            events = ["unit"] * (1 + index % 3)
            compact_save(path, dict(memory=[[schema["store"][0], value]], event="Unit", events=events))
            if "state_from" in row:
                compact_save(worlds / (name + "-observed-input.json"), data)
            cost = json_command("evolution_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "invalid positive evolution costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = worlds / (name + "-budgets.json")
            compact_save(budget_path, [[s, c] for _, s, c in budgets])
            reference_name = "evolution_models_" + name
            reference = json_command(reference_name, runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == 4, "evolution reference batch incomplete: " + name)
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                native_name = "evolution_native_" + case["name"]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_steps=steps, exact_cells=cells, world=str(path.relative_to(output)),
                            native_stdout=str((output / "commands" / native_name / "stdout").relative_to(output)),
                            reference_stdout=str((output / "commands" / reference_name / "stdout").relative_to(output)),
                            reference_index=mode_index)
                if "state_from" in row:
                    case["state_from_native_fixture"] = row["state_from"]
                    case["external_intervening_mutation"] = row.get("mutation")
                report["active_case"] = case["name"]
                checkpoint()
                native = json_command(native_name, [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
                require(_equal(native, models[mode_index]), "evolution native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(native.get("status") == "executed", "evolution execution status: " + case["name"])
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "pure evolution client changed whole world: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, dict(kind="success", type=schema["result"], value=expected,
                                                    memory=[value], events=events)),
                            "evolution independent oracle mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells),
                            "evolution exact credit mismatch: " + case["name"])
                    if row.get("chain") and mode == "exact":
                        action, state = apply_observed(data, observation["value"])
                        require(action == row["action"], "evolution chain action mismatch: " + name)
                        observed[name] = state
                        state_path = worlds / (name + "-observed-after.json")
                        compact_save(state_path, state)
                        case.update(observed_action=action, observed_after=str(state_path.relative_to(output)),
                                    atomic_application="explicit adapter premise, not a database commit")
                    if row.get("global_from"):
                        require(expected_result is True, "native chain did not reach global completion")
                    if client == "resolve" and data != 1:
                        require(observation["value"] != _nat(1), "unknown/failed commit claimed applied")
                else:
                    require(observation["kind"] == "resource" and observation["resource"] ==
                            ("steps" if mode == "short_steps" else "cells"),
                            "evolution budget boundary mismatch: " + case["name"])
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        report.pop("active_command", None)
        report.pop("active_fixture", None)

    compact_save(directory / "fixtures.json", rows)
    compact_save(directory / "identities.json", ids)
    checkpoint()
    try:
        perform()
    except Exception as error:
        report["failure"] = dict(type=type(error).__name__, message=str(error))
        for case in report["cases"]:
            if case["status"] == "running":
                case["status"] = "failed"
        checkpoint()
        raise
    checkpoint()
    return report
