"""Finite native/reference evidence for relational algorithms and collection clients.

Uses the existing proof-runner execute/require interface. Importing this module
runs no commands. Expected values are computed in Python from source operations;
only successfully observed native values may supply later chain state.
"""
from __future__ import annotations

from pathlib import Path
import base64
import json
import re

from bootstrap_support.evidence import digest, command_timeout
from proofs.native_build import stage_native_modules
from proofs.snapshot_checks import _binding, _bool, _current, _list, _nat, _pair, _row, _scalar
from proofs.storage_checks import _compact, _load_json, _equal

BUDGET_MODES = ("exact", "spare", "short_steps", "short_cells")
BYTE_CAP = 8 * 1024 * 1024
MIN_I64, MAX_I64 = -(1 << 63), (1 << 63) - 1
DENIED = ["left", "unit"]


def _some(value):
    return ["right", value]


def _fixed(n, width):
    if type(n) is not int or not 0 <= n < 1 << width:
        raise ValueError("fixed field outside declared width")
    result = "unit"
    for bit in range(width):
        result = _pair(_bool(bool(n & (1 << bit))), result)
    return result


def _word(n):
    if type(n) is not int or not MIN_I64 <= n <= MAX_I64:
        raise ValueError("signed source value outside i64")
    bits = n if n >= 0 else n + (1 << 64)
    return _list([_bool(bool(bits & (1 << bit))) for bit in reversed(range(64))])


def _key(n):
    if not MIN_I64 <= n <= MAX_I64:
        raise ValueError("signed key outside i64")
    return _fixed(n + (1 << 63), 64)


def _checked_sum(values, lower=MIN_I64, upper=MAX_I64):
    total = 0
    for value in values:
        total += value
        if not MIN_I64 <= total <= MAX_I64 or not lower <= total <= upper:
            return None
    return total if lower <= total <= upper else None


def _scalar_row(row):
    return _pair(_item(row),
                 _pair(_nat(row.get("used", 2)), _pair(_nat(row.get("limit", 8)),
                       _list([_nat(key) for key in row.get("sources", [])]))))


def _item(row):
    return _pair(_fixed(row["id"], 63), _pair(_word(row["amount"]),
        _fixed(row.get("padding_length", 0), 24)))


def _source_json(row):
    """Actual compact source JSON, not the P0 fixture's tagged representation.

    The scalar client's Text subset has an exact run-length representation:
    padding_length denotes that many ASCII 'x' characters, without truncation.
    This permits real 8MiB serializer boundaries without 8M interpreter nodes.
    """
    return json.dumps({"id": row["id"], "amount": row["amount"],
        "padding": "x" * row.get("padding_length", 0)}, ensure_ascii=False,
        separators=(",", ":"), sort_keys=True).encode("utf-8")


def _serialized_total(rows):
    return sum(len(_source_json(row)) for row in rows)


def _materialize(rows, *, cardinality="many", filtered=False):
    """Independent source filter/order/sentinel/checked-sum/actual-JSON oracle."""
    selected = sorted((r for r in rows if not filtered or r["id"] == 2), key=lambda r: r["id"])
    if len(selected) > 1000:
        return DENIED
    if cardinality != "many" and (len(selected) > 1 or cardinality == "one" and not selected):
        return DENIED
    if any(not 0 <= r.get("used", 2) <= r.get("limit", 8) <= 100 for r in selected):
        return DENIED
    total = _checked_sum(r["amount"] for r in selected)
    if total is None or _serialized_total(selected) > BYTE_CAP:
        return DENIED
    return _some(_pair(_binding(), _pair(_list([_item(r) for r in selected]),
        _pair(_list([_nat(k) for r in selected for k in r.get("sources", [])]),
              _pair(_nat(len(selected)), _some(_word(total)))))))


def _page(content, items, offset, limit):
    aggregate = content[2][2][2]
    following = _some(_nat(offset + limit)) if offset + limit < len(items) else DENIED
    return _pair(_list(items[offset:offset + limit]),
                 _pair(_nat(len(items)), _pair(aggregate, following)))


def fixtures():
    rows = []

    def add(name, client, value, expected, **metadata):
        rows.append(dict(name=name, client=client, value=value, expected=expected, **metadata))

    def mat(name, values, client="materialize", **options):
        expected = _materialize(values, **options)
        add(name, client, _pair(_binding(), _list([_scalar_row(row) for row in values])), expected,
            source_rows=values, serialized_object_bytes=[len(_source_json(row)) for row in values],
            scalar_text_representation="padding_length decodes to exactly that many ASCII x characters")
        return expected

    base = [dict(id=3, amount=7, sources=[13, 203]), dict(id=1, amount=-5, sources=[11, 201]),
            dict(id=2, amount=3, sources=[12, 202])]
    base_result = mat("materialize-origin", base)
    malformed_item = _pair(_fixed(1, 63), _pair(_list([]), _fixed(0, 24)))
    add("json-invalid-word-width", "scalar-json-size", malformed_item, _scalar((1 << 64) - 1))
    add("materialize-invalid-word-width", "materialize", _pair(_binding(),
        _list([_pair(malformed_item, _pair(_nat(2), _pair(_nat(8), _list([]))))])), DENIED)
    mat("filter-exact-id", base, "materialize-filter", filtered=True)
    mat("invalid-selected-invariant", [dict(id=1, amount=1, used=9, limit=8)])
    mat("invalid-filtered-away", [dict(id=1, amount=1, used=9, limit=8), dict(id=2, amount=4)],
        "materialize-filter", filtered=True)
    for count in (0, 1, 1000, 1001, 1002):
        values = [dict(id=i, amount=1, sources=[i]) for i in range(count)]
        mat(f"materialize-cardinality-{count}", values)
    for kind in ("optional", "one"):
        for count in (0, 1, 2):
            mat(f"{kind}-{count}", [dict(id=i, amount=i) for i in range(count)],
                "materialize-" + kind, cardinality=kind)
    for name, count, size in (
        ("bytes-exact", 1, BYTE_CAP),
        ("bytes-over", 1, BYTE_CAP + 1),
        ("bytes-two-exact", 2, BYTE_CAP // 2),
        ("bytes-three-over", 3, BYTE_CAP // 2),
    ):
        values = [dict(id=i, amount=1) for i in range(count)]
        for row in values:
            row["padding_length"] = size - len(_source_json(row))
        mat(name, values)
        add(name + "-size", "scalar-json-size", _item(values[0]),
            _scalar(len(_source_json(values[0]))), serialized_object_bytes=len(_source_json(values[0])))
    for name, row in (
        ("json-id-decimal-boundary", dict(id=10, amount=9)),
        ("json-signed-decimal-boundary", dict(id=99, amount=-10)),
        ("json-max-integer-width", dict(id=MAX_I64, amount=MAX_I64)),
        ("json-min-signed-width", dict(id=0, amount=MIN_I64)),
    ):
        mat(name, [row])
        add(name + "-size", "scalar-json-size", _item(row),
            _scalar(len(_source_json(row))), serialized_object_bytes=len(_source_json(row)))
    for name, values in (
        ("aggregate-overflow-cancel", [MAX_I64, 1, -1]),
        ("aggregate-underflow-cancel", [MIN_I64, -1, 1]),
        ("aggregate-valid-cancel", [MAX_I64, -1, 1]),
    ):
        mat(name, [dict(id=i, amount=value) for i, value in enumerate(values)])

    # These structures are independent expected results ONLY. Inputs below carry
    # None at chain slots, replaced exclusively from actual native observations.
    content = base_result[1]
    ordered_items = [_item(r) for r in sorted(base, key=lambda r: r["id"])]
    source_keys = [11, 201, 12, 202, 13, 203]
    facts = [_row() for _ in source_keys]
    current = lambda **kwargs: _current(keys=source_keys, sources=facts, **kwargs)

    def create(name, limit=1, allowed=True, active=0, now=5, live=None):
        expected = (_some(_pair(_pair(_scalar(now + 86400), content), _page(content, ordered_items, 0, limit)))
                    if allowed else DENIED)
        add(name, "create", _pair(current(now=now) if live is None else live,
            _pair(_scalar(_serialized_total(base)), _pair(_nat(active), _pair(_nat(limit), None)))), expected,
            chain={"origin": "materialize-origin", "extract": [1], "insert": [2, 2, 2, 2]})

    create("create-observed-materialization")
    for limit in (0, 1, 100, 101):
        create(f"create-page-{limit}", limit=limit, allowed=1 <= limit <= 100)
    create("create-active-full", active=100, allowed=False)
    revoked = [_row() for _ in source_keys]; revoked[-1] = _row(policy=False)
    create("create-revoked-offpage-joined-source", live=_current(keys=source_keys, sources=revoked), allowed=False)
    create("create-incomplete-provenance-facts", live=_current(keys=source_keys, sources=facts[:-1]), allowed=False)

    # This is the actual library composition, not merely a chain reconstructed
    # by the fixture runner. The separate observed-state cases above remain.
    pipeline_context = lambda live: _pair(live, _pair(_nat(0), _nat(1)))
    add("pipeline-source", "pipeline", _pair(pipeline_context(current()),
        _list([_scalar_row(row) for row in base])),
        _some(_pair(_pair(_scalar(86405), content), _page(content, ordered_items, 0, 1))))
    add("pipeline-offpage-joined-denied", "pipeline", _pair(
        pipeline_context(_current(keys=source_keys, sources=revoked)),
        _list([_scalar_row(row) for row in base])), DENIED)
    add("pipeline-invalid-selected-row", "pipeline", _pair(pipeline_context(current()),
        _list([_scalar_row(dict(id=1, amount=1, used=9, limit=8))])), DENIED)
    add("continue-observed-pipeline", "continue", _pair(
        current(now=6), _pair(None, _pair(_nat(1), _pair(_nat(1), _nat(1))))),
        _some(_pair(_pair(_scalar(86405), content), _page(content, ordered_items, 1, 1))),
        chain={"origin": "pipeline-source", "extract": [1, 1], "insert": [2, 1]})

    saved = _pair(_scalar(86405), content)

    def continuation(name, *, allowed=True, live=None, offset=1, limit=1, quotient=1):
        expected = _some(_pair(saved, _page(content, ordered_items, offset, limit))) if allowed else DENIED
        add(name, "continue", _pair(current(now=6) if live is None else live,
            _pair(None, _pair(_nat(offset), _pair(_nat(limit), _nat(quotient))))), expected,
            chain={"origin": "create-observed-materialization", "extract": [1, 1], "insert": [2, 1]})

    continuation("continue-observed-snapshot")
    continuation("continue-offpage-joined-revoked", live=_current(now=6, keys=source_keys, sources=revoked), allowed=False)
    continuation("continue-incomplete-facts", live=_current(now=6, keys=source_keys, sources=facts[:-1]), allowed=False)
    continuation("continue-key-substitution", live=_current(now=6, keys=source_keys[:-1] + [999], sources=facts), allowed=False)
    continuation("continue-revoked-session", live=current(now=6, session=False), allowed=False)
    continuation("continue-expired", live=current(now=86405), allowed=False)
    continuation("continue-binding-change", live=current(now=6, binding=_binding(query=(9,))), allowed=False)
    continuation("continue-frozen-payload", live=current(now=7))
    for limit in (0, 1, 100, 101):
        continuation(f"continue-page-{limit}", offset=0, limit=limit, quotient=0, allowed=1 <= limit <= 100)

    # Also connect the original 1000-row materialization to production paging.
    big = [dict(id=i, amount=1, sources=[i]) for i in range(1000)]
    big_content = _materialize(big)[1]
    big_items = [_item(r) for r in big]
    big_keys = list(range(1000))
    big_current = _current(keys=big_keys, sources=[_row() for _ in big])
    big_saved = _pair(_scalar(86405), big_content)
    add("create-observed-1000", "create", _pair(big_current,
        _pair(_scalar(_serialized_total(big)), _pair(_nat(0), _pair(_nat(100), None)))),
        _some(_pair(big_saved, _page(big_content, big_items, 0, 100))),
        chain={"origin": "materialize-cardinality-1000", "extract": [1], "insert": [2, 2, 2, 2]})
    add("continue-observed-1000-final", "continue", _pair(
        _current(now=6, keys=big_keys, sources=[_row() for _ in big]),
        _pair(None, _pair(_nat(900), _pair(_nat(100), _nat(9))))),
        _some(_pair(big_saved, _page(big_content, big_items, 900, 100))),
        chain={"origin": "create-observed-1000", "extract": [1, 1], "insert": [2, 1]})

    for name, client, values, capacity, count_max in (
        ("group-source", "group", [3, -1, 3, 2], 5, 5),
        ("group-empty", "group", [], 5, 5),
        ("group-distinct-exact", "group", [-2, -1, 0, 1, 2], 5, 5),
        ("group-distinct-over", "group", [-2, -1, 0, 1, 2, 3], 5, 5),
        ("group-count-exact", "group", [1] * 5, 5, 5),
        ("group-count-over", "group", [1] * 6, 5, 5),
        ("group-small-source", "group-small", [1, 1, 0, 1, 0], 2, 5),
        ("group-small-over", "group-small", [0, 1, 2], 2, 5),
        ("group-count-nominal", "group-count", [1, 1], 5, 1),
        ("group-signed-extremes", "group", [MAX_I64, MIN_I64, MAX_I64], 5, 5),
    ):
        counts = {key: values.count(key) for key in set(values)}
        expected = DENIED if len(counts) > capacity or any(n > count_max for n in counts.values()) else _some(
            _list([_pair(_key(key), _nat(counts[key])) for key in sorted(counts)]))
        add(name, client, _list([_key(x) for x in values]), expected)

    def merge(name, left, right, capacity=5, client="merge"):
        valid = all(a[0] < b[0] for entries in (left, right) for a, b in zip(entries, entries[1:]))
        right_map = dict(right)
        joined = [(key, a, right_map[key]) for key, a in left if key in right_map]
        expected = DENIED if not valid or len(joined) > capacity else _some(_list([
            _pair(_key(key), _pair(_word(a), _word(b))) for key, a, b in joined]))
        entries = lambda xs: _list([_pair(_key(key), _word(value)) for key, value in xs])
        add(name, client, _pair(entries(left), entries(right)), expected)

    merge("merge-source", [(1, 3), (2, 4)], [(2, 1), (3, -1)])
    merge("merge-empty", [], [(2, 1)])
    merge("merge-disjoint", [(-2, -5), (0, 1)], [(1, 3), (2, 4)])
    merge("merge-negative-key", [(-2, -5), (0, 1)], [(-2, 3), (2, 4)])
    merge("merge-left-duplicate", [(1, 2), (1, 3)], [(1, 4)])
    merge("merge-right-duplicate", [(1, 2)], [(1, 4), (1, 5)])
    merge("merge-unsorted", [(2, 2), (1, 3)], [(1, 4)])
    merge("merge-out-exact", [(i, i) for i in range(5)], [(i, -i) for i in range(5)])
    merge("merge-out-over", [(i, i) for i in range(6)], [(i, -i) for i in range(6)])
    merge("merge-zero-reject", [(2, 4)], [(2, 1)], 0, "merge-zero")
    for name, values in (
        ("fold-source", [-5, 3, 1]), ("fold-empty", []), ("fold-max", [MAX_I64]),
        ("fold-min", [MIN_I64]), ("fold-overflow-cancel", [MAX_I64, 1, -1]),
        ("fold-underflow-cancel", [MIN_I64, -1, 1]), ("fold-safe-cancel", [MAX_I64, -1, 1]),
    ):
        total = _checked_sum(values)
        add(name, "fold", _list([_word(x) for x in values]), DENIED if total is None else _some(_word(total)))
    add("fold-invalid-width", "fold", _list([_list([])]), DENIED)
    for name, values in (("nominal-fold-source", [-5, 3, 1]), ("nominal-fold-bound", [100]),
                         ("nominal-fold-outside", [101]), ("nominal-fold-intermediate", [MAX_I64, 1, -MAX_I64]),
                         ("nominal-prefix-overflow-cancellation", [100, 1, -1]),
                         ("nominal-prefix-underflow-cancellation", [-100, -1, 1]),
                         ("nominal-safe-cancellation", [100, -1, 1]), ("nominal-empty", [])):
        total = _checked_sum(values, -100, 100)
        add(name, "fold-range", _list([_word(x) for x in values]),
            DENIED if total is None else _some(_word(total)))
    for name, values in (("nominal-positive-exact", [5]), ("nominal-positive-empty", []),
                         ("nominal-positive-zero-prefix", [0, 5]), ("nominal-positive-safe", [5, -4]),
                         ("nominal-positive-overflow-cancel", [10, 1, -1])):
        total = _checked_sum(values, 1, 10)
        add(name, "fold-positive", _list([_word(x) for x in values]),
            DENIED if total is None else _some(_word(total)))

    for subject, tenant in ((1, 10), (2, 10), (1, 11), (0, 0), (MAX_I64, MAX_I64)):
        add(f"owner-tenant-{subject}-{tenant}", "owner-tenant",
            _pair(_fixed(subject, 63), _fixed(tenant, 63)), _bool(subject == 1 and tenant == 10))

    rows.extend(typed_fixtures())
    return rows


def _decode_octets(value):
    result = bytearray()
    while value[1][0] == "right":
        node = value[1][1]
        result.append(node[1][1])
        value = node[2]
    return bytes(result)


def _source_detail(value):
    return {"label": _decode_octets(value[1]).decode("utf-8"),
        "bytes": base64.b64encode(_decode_octets(value[2][1])).decode("ascii"),
        "used": value[2][2][1][1], "limit": value[2][2][2][1]}


def _typed_source_projection(link, document):
    state = document[3]
    state_value = ({"case": "Pending"} if state[0] == "left"
        else {"case": "Ready", "value": _source_detail(state[1])})
    return {"a.id": link[0], "a.payload": base64.b64encode(link[2]).decode("ascii"),
        "b.detail": _source_detail(document[2]), "b.state": state_value}


def _json_bytes(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode("utf-8")


def typed_fixtures():
    """Decoded-source fixtures; canonical UTF8/octet ingress is external.

    Materialization checks admission and complete output, including invalid
    numeric rows for which the standalone size client's theorem does not apply.
    """
    byte_vector = lambda value: _list([_nat(n) for n in value])
    text = lambda value: byte_vector(value.encode("utf-8"))
    detail = lambda label, used=2, limit=8, payload=b"\x00\xff": _pair(
        text(label), _pair(byte_vector(payload), _pair(_nat(used), _nat(limit))))
    first, second = detail("café 🐈"), detail("more")
    documents = [(1, "first", first, DENIED), (2, "second", second, _some(second))]
    links = [(12, "second", b"\x01\x02"), (11, "first", b"\x01\x02")]
    encode_link = lambda row: _pair(_fixed(row[0], 63), _pair(text(row[1]), byte_vector(row[2])))
    encode_doc = lambda row: _pair(_fixed(row[0], 63), _pair(text(row[1]), _pair(row[2], row[3])))
    rows = []
    for name, lhs, rhs, expected in (
        ("detail-equal-nonascii", first, detail("café 🐈"), True),
        ("detail-different-text", first, second, False),
        ("detail-different-count", first, detail("café 🐈", 3), False),
    ):
        rows.append(dict(name=name, client="detail-equality", value=_pair(lhs, rhs), expected=_bool(expected)))

    def case(name, client, left=links, right=documents, allowed=True, materialized=True):
        joined = [(a, b) for a in left for b in right if a[1] == b[1]]
        raw = _pair(_list([encode_link(a) for a in left]), _list([encode_doc(b) for b in right]))
        if materialized:
            joined.sort(key=lambda pair: (pair[0][0], pair[1][0]))
            source_projection = [_typed_source_projection(a, b) for a, b in joined]
            serialized_lengths = [len(_json_bytes(value)) for value in source_projection]
            projected = [_pair(_fixed(a[0], 63), _pair(byte_vector(a[2]), _pair(b[2], b[3]))) for a, b in joined]
            expected = _some(_pair(_binding(), _pair(_list(projected),
                _pair(_list([]), _pair(_nat(len(joined)), _some(_word(len(joined)))))))) \
                if allowed and len(joined) <= 1000 and sum(serialized_lengths) <= BYTE_CAP else DENIED
            value = _pair(_binding(), raw)
        else:
            expected = _list([_pair(encode_link(a), encode_doc(b)) for a, b in joined])
            value = raw
        rows.append(dict(name=name, client=client, value=value, expected=expected,
            serialized_object_bytes=serialized_lengths if materialized else None,
            source_projection=source_projection if materialized else None))

    case("typed-foreign-join", "typed-join", materialized=False)
    case("typed-join-duplicates", "typed-join", left=links + [links[0]], materialized=False)
    case("typed-join-unmatched", "typed-join", left=links + [(13, "missing", b"x")], materialized=False)
    case("typed-link-materialize", "typed-declared")
    case("typed-source-id-tie", "typed-declared", left=[(11, "first", b"x")],
         right=[(9, "first", second, _some(second)), (1, "first", first, DENIED)])
    case("typed-detail-invalid", "typed-declared", right=[(1, "first", detail("bad", 9), DENIED)], allowed=False)
    case("typed-ready-invalid", "typed-declared", right=[(1, "first", first, _some(detail("bad", 9)))], allowed=False)
    for count in (100, 101, 1000):
        boundary = detail("numeric-boundary", used=count, limit=count)
        case(f"typed-detail-numeric-{count}", "typed-declared",
             right=[(1, "first", boundary, DENIED)], allowed=count <= 100)
        case(f"typed-ready-numeric-{count}", "typed-declared",
             right=[(1, "first", first, _some(boundary))], allowed=count <= 100)
    # These are canonical UTF8/octet sequences on both sides of the Detail
    # length invariant, not a new decoder or malformed-ingress guarantee.
    for count in (128, 129):
        for field, boundary in (
            ("text", detail("é" * 64 + ("x" if count == 129 else ""))),
            ("bytes", detail("byte-boundary", payload=bytes(range(count)))),
        ):
            case(f"typed-detail-{field}-{count}", "typed-declared",
                 right=[(1, "first", boundary, DENIED)], allowed=count <= 128)
            case(f"typed-ready-{field}-{count}", "typed-declared",
                 right=[(1, "first", first, _some(boundary))], allowed=count <= 128)
    escaped = detail("quote\" slash\\ newline\n control\x01")
    case("typed-json-escapes", "typed-declared", right=[(1, "first", escaped, _some(escaped))])
    for count in (0, 1, 2, 3, 4, 127, 128):
        case(f"typed-base64-size-{count}", "typed-declared",
            left=[(11, "first", bytes(range(count)))], right=[documents[0]])
    for name, link, document in (("unicode-pending", links[1], documents[0]),
                                ("ready", links[0], documents[1]),
                                ("escaped-ready", links[1], (1, "first", escaped, _some(escaped)))):
        projection = _pair(_fixed(link[0], 63), _pair(byte_vector(link[2]), _pair(document[2], document[3])))
        actual = _json_bytes(_typed_source_projection(link, document))
        rows.append(dict(name="typed-json-size-" + name, client="typed-json-size",
            value=projection, expected=_scalar(len(actual)), serialized_object_bytes=len(actual)))
    for client in ("typed-bad-order", "typed-bad-sum", "typed-empty-project", "typed-empty-order",
                   "typed-bad-alias", "typed-page-zero", "typed-page-over", "typed-no-edge"):
        case(client, client, allowed=False)
    case("typed-page-hundred", "typed-page-hundred")
    return rows


def check_relational_collections(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "relational-collections"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    cases = fixtures()
    report = dict(sources={}, artifacts={}, receipts={}, programs=[], cases=[], failures=[],
        fixture_count=len(cases), planned_case_count=len(cases) * len(BUDGET_MODES),
        scope="Imported P0 algorithms, independent decoded-source oracle and observed-state Snapshot composition; finite native evidence",
        policy=dict(rows=1000, sentinel=1001, bytes=BYTE_CAP, page=100, active=100, lifetime=86400),
        premises=[
            "SQL table input is complete/authentic and canonical source decoding is faithful.",
            "Scalar padding is an exact ASCII-x run-length Text subset; per-object byte lengths are independently measured from actual compact UTF8 source JSON, not asserted fixture constants.",
            "Source identities injectively encode table+row and current authority facts correspond to all identities in order.",
            "Typed cases cover label/bytes/Detail/State slices; full Decimal/BigInt decoding and omitted columns remain adapter duties.",
            "typed-declared composes the actual table join with the concrete source-certified client: model source coherence uses the mathematical projected JSON size on decoded/admissible, row-valid projections.",
            "Canonical UTF8/octet ingress remains external; invalid numeric/Detail-length rows test materialization rejection, not a universal standalone raw-projection sizing theorem.",
            "Compact UTF8 Python JSON supplies independent fixture byte lengths. Actual host serde_json correspondence remains an explicit canonical-codec agreement premise; separately recorded host checks are finite observations, not a universal serializer proof.",
            "Full backend refinement, durable publication and physical concurrency remain external.",
            "The pinned Lean/C reference compiler, generated Rust, renderer, native runtime and toolchains remain trusted execution boundaries; finite agreement is not universal native refinement.",
        ], cost_units="CEK steps/cumulative logical cells; not wall time, physical allocations or stack",
        physical_cost_risks=["Original 1000/1001 bounds retained despite insertion-sort and deep-value costs.",
            "Cost or native failure is recorded, never reclassified as acceptance or replaced with a smaller fixture."])
    manifest["relational_collection_clients"] = report
    pending = {row["name"] + "_" + mode for row in cases for mode in BUDGET_MODES}

    def save(path, value):
        path.write_text(_compact(value) + "\n", encoding="utf-8")

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def checkpoint():
        report["unexecuted_cases"] = sorted(pending)
        report["unexecuted_case_count"] = len(pending)
        report["completed_case_count"] = len(report["cases"])
        save(directory / "results.json", report)

    def failure(stage, reason):
        report["failures"].append(dict(stage=stage, reason=reason))
        checkpoint()

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data

    save(directory / "fixtures.json", cases)
    artifact(directory / "fixtures.json")
    checkpoint()
    for relative in ("proofs/relational_collection_checks.py", "proofs/snapshot_checks.py", "proofs/storage_checks.py",
                     "proofs/reference_build.py", "proofs/lean-toolchain", "bootstrap_support/evidence.py",
                     "runtime/src/relational.rs", "runtime/src/collection.rs", "examples/typed-relational.ral",
                     "examples/typed-collections.ral", "tests/smoke/typed_relational_smoke.py", "tests/smoke/typed_collections_smoke.py",
                     "tests/smoke/collection_content_smoke.py", "verification/verified-programming/G01/migration-inventory.json"):
        freeze(relative)
    freeze("proofs/native_build.py")
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    modules_pending, seen = ["Ral.RelationalCollectionRun"], set()
    while modules_pending:
        module = modules_pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/" + module.replace(".", "/") + ".lean")
        source = output / (module.replace(".", "/") + ".lean")
        require(source.is_file() and source.read_bytes() == data, "relational/collection compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            modules_pending.extend(name for name in imports.split() if name.startswith("Ral."))
    checkpoint()

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        if receipt.get("returncode") != 0:
            failure(name, "command failed; original receipt/stdout/stderr retained")
        return receipt

    def json_command(name, argv):
        if command(name, argv).get("returncode") != 0:
            return None
        try:
            value = _load_json((output / "commands" / name / "stdout").read_text())
        except (ValueError, OSError, RecursionError) as error:
            failure(name, str(error))
            return None
        if not isinstance(value, dict):
            failure(name, "command omitted JSON object")
            return None
        return value

    from proofs.reference_build import compile_reference
    report["reference_build"] = compile_reference(
        root, output, lean, "Ral.RelationalCollectionRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    schemas, modules, dispatch, lengths = {}, [], [], []
    for client in sorted({row["client"] for row in cases}):
        emitted = json_command("relcoll_emit_" + client, runner + ["--emit", client])
        if emitted is None:
            continue
        if emitted.get("status") != "compiled" or emitted.get("renderer_checked") is not True:
            failure("emit_" + client, "independent renderer checker rejected client")
            continue
        schemas[client] = emitted["schema"]
        name = "relcoll_" + client.replace("-", "_")
        (corpus / (name + ".rs")).write_text(emitted["program"])
        save(corpus / (name + ".json"), emitted["schema"])
        artifact(corpus / (name + ".rs")); artifact(corpus / (name + ".json"))
        lengths.append(len(emitted["program"]))
        report["programs"].append(dict(client=client, renderer_checked=True, source_bytes=len(emitted["program"].encode())))
        modules.append((name, name + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({name}::entry, include_str!("{name}.json"), &args[1..]),')
    modules = stage_native_modules(
        corpus, modules, command, require, artifact, "relcoll",
        recursion_limit=max(lengths, default=0) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths, default=0) + 256) + '"]\nuse ral_native_runtime as rt;\n' +
        '\n'.join(modules) + '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
        '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    built = command("relcoll_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                    str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    built = built.get("returncode") == 0 and binary.is_file()
    if built:
        artifact(binary)
    else:
        failure("native_build", "native executable unavailable; no native passes claimed")

    observed = {}
    for index, row in enumerate(cases):
        client, name = row["client"], row["name"]
        if client not in schemas:
            failure(name, "client emission unavailable")
            continue
        value = row["value"]
        chain = row.get("chain")
        if chain:
            if chain["origin"] not in observed:
                failure(name, "successful observed native origin unavailable: " + chain["origin"])
                continue
            retained = observed[chain["origin"]]
            for field in chain["extract"]:
                retained = retained[field]
            # Copy only the insertion path; retained native values and all
            # other fixture branches are read-only throughout subsequent runs.
            value = value.copy()
            destination = value
            for field in chain["insert"][:-1]:
                destination[field] = destination[field].copy()
                destination = destination[field]
            destination[chain["insert"][-1]] = retained
        schema = schemas[client]
        path = directory / "worlds" / (name + ".json")
        path.parent.mkdir(exist_ok=True)
        events = ["unit"] * (1 + index % 3)
        save(path, dict(memory=[[schema["store"][0], value]], event="Unit", events=events))
        artifact(path)
        cost = json_command("relcoll_cost_" + name, runner + ["--cost", client, str(path)])
        if cost is None:
            # Keep the original full pending corpus; no lower-limit fallback.
            break
        steps, cells = cost.get("steps"), cost.get("cells")
        if type(steps) is not int or type(cells) is not int or steps <= 0 or cells <= 0:
            failure(name, "cost omitted positive integer steps/cells")
            continue
        report.setdefault("costs", {})[name] = cost
        checkpoint()
        if not built:
            continue
        budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                   ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
        # Each independent budget observation gets the same command deadline
        # as native, rather than sharing a stricter aggregate reference timeout.
        for mode, supplied_steps, supplied_cells in budgets:
            label = name + "_" + mode
            native = json_command("relcoll_native_" + label,
                [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
            reference_name = "relcoll_reference_" + label
            reference = json_command(reference_name,
                runner + [client, str(path), str(supplied_steps), str(supplied_cells)])
            if native is None or reference is None:
                continue
            observation = native.get("observation", {})
            errors = []
            if not _equal(native, reference):
                errors.append("native/reference mismatch")
            if not _equal(observation.get("memory"), [value]) or observation.get("events") != events:
                errors.append("pure client changed world")
            if native.get("status") != "executed":
                errors.append("missing executed status")
            if mode in ("exact", "spare"):
                expected = dict(kind="success", type=schema["result"], value=row["expected"], memory=[value], events=events)
                if not _equal(observation, expected):
                    errors.append("independent source oracle mismatch")
                if (native.get("steps_left"), native.get("cells_left")) != (supplied_steps - steps, supplied_cells - cells):
                    errors.append("exact/spare budget credit mismatch")
            elif (observation.get("kind"), observation.get("resource")) != (
                    "resource", "steps" if mode == "short_steps" else "cells"):
                errors.append("exhausted budget boundary mismatch")
            report["cases"].append(dict(name=label, cost=cost, passed=not errors, chain=chain,
                native_stdout=str((output / "commands" / ("relcoll_native_" + label) / "stdout").relative_to(output)),
                reference_stdout=str((output / "commands" / reference_name / "stdout").relative_to(output))))
            pending.discard(label)
            if errors:
                failure(label, "; ".join(errors))
            elif mode == "exact" and not _equal(observation.get("value"), DENIED):
                observed[name] = observation["value"]
            checkpoint()
    checkpoint()
    require(not report["failures"] and not pending,
            "relational/collection acceptance incomplete/failed; see relational-collections/results.json and original receipts")
