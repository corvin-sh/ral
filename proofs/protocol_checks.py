"""Independent decoded-protocol/client-policy oracle and four-mode native corpus.

This is not a JSON/CBOR/URL/Base64 parser refinement claim. Original Rust wire
positive/negative tests remain mandatory. The exact decoder obligations below
are not replaced with success flags in the P0 library.
"""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence
from proofs.storage_checks import _compact, _load_json, _equal

COUNTER = "Counter{value:Count=Int[0,1000000];enabled:Bool;keyed add(delta:Count){require enabled:row.enabled;require room:delta<=1000000-row.value;set value=row.value+delta}}"
TYPED = "Documents{Count=Int[0,100];Label=Text[128];Payload=Bytes[128];Detail={label:Label,bytes:Payload,used:Count,limit:Count;invariant capacity:used<=limit};MaybeDetail=Option[Detail];Failure={Rejected,Missing};Outcome=Result[Detail,Failure];Message={Pending,Accepted(Detail),Failure(Failure)};fields={detail:Detail,optional:MaybeDetail,outcome:Outcome,message:Message};keyed replace(candidate:Detail,received:Outcome,update:MaybeDetail,status:Message){detail=match received{Ok(x)=>x,Err(_)=>candidate};optional=update;outcome=received;message=status}}"
MEDIA = ("application/json", "application/cbor", "application/base64+cbor", "application/x-www-form-urlencoded", "multipart/form-data")
ERROR_CODES = {
    "invalid_input": 400, "body_too_large": 413, "unsupported_media_type": 415,
    "method_not_allowed": 405, "not_found": 404, "not_acceptable": 406,
    "unauthorized": 401, "forbidden": 403, "invalid_row": 500,
    "invariant_violation": 500, "resource_exhausted": 503, "already_exists": 409,
    "key_conflict": 409, "guard_rejected": 409, "internal_error": 500,
    "database_busy": 503, "constraint_conflict": 409, "schema_mismatch": 500,
    "history_mismatch": 409, "outcome_unknown": 500, "request_cancelled": 499,
    "deadline_exceeded": 504, "not_ready": 503, "invalid_fence": 400,
}


def error_message(code):
    return {
        "outcome_unknown": "outcome unknown; inspect state before retrying",
        "deadline_exceeded": "request deadline exceeded",
        "request_cancelled": "request cancelled",
        "not_ready": "declared component not ready",
        "invalid_input": "request violates the declared input schema",
    }.get(code, "operation failed; inspect error code")


def declaration(version, table, transition, method, identity, fmt=0, limit=512, keyed=False, body=(), query=(), headers=()):
    return dict(version=version, table=table, transition=transition, method=method,
                identity=identity, format=fmt, limit=limit, keyed=keyed,
                body=list(body), query=list(query), headers=list(headers))


CONTRACTS = {}
for v, fmt in ((1, 0), (2, 3), (3, 4), (4, 1), (5, 0), (6, 0), (7, 2)):
    location = "query" if v == 5 else "header" if v == 6 else "body"
    identity = COUNTER + f";route add_v{v}{{method:POST;table:Counter;transition:add;version:{v};format:{MEDIA[fmt]};body_limit:512;{location} delta:Count}}"
    CONTRACTS[f"add{v}"] = declaration(v, "Counter", "add", "POST", identity, fmt, keyed=True,
        body=["delta"] if location == "body" else [], query=["delta"] if location == "query" else [],
        headers=["delta"] if location == "header" else [])
CONTRACTS["readCounter"] = declaration(1, "Counter", "", "GET", COUNTER + ";route read_v1{method:GET;table:Counter;version:1;format:application/json;body_limit:65536;stream}", limit=65536)
CONTRACTS["createCounter"] = declaration(1, "Counter", "", "POST", COUNTER + ";route create_v1{method:POST;table:Counter;version:1;format:application/json;body_limit:512;body value:Count,enabled:Bool}", body=["value", "enabled"])
for v, fmt in ((1, 0), (2, 1), (3, 3)):
    identity = TYPED + f";route replace_v{v}{{method:POST;table:Documents;transition:replace;version:{v};format:{MEDIA[fmt]};body_limit:2048;body candidate:Detail,received:Outcome,update:MaybeDetail,status:Message}}"
    CONTRACTS[f"replace{v}"] = declaration(v, "Documents", "replace", "POST", identity, fmt, 2048, True,
                                         body=["candidate", "received", "update", "status"])
CONTRACTS["createDocument"] = declaration(1, "Documents", "", "POST", TYPED + ";route create_v1{method:POST;table:Documents;version:1;format:application/json;body_limit:2048;body detail:Detail,optional:MaybeDetail,outcome:Outcome,message:Message}", limit=2048, body=["detail", "optional", "outcome", "message"])
CONTRACTS["readDocument"] = declaration(1, "Documents", "", "GET", TYPED + ";route read_v1{method:GET;table:Documents;version:1;format:application/json;body_limit:65536}", limit=65536)
CONTRACTS["move"] = declaration(1, "T", "move", "POST", "T{stock:Units=Int[0,10];keyed move(q:Units){require enough:row.stock>=q;set stock=row.stock-q}};route move_v1{method:POST;table:T;transition:move;version:1;format:application/json;body_limit:65536;query q:Units}", limit=65536, keyed=True, query=["q"])
ROUTES = [CONTRACTS[name] for name in ("createCounter", "readCounter", "add1", "add2", "add3", "add4", "add5", "add6", "add7", "createDocument", "readDocument", "replace1", "replace2", "replace3", "move")]
CLIENTS = ("select", *CONTRACTS, "detail", "response", "text", "bytes", "dispatch", "lifecycle", "deadline", "retry", "attempts")


def byte_values(value):
    return list(value.encode("utf-8")) if isinstance(value, str) else list(value)


def bounded_bytes(value, maximum):
    value = byte_values(value)
    return len(value) <= maximum and all(type(b) is int and 0 <= b <= 255 for b in value)


def text_valid(value, maximum):
    if not bounded_bytes(value, maximum):
        return False
    try:
        bytes(byte_values(value)).decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    return True


def names_valid(observed, declared):
    return len(observed) == len(declared) and set(observed) == set(declared)


def detail_valid(d):
    return (names_valid(d["names"], ["label", "bytes", "used", "limit"])
            and text_valid(d["label"], 128) and bounded_bytes(d["bytes"], 128)
            and 0 <= d["used"] <= d["limit"] <= 100)


def optional_valid(v):
    return v["tag"] == ("None" if v["branch"] == 0 else "Some") and (v["branch"] == 0 or detail_valid(v["value"]))


def outcome_valid(v):
    return v["tag"] == ("Ok" if v["branch"] == 0 else "Err") and (detail_valid(v["value"]) if v["branch"] == 0 else v["value"] in ("Rejected", "Missing"))


def message_valid(v):
    expected = ("Pending", "Accepted", "Failure")[v["branch"]]
    return v["tag"] == expected and (v["branch"] == 0 or (detail_valid(v["value"]) if v["branch"] == 1 else v["value"] in ("Rejected", "Missing")))


def payload_valid(client, value):
    if client.startswith("add") or client == "move":
        return 0 <= value <= (10 if client == "move" else 1000000)
    if client.startswith("read"):
        return value is None
    if client == "createCounter":
        return 0 <= value[0] <= 1000000 and type(value[1]) is bool
    if client.startswith("replace"):
        return detail_valid(value[0]) and outcome_valid(value[1]) and optional_valid(value[2]) and message_valid(value[3])
    if client == "createDocument":
        return detail_valid(value[0]) and optional_valid(value[1]) and outcome_valid(value[2]) and message_valid(value[3])
    raise ValueError(client)


def accepts(headers, media):
    if not headers:
        return media == "application/json"
    return any(base in ("*/*", media) and all(1 <= q <= 1000 for q in qualities)
               for header in headers for base, qualities in header)


def negotiated(fmt, headers):
    if fmt in (1, 2) and accepts(headers, MEDIA[fmt]):
        return fmt
    return 0 if accepts(headers, MEDIA[0]) else 3


def media_valid(fmt, value):
    base, params = value
    if base != MEDIA[fmt]:
        return False
    if fmt in (1, 2):
        return not params
    if fmt in (0, 3):
        return len(params) <= 1 and all(p == ["charset", "utf-8"] for p in params)
    return (len(params) == 1 and params[0][0] == "boundary" and 1 <= len(byte_values(params[0][1])) <= 70
            and all(33 <= b <= 126 and b != 34 for b in byte_values(params[0][1])))


def same_path(route, d):
    return route[:3] == [d["version"], d["table"], d["transition"]]


def request_oracle(client, x):
    d = CONTRACTS[client]
    def err(code):
        return {"error": code}
    if len(x["raw"]) > 65536:
        return err(413)
    if not 1 <= x["route"][0] <= 4294967295:
        return err(400)
    if not same_path(x["route"], d):
        return err(404)
    if x["route"][3] != d["method"]:
        return err(405)
    if len(x["accept"]) > 1:
        return err(400)
    fmt = negotiated(d["format"], x["accept"])
    if fmt == 3:
        return err(406)
    if not names_valid(x["query"], d["query"]):
        return err(400)
    # selected() validates query values, then selected header values, before
    # entering typed::dispatch or parsed_body. These source declarations each
    # bind their sole scalar argument entirely at one selected location.
    if client in ("add5", "move") and not 0 <= x["payload"] <= (10 if client == "move" else 1000000):
        return err(400)
    if not names_valid(x["headers"], d["headers"]):
        return err(400)
    if client == "add6" and not 0 <= x["payload"] <= 1000000:
        return err(400)
    if x["id"] > (1 << 63) - 1:
        return err(400)
    if d["method"] == "GET":
        if x["raw"]:
            return err(400)
    else:
        if len(x["raw"]) > d["limit"]:
            return err(413)
        if len(x["content"]) > 1:
            return err(400)
        if not x["content"]:
            return err(415)
        if any(len(params) > 1 for _, params in x["content"]):
            return err(400)
        if any(base != MEDIA[d["format"]] for base, _ in x["content"]):
            return err(415)
        if not all(media_valid(d["format"], m) for m in x["content"]):
            return err(400 if d["format"] == 4 else 415)
        if d["format"] == 2 and len(x["decoded"]) > d["limit"]:
            return err(413)
        if d["keyed"]:
            if not byte_values(x["key"]) or not text_valid(x["key"], 128):
                return err(400)
        elif byte_values(x["key"]):
            return err(400)
    if not names_valid(x["body"], d["body"]) or not payload_valid(client, x["payload"]):
        return err(400)
    return {"identity": d["identity"], "format": fmt, "id": x["id"], "key": x["key"], "payload": x["payload"]}


def row_allowed(row):
    return row[0] == row[1] and row[2] and row[3]


def retry(method, maximum, used, event):
    return method in (0, 1) and event == 2 and used + 1 <= maximum


def oracle(client, data):
    if client == "select":
        if not 1 <= data[0] <= 4294967295:
            return {"error": 400}
        for d in ROUTES:
            if same_path(data, d) and data[3] == d["method"]:
                return {"identity": d["identity"]}
        return {"error": 405 if any(same_path(data, d) for d in ROUTES) else 404}
    if client in CONTRACTS:
        return request_oracle(client, data)
    if client == "detail":
        return detail_valid(data)
    if client == "text":
        return text_valid(data, 128)
    if client == "bytes":
        return bounded_bytes(data, 128)
    if client == "response":
        if data["branch"] == 0:
            return (ERROR_CODES.get(data["code"]) == data["status"]
                    and data["message"] == error_message(data["code"]))
        return (200 <= data["status"] <= 201 and names_valid(data["names"], ["id", "detail", "optional", "outcome", "message"])
                and 0 <= data["id"] <= (1 << 63) - 1 and payload_valid("createDocument", data["payload"]))
    if client == "attempts":
        return 2 if data == 0 else 1
    if client == "deadline":
        return min(data[0], data[1] + data[2])
    if client == "retry":
        return retry(*data)
    if client == "lifecycle":
        old, (method, maximum, used, event) = data
        effect = event == 0 or old[1]
        phase = 1 if event == 0 else (2 if event == 1 else 3 if retry(method, maximum, used, event) else 4) if old[1] else 0
        return [phase, effect]
    if client == "dispatch":
        auth, route, timing, admission = data
        active, row, ancestry, sources = auth
        origin, path, method = route
        parent, now, timeout, cancelled = timing
        inflight, waiting, circuit = admission
        valid = (active and row_allowed(row) and all(ancestry) and all(map(row_allowed, sources))
                 and origin[0] == origin[1] and path[0] == path[1]
                 and method[0] == method[1] and method[0] in (0, 2)
                 and 1 <= timeout <= 30000 and not cancelled and now + 1 <= min(parent, now + timeout)
                 and not circuit)
        return (1 if inflight < 8 else 2 if inflight == 8 and waiting < 16 else 0) if valid else 0
    raise ValueError(client)


def _tuple(items):
    result = items[-1]
    for item in reversed(items[:-1]):
        result = _pair(item, result)
    return result


def _bool(value):
    return ["left" if value else "right", "unit"]


def _bytes(value):
    return _sequence([_nat(n) for n in byte_values(value)])


def _signed(n):
    return ["right", _natural(n)] if n >= 0 else ["left", _natural(-n - 1)]


def _names(names):
    return _sequence([_bytes(name) for name in names])


def _detail(d):
    return _pair(_names(d["names"]), _tuple([_bytes(d["label"]), _bytes(d["bytes"]), _signed(d["used"]), _signed(d["limit"])]))


def _variant(v, kind):
    branch = v["branch"]
    if kind == "optional":
        value = "unit" if branch == 0 else _detail(v["value"])
    elif kind == "outcome":
        value = _detail(v["value"]) if branch == 0 else _bytes(v["value"])
    else:
        value = "unit" if branch == 0 else _detail(v["value"]) if branch == 1 else _bytes(v["value"])
    tagged = _pair(_bytes(v["tag"]), value)
    if kind == "message" and branch:
        return ["right", ["left" if branch == 1 else "right", tagged]]
    return ["left" if branch == 0 else "right", tagged]


def _payload(client, value):
    if client.startswith("add") or client == "move":
        return _signed(value)
    if client.startswith("read"):
        return "unit"
    if client == "createCounter":
        return _pair(_signed(value[0]), _bool(value[1]))
    if client.startswith("replace"):
        return _tuple([_detail(value[0]), _variant(value[1], "outcome"), _variant(value[2], "optional"), _variant(value[3], "message")])
    return _tuple([_detail(value[0]), _variant(value[1], "optional"), _variant(value[2], "outcome"), _variant(value[3], "message")])


def _route(route):
    return _tuple([_natural(route[0]), *map(_bytes, route[1:])])


def _authority_row(row):
    return _pair(_pair(_pair(*map(_nat, row[0])), _pair(*map(_nat, row[1]))), _pair(_bool(row[2]), _bool(row[3])))


def _input_wire(client, data):
    if client == "select":
        return _route(data)
    if client in CONTRACTS:
        content = _sequence([_pair(_bytes(base), _sequence([_pair(_bytes(k), _bytes(v)) for k, v in params])) for base, params in data["content"]])
        accept = _sequence([_sequence([_pair(_bytes(base), _sequence(list(map(_natural, q)))) for base, q in header]) for header in data["accept"]])
        args = _tuple([_names(data["body"]), _names(data["query"]), _names(data["headers"]), _payload(client, data["payload"])])
        return _tuple([_route(data["route"]), _tuple([_bytes(data["raw"]), _bytes(data["decoded"]), content]), accept, _bytes(data["key"]), _natural(data["id"]), args])
    if client in ("text", "bytes"):
        return _bytes(data)
    if client == "detail":
        return _detail(data)
    if client == "response":
        if data["branch"] == 0:
            return ["left", _tuple([_natural(data["status"]), _bytes(data["code"]), _bytes(data["message"])])]
        row = _pair(_names(data["names"]), _pair(_natural(data["id"]), _payload("createDocument", data["payload"])))
        return ["right", _pair(_natural(data["status"]), row)]
    if client == "attempts":
        return _nat(data)
    if client == "deadline":
        return _tuple([*map(_nat, data[:3]), _bool(data[3])])
    if client == "retry":
        return _tuple(list(map(_nat, data)))
    if client == "lifecycle":
        return _pair(_pair(_nat(data[0][0]), _bool(data[0][1])), _tuple(list(map(_nat, data[1]))))
    auth, route, timing, admission = data
    auth_wire = _tuple([_bool(auth[0]), _authority_row(auth[1]), _sequence(list(map(_bool, auth[2]))), _sequence(list(map(_authority_row, auth[3])))])
    route_wire = _tuple([_pair(*map(_nat, route[0])), _pair(*map(_nat, route[1])), *map(_nat, route[2])])
    return _tuple([auth_wire, route_wire, _tuple([*map(_nat, timing[:3]), _bool(timing[3])]), _tuple([*map(_nat, admission[:2]), _bool(admission[2])])])


def _expected_wire(client, value):
    if client == "select":
        return ["left", _nat(value["error"])] if "error" in value else ["right", _bytes(value["identity"])]
    if client in CONTRACTS:
        if "error" in value:
            return ["left", _nat(value["error"])]
        return ["right", _tuple([_bytes(value["identity"]), _nat(value["format"]), _natural(value["id"]), _bytes(value["key"]), _payload(client, value["payload"])])]
    if client in ("text", "bytes", "detail", "response", "retry"):
        return _bool(value)
    if client == "lifecycle":
        return _pair(_nat(value[0]), _bool(value[1]))
    return _nat(value)


def _base_detail():
    return dict(names=["label", "bytes", "used", "limit"], label="a\u00e9\U0001f680", bytes=[0, 127, 128, 255], used=50, limit=100)


def _command():
    d = _base_detail()
    return [d, dict(branch=0, tag="Ok", value=deepcopy(d)), dict(branch=1, tag="Some", value=deepcopy(d)), dict(branch=1, tag="Accepted", value=deepcopy(d))]


def _document():
    d, outcome, optional, message = _command()
    return [d, optional, outcome, message]


def _request(client):
    d = CONTRACTS[client]
    payload = None if client.startswith("read") else [1, True] if client == "createCounter" else _command() if client.startswith("replace") else _document() if client == "createDocument" else 1
    return dict(route=[d["version"], d["table"], d["transition"], d["method"]],
                raw=[] if client.startswith("read") else [123, 125], decoded=[123, 125],
                content=[[MEDIA[d["format"]], [["boundary", "ral-boundary"]] if d["format"] == 4 else []]],
                accept=[], key="operation-\u00e9" if d["keyed"] else "", id=1,
                body=d["body"], query=d["query"], headers=d["headers"], payload=payload)


def _dispatch():
    row = [[1, 2], [1, 2], True, True]
    return [[True, row, [True], [deepcopy(row)]], [[5, 5], [6, 6], [0, 0]], [20, 2, 10, False], [0, 0, False]]


def fixtures():
    rows = []
    def add(name, client, data, **facts):
        expected = oracle(client, data)
        if "source_error" in facts and expected != {"error": facts["source_error"]}:
            raise ValueError("protocol source error-precedence witness disagrees: " + name)
        rows.append(dict(name=name, client=client, data=deepcopy(data), expected=deepcopy(expected), **facts))
    for client in CONTRACTS:
        x = _request(client)
        add(client + "-valid", client, x)
        add(client + "-selection", "select", x["route"])
    for label, route in (("zero-version", [0, "Counter", "add", "POST"]),
            ("u32-max-version", [(1 << 32) - 1, "Counter", "add", "POST"]),
            ("u32-overflow", [1 << 32, "Counter", "add", "POST"]),
            ("unknown-table", [1, "CounterSuffix", "add", "POST"]),
            ("unknown-operation", [1, "Counter", "addSuffix", "POST"]),
            ("wrong-method", [1, "Counter", "add", "GET"]),
            ("wrong-case-method", [1, "Counter", "add", "post"]),
            ("same-name-other-table", [1, "Documents", "add", "POST"])):
        add(label, "select", route)
    for client in ("add1", "add2", "add3", "add4", "add5", "add6", "add7", "move"):
        maximum = 10 if client == "move" else 1000000
        for label, value in (("negative", -1), ("zero", 0), ("max", maximum), ("over", maximum + 1)):
            x = _request(client); x["payload"] = value
            add(client + "-" + label, client, x)
    for client in ("add5", "add6", "move"):
        maximum = 10 if client == "move" else 1000000
        for value in (-1, maximum + 1):
            for malformed in ("missing-content", "wrong-content", "unsupported-accept"):
                x = _request(client)
                x["payload"] = value
                if malformed == "missing-content": x["content"] = []
                if malformed == "wrong-content": x["content"] = [["text/plain", []]]
                if malformed == "unsupported-accept": x["accept"] = [[["text/plain", []]]]
                add(f"{client}-selected-{value}-before-{malformed}", client, x,
                    source_error=406 if malformed == "unsupported-accept" else 400)
        x = _request(client); x["content"] = []
        add(client + "-valid-selected-missing-content", client, x, source_error=415)
        if client != "move":
            x = _request(client); x["payload"] = -1; x["raw"] = [32] * 513
            add(client + "-selected-negative-before-route-body-limit", client, x, source_error=400)
    x = _request("add1"); x["payload"] = -1; x["content"] = []
    add("body-negative-after-missing-content", "add1", x, source_error=415)
    for field in ("body", "query", "headers"):
        for label, names in (("missing", []), ("unknown", ["other"]), ("duplicate", ["delta", "delta"])):
            client = {"body": "add1", "query": "add5", "headers": "add6"}[field]
            x = _request(client); x[field] = names
            add(field + "-" + label, client, x)
    for label, value in (("key-missing", ""), ("key-at-limit", "x" * 128), ("key-over", "x" * 129), ("key-invalid-utf8", [0xC0, 0xAF])):
        x = _request("add1"); x["key"] = value; add(label, "add1", x)
    for client in ("add1", "add7", "replace1"):
        for extra in (0, 1):
            x = _request(client); x["raw"] = [32] * (CONTRACTS[client]["limit"] + extra)
            add(client + "-raw-limit-" + str(extra), client, x)
    for extra in (0, 1):
        x = _request("add7"); x["decoded"] = [32] * (512 + extra)
        add("base64-decoded-limit-" + str(extra), "add7", x)
    for id in ((1 << 63) - 1, 1 << 63):
        x = _request("add1"); x["id"] = id; add("id-" + str(id), "add1", x)
    for client in ("add1", "add3", "add4"):
        for label, contents in (("missing", []), ("duplicate", [[MEDIA[CONTRACTS[client]["format"]], []]] * 2),
                ("wrong", [["text/plain", []]]), ("extra-params", [[MEDIA[CONTRACTS[client]["format"]], [["charset", "utf-8"], ["charset", "utf-8"]]]])):
            x = _request(client); x["content"] = contents; add(client + "-content-" + label, client, x)
    for label, param in (("empty", ""), ("limit", "b" * 70), ("over", "b" * 71), ("space", "a b"), ("quote", "a\"b")):
        x = _request("add3"); x["content"][0][1] = [["boundary", param]]; add("boundary-" + label, "add3", x)
    for label, accepts_value in (("json", [[["application/json", []]]]), ("wildcard", [[["*/*", []]]]),
            ("cbor", [[["application/cbor", [1000]]]]), ("base64", [[["application/base64+cbor", [500]]]]),
            ("zero", [[["application/json", [0]]]]), ("one-thousandth", [[["application/json", [1]]]]),
            ("too-high", [[["application/json", [1001]]]]), ("duplicate", [[], []]),
            ("unknown", [[["text/plain", []]]]), ("empty", [[]])):
        for client in ("add1", "add4", "add7"):
            x = _request(client); x["accept"] = accepts_value; add(client + "-accept-" + label, client, x)
    x = _request("readCounter"); x["raw"] = [0]; add("get-body-denied", "readCounter", x)
    for label, raw in (("empty", []), ("ascii", [0, 127]), ("two", [194, 128]), ("three", [224, 160, 128]),
            ("four", [240, 144, 128, 128]), ("max-scalar", [244, 143, 191, 191]),
            ("overlong", [192, 175]), ("surrogate", [237, 160, 128]), ("beyond-scalar", [244, 144, 128, 128]),
            ("truncated", [240, 144, 128]), ("orphan", [128]), ("byte-over", [256]),
            ("at-bound", [97] * 128), ("over-bound", [97] * 129)):
        add("utf8-" + label, "text", raw); add("bytes-" + label, "bytes", raw)
    for label, edits in (("valid", {}), ("missing", {"names": ["label", "bytes", "used"]}),
            ("duplicate", {"names": ["label", "bytes", "used", "used"]}),
            ("permuted", {"names": ["limit", "used", "bytes", "label"]}), ("invariant", {"used": 51, "limit": 50}),
            ("negative", {"used": -1}), ("bound", {"used": 100, "limit": 100}), ("over", {"limit": 101}),
            ("text-bound", {"label": "\u00e9" * 64}), ("text-over", {"label": "\u00e9" * 65}),
            ("bytes-over", {"bytes": [0] * 129})):
        d = {**_base_detail(), **edits}; add("detail-" + label, "detail", d)
        x = _request("replace1"); x["payload"][0] = d; add("recursive-" + label, "replace1", x)
    for field, tag in ((1, "Wrong"), (2, "None"), (3, "Failure")):
        x = _request("replace1"); x["payload"][field]["tag"] = tag
        add("wrong-variant-tag-" + str(field), "replace1", x)
    x = _request("replace1")
    x["payload"][1] = dict(branch=1, tag="Err", value="Missing")
    x["payload"][2] = dict(branch=0, tag="None")
    x["payload"][3] = dict(branch=2, tag="Failure", value="Rejected")
    add("recursive-alternative-cases", "replace1", x)
    x["payload"][1]["value"] = "Other"; add("unknown-enum", "replace1", x)
    for status in (199, 200, 201, 202):
        add("response-status-" + str(status), "response", dict(branch=1, status=status, id=1,
            names=["id", "detail", "optional", "outcome", "message"], payload=_document()))
    for code, status in ERROR_CODES.items():
        add("error-valid-" + code, "response",
            dict(branch=0, status=status, code=code, message=error_message(code)))
        add("error-wrong-status-" + code, "response",
            dict(branch=0, status=status + 1, code=code, message=error_message(code)))
    for status, code, message in ((400, "invalid_input", "bad field"), (500, "invalid_row", "bad row"),
            (599, "internal_error", "host failure"), (399, "invalid_input", "bad"),
            (600, "internal_error", "bad"), (400, "other", "bad"), (400, "invalid_input", [255])):
        add("error-" + str(len(rows)), "response", dict(branch=0, status=status, code=code, message=message))
    for method in (0, 1, 2, 3):
        add("attempts-" + str(method), "attempts", method)
        for used in (0, 1, 2):
            for event in (1, 2, 3):
                add(f"retry-{method}-{used}-{event}", "retry", [method, 2, used, event])
    for label, timing in (("parent", [5, 2, 10, False]), ("local", [20, 2, 10, False]),
            ("expired", [2, 2, 10, False]), ("zero", [0, 0, 0, False])):
        add("deadline-" + label, "deadline", timing)
    add("dispatch-valid", "dispatch", _dispatch())
    for field, values in (("inflight", [7, 8, 9]), ("waiting", [15, 16]),
            ("timeout", [0, 1, 30000, 30001]), ("cancelled", [True]), ("circuit", [True])):
        for value in values:
            x = _dispatch()
            if field == "inflight": x[3][0] = value
            if field == "waiting": x[3][:2] = [8, value]
            if field == "timeout": x[2][2] = value
            if field == "cancelled": x[2][3] = value
            if field == "circuit": x[3][2] = value
            add(f"dispatch-{field}-{value}", "dispatch", x)
    for component in (0, 1, 2):
        x = _dispatch(); x[1][component][1] += 1; add("fixed-destination-" + str(component), "dispatch", x)
    for method in (1, 2, 3):
        x = _dispatch(); x[1][2] = [method, method]; add("dispatch-method-" + str(method), "dispatch", x)
    for label in ("inactive", "owner", "tenant", "missing", "policy", "ancestry", "source"):
        x = _dispatch()
        if label == "inactive": x[0][0] = False
        if label == "owner": x[0][1][1][0] += 1
        if label == "tenant": x[0][1][1][1] += 1
        if label == "missing": x[0][1][2] = False
        if label == "policy": x[0][1][3] = False
        if label == "ancestry": x[0][2].append(False)
        if label == "source": x[0][3][0][3] = False
        add("dispatch-authority-" + label, "dispatch", x)
    for label, method, maximum, events in (("get", 0, 2, [(1, 0), (1, 2), (2, 0), (2, 1)]),
            ("post", 2, 1, [(1, 0), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9)]),
            ("never-dispatched", 0, 2, [(0, 7), (0, 2), (0, 4)])):
        state, previous = [0, False], None
        for index, (used, event) in enumerate(events):
            name = f"chain-{label}-{index}"
            data = [state, [method, maximum, used, event]]
            add(name, "lifecycle", data, state_from=previous)
            state, previous = oracle("lifecycle", data), name
    return rows


PREMISES = [
    "Decoded ingress only: faithful URL decomposition/canonical u32/i64 spellings; strict JSON/CBOR single value, duplicate/unknown envelope members, case-before-value ordering and payload presence.",
    "Canonical Base64 and decimal/BigInt syntax; strict percent UTF-8 and multipart parsing, no file parts; raw and decoded bytes correspond; no replacement/default values.",
    "Values are bound to exact source fields in declaration order with all body/query members and duplicates retained. Selected X-Ral header occurrences retain duplicates; unrelated HTTP headers are ignored as in selected(). MIME essences/names and charset values are case-folded, not boundary bytes; exact lowercase q= grammar maps to thousandths without dropping zero.",
    "P0 validates actual decoded UTF-8/bytes, field membership, recursive tags, signed bounds/invariants, declaration/version/operation/method selection, MIME/size restrictions, negotiation and key length.",
    "Static instances bind examples/versioned-protocol.ral, examples/typed-wire.ral and src/verify/tests.rs:911; production compiler migration parser/lowering cutover is not established here. Original Rust wire positive/negative corpus is unchanged and remains required.",
    "Source client identity NATs are complete injective origin/path encodings per ClientPolicyData, not hashes. Current authenticated facts, monotonic clock, atomic admission reservation and authorization-before-send are external premises.",
    "TLS/DNS pinning, no redirects/proxies, transport interruption, exact correlation and truthful dispatch/response/unknown observations remain host premises. Possible effect never means proved remote success.",
    "Request binding returns a proposal, not a SQL mutation. Source transition guards, row invariants after mutation, keyed history atomicity and SQLite durable commit require their own libraries/host refinement.",
    "Exact logical CEK steps/cumulative cells are not wall-clock or physical memory. The frozen Lean reference is compiled through generated C using the pinned Lake/C toolchain; that compiler is an explicit execution premise. Finite Lean/C/Rust/Python agreement is not universal compiler or host refinement."
]


def check_protocol(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "protocol"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = dict(sources={}, artifacts={}, receipts={}, programs=[], fixture_count=len(rows),
        planned_case_count=len(rows) * len(BUDGET_MODES), passed_case_count=0, completed=False,
        scope="finite imported decoded protocol and exact existing client-policy P0 callers; independent Python oracle; actual native observed-state lifecycle chains",
        remaining_premises=PREMISES, cost_units="exact CEK steps and cumulative logical cells",
        cases=[dict(name=row["name"] + "_" + mode, fixture=row["name"], client=row["client"], mode=mode, status="pending") for row in rows for mode in BUDGET_MODES])
    manifest["protocol_clients"] = report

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
                if path.is_file(): artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "protocol command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "protocol command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/protocol_checks.py", "proofs/storage_checks.py", "proofs/value_checks.py",
                         "proofs/reference_build.py", "proofs/lean-toolchain",
                         "bootstrap_support/evidence.py", "runtime/src/protocol.rs", "runtime/src/protocol/typed.rs",
                         "runtime/src/typed_value.rs", "runtime/src/lib.rs", "src/verify/tests.rs",
                         "examples/versioned-protocol.ral", "examples/typed-wire.ral"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.ProtocolRun"], set()
        while pending:
            module = pending.pop()
            if module in seen: continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            compiled = output / (module.replace(".", "/") + ".lean")
            require(compiled.is_file() and compiled.read_bytes() == data, "protocol compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        from proofs.reference_build import compile_reference
        report["reference_build"] = compile_reference(
            root, output, lean, "Ral.ProtocolRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch = {}, [], []
        for index, client in enumerate(CLIENTS):
            emitted = json_command("protocol_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True, "protocol renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs"))
            report["programs"].append(dict(client=client, source_bytes=(corpus / (client + ".rs")).stat().st_size))
            modules.append((f"p{index}", client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args(p{index}::entry, include_str!("{client}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "protocol")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) + '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' + '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"): artifact(corpus / name)
        command("protocol_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "protocol native executable missing")
        artifact(binary)
        observed = {}
        for index, row in enumerate(rows):
            client, name, data = row["client"], row["name"], deepcopy(row["data"])
            report["active_fixture"] = name
            if row.get("state_from"):
                predecessor = row["state_from"]
                require(predecessor in observed, "protocol lifecycle predecessor not observed: " + name)
                require(data[0] == observed[predecessor], "protocol lifecycle predecessor disagrees with independent chain: " + name)
                data[0] = deepcopy(observed[predecessor])  # actual native state, not expected-state substitution
            require(oracle(client, data) == row["expected"], "protocol oracle changed after observation: " + name)
            schema, value = schemas[client], _input_wire(client, data)
            expected = _expected_wire(client, row["expected"])
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            compact_save(path, dict(memory=[[schema["store"][0], value]], event="Unit", events=events))
            cost = json_command("protocol_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0, "protocol invalid costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19), ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            compact_save(budget_path, [[s, c] for _, s, c in budgets])
            reference_name = "protocol_models_" + name
            models = json_command(reference_name, runner + ["--batch", client, str(path), str(budget_path)]).get("observations")
            require(isinstance(models, list) and len(models) == 4, "protocol reference batch omitted observations: " + name)
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                native_name = "protocol_native_" + case["name"]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells, exact_steps=steps, exact_cells=cells,
                    world=str(path.relative_to(output)), native_stdout=str((output / "commands" / native_name / "stdout").relative_to(output)),
                    reference_stdout=str((output / "commands" / reference_name / "stdout").relative_to(output)), reference_index=mode_index)
                report["active_case"] = case["name"]
                checkpoint()
                native = json_command(native_name, [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
                require(_equal(native, models[mode_index]), "protocol native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(_equal(observation["memory"], [value]) and observation["events"] == events, "pure protocol caller changed world: " + case["name"])
                require(native.get("status") == "executed", "protocol execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, dict(kind="success", type=schema["result"], value=expected, memory=[value], events=events)), "protocol independent result mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) == (supplied_steps - steps, supplied_cells - cells), "protocol credit mismatch: " + case["name"])
                    if client == "lifecycle" and mode == "exact":
                        result = observation["value"]
                        require(result[0] == "pair" and result[1][0] == "nat" and result[2] in (_bool(True), _bool(False)), "protocol invalid observed lifecycle state")
                        observed[name] = [result[1][1], result[2] == _bool(True)]
                        case["observed_state"] = observed[name]
                        case["state_from"] = row.get("state_from")
                else:
                    require(observation["kind"] == "resource" and observation["resource"] == ("steps" if mode == "short_steps" else "cells"), "protocol budget boundary: " + case["name"])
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
        report["failure"] = dict(type=type(error).__name__, message=str(error))
        for case in report["cases"]:
            if case["status"] == "running": case["status"] = "failed"
        checkpoint()
        raise
    checkpoint()
    return report
