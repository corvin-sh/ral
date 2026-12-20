"""Exercise the actual surface CLI and reject forged elaboration witnesses.

Source fixtures here are author-controlled. Untrusted proof data is replayed
separately by admission_checks; these fixtures are not a Lean sandbox.
"""
from __future__ import annotations
import json
from pathlib import Path
from bootstrap_support.evidence import digest


def node(name, parameters=None, children=None):
    return [name, parameters or [], children or []]


def var(name):
    return ["var", name]


def number(n):
    return node("nat", [n])


def add(lhs, rhs):
    return node("nat-fold", ["i", "acc"], [lhs, rhs, node("successor", [], [var("acc")])])


def success(type_, value, memory=None, events=None):
    return {"kind": "success", "type": type_, "value": value,
            "memory": [["nat", 3]] if memory is None else memory, "events": events or []}


def cases():
    nat = lambda n: ["nat", n]
    pair = lambda x, y: ["pair", x, y]
    left = lambda x: ["left", x]
    right = lambda x: ["right", x]
    roll = lambda x: ["roll", x]
    unit = node("unit")
    fail = lambda type_, code: node("fail", [type_, code])
    rows = []

    def accept(name, source, expected, *, steps=10000, cells=10000, world=None, remaining=None):
        rows.append(dict(name=name, source=source, expected=expected, steps=steps, cells=cells,
                         world=world, remaining=remaining, exit=0))

    def reject(name, source, *, world=None):
        rows.append(dict(name=name, source=source, world=world, steps=10000, cells=10000, exit=1))

    accept("unit", unit, success("Unit", "unit"))
    accept("zero", number(0), success("Nat", nat(0)))
    accept("unbounded-successor", node("successor", [], [number(2**128)]), success("Nat", nat(2**128 + 1)))
    accept("lexical-outer", node("let", ["x"], [number(5), node("let", ["y"], [number(7),
           node("pair", [], [var("x"), var("y")])])]), success(["Pair", "Nat", "Nat"], pair(nat(5), nat(7))))
    accept("lexical-shadow", node("let", ["x"], [number(5), node("let", ["x"], [number(7), var("x")])]),
           success("Nat", nat(7)))
    accept("nat-fold-zero", add(number(0), number(7)), success("Nat", nat(7)))
    accept("nat-fold-positive", add(number(4), number(7)), success("Nat", nat(11)))
    accept("nat-fold-index", node("nat-fold", ["index", "state"], [number(4), number(0),
           add(var("index"), var("state"))]), success("Nat", nat(6)))
    accept("closed-function", node("call", ["Nat", "parameter"], [node("successor", [], [var("parameter")]), number(4)]),
           success("Nat", nat(5)))
    accept("first", node("first", [], [node("pair", [], [number(4), unit])]), success("Nat", nat(4)))
    accept("second", node("second", [], [node("pair", [], [unit, number(6)])]), success("Nat", nat(6)))
    accept("lazy-left", node("match", ["lhs", "rhs"], [node("left", ["Unit"], [number(5)]), var("lhs"), fail("Nat", 99)]),
           success("Nat", nat(5)))
    accept("lazy-right", node("match", ["lhs", "rhs"], [node("right", ["Unit"], [number(6)]), fail("Nat", 99), var("rhs")]),
           success("Nat", nat(6)))
    accept("derived-bool", node("match", ["t", "f"], [node("true"), number(42), fail("Nat", 99)]), success("Nat", nat(42)))
    nil = roll(left("unit"))
    cons = lambda n, rest: roll(right(pair(nat(n), rest)))
    list_value = cons(5, cons(8, nil))
    accept("generic-list-fold", node("fold", ["Nat", "layer"], [node("literal", [["List", "Nat"], list_value]),
           node("match", ["nil", "cons"], [var("layer"), number(0),
           add(node("first", [], [var("cons")]), node("second", [], [var("cons")]))])]), success("Nat", nat(13)))
    branch = lambda n, a, b: roll(right(pair(nat(n), pair(a, b))))
    tree_value = branch(5, branch(7, nil, nil), nil)
    subtrees = node("second", [], [var("branch")])
    accept("generic-tree-fold", node("fold", ["Nat", "layer"], [node("literal", [["Tree", "Nat"], tree_value]),
           node("match", ["leaf", "branch"], [var("layer"), number(0), node("successor", [], [
               add(node("first", [], [subtrees]), node("second", [], [subtrees]))])])]), success("Nat", nat(2)))
    accept("roll-unroll", node("unroll", [], [node("roll", [["Const", "Nat"]], [number(8)])]), success("Nat", nat(8)))
    effects = node("seq", [], [node("put", [0], [number(7)]), node("seq", [], [node("emit", [], [node("get", [0])]), fail("Nat", 9)])])
    accept("reached-state-failure", effects, {"kind": "failure", "code": 9, "memory": [nat(7)], "events": [nat(7)]})
    accept("reached-step-prefix", effects, {"kind": "resource", "resource": "steps", "memory": [nat(7)], "events": [nat(7)]}, steps=9)
    accept("cell-refusal-before-event", effects, {"kind": "resource", "resource": "cells", "memory": [nat(7)], "events": []}, cells=8)
    accept("zero-step-budget", number(1), {"kind": "resource", "resource": "steps", "memory": [nat(3)], "events": []}, steps=0)
    accept("zero-cell-budget", number(1), {"kind": "resource", "resource": "cells", "memory": [nat(3)], "events": []}, cells=0)
    accept("record-field", node("field", [["a", "b"], "b"], [node("record", ["a", "b"], [number(5), number(6)])]), success("Nat", nat(6)))
    accept("empty-record", node("record"), success("Unit", "unit"))
    destructure = node("let", ["x"], [number(17), node("destructure", ["a", "b"], [
        node("seq", [], [node("emit", [], [var("x")]), node("pair", [], [var("x"), node("successor", [], [var("x")])])]),
        node("record", ["outer", "first", "second"], [var("x"), var("a"), var("b")])])])
    prior_world = {"memory": [["Nat", nat(3)]], "event": "Nat", "events": [nat(5)]}
    accept("destructure-once-exact", destructure,
           success(["Pair", "Nat", ["Pair", "Nat", ["Pair", "Nat", "Unit"]]],
                   pair(nat(17), pair(nat(17), pair(nat(18), "unit"))), events=[nat(5), nat(17)]),
           steps=40, cells=31, world=prior_world, remaining=(0, 0))
    accept("destructure-step-boundary", destructure,
           {"kind": "resource", "resource": "steps", "memory": [nat(3)], "events": [nat(5), nat(17)]},
           steps=39, cells=31, world=prior_world)
    accept("destructure-input-failure", node("destructure", ["a", "b"], [
        node("seq", [], [node("emit", [], [number(8)]), fail(["Pair", "Nat", "Nat"], 77)]),
        node("seq", [], [node("emit", [], [number(9)]), number(1)])]),
        {"kind": "failure", "code": 77, "memory": [nat(3)], "events": [nat(8)]})
    heterogeneous = {"memory": [["Bool", left("unit")], ["Nat", nat(7)]], "event": ["Option", "Nat"], "events": [left("unit")]}
    accept("heterogeneous-world", node("seq", [], [node("put", [0], [node("false")]), node("seq", [], [
        node("emit", [], [node("right", ["Unit"], [number(9)])]), node("get", [0])])]),
        success(["Sum", "Unit", "Unit"], right("unit"), [right("unit"), nat(7)], [left("unit"), right(nat(9))]), world=heterogeneous)

    reject("unbound-name", var("missing"))
    reject("static-capture", node("let", ["outer"], [number(5), node("call", ["Nat", "parameter"], [var("outer"), number(1)])]))
    reject("anonymous-slot-name", node("destructure", ["a", "b"], [node("pair", [], [number(1), number(2)]), var("__saved_pair")]))
    reject("destructure-incompatible", node("destructure", ["a", "b"], [number(1), var("a")]))
    reject("destructure-duplicate-binder", node("destructure", ["x", "x"], [node("pair", [], [number(1), number(2)]), var("x")]))
    reject("duplicate-record-label", node("record", ["x", "x"], [number(1), number(2)]))
    reject("unknown-record-field", node("field", [["a", "b"], "c"], [node("record", ["a", "b"], [number(1), number(2)])]))
    reject("duplicate-loop-binder", node("nat-fold", ["x", "x"], [number(1), number(2), var("x")]))
    reject("wrong-successor-type", node("successor", [], [unit]))
    reject("wrong-branch-type", node("match", ["lhs", "rhs"], [node("left", ["Unit"], [number(1)]), var("lhs"), unit]))
    reject("wrong-literal", node("literal", ["Nat", "unit"]))
    reject("unknown-address", node("get", [99]))
    reject("wrong-store-type", node("put", [0], [number(9)]), world=heterogeneous)
    reject("negative-natural", node("nat", [-1]))
    reject("wrong-arity", node("pair", [], [number(1)]))
    reject("negative-description", node("roll", [["Arrow", "Rec", "Rec"]], [number(1)]))
    reject("unknown-form", node("unregistered", [], [number(1)]))
    reject("malformed-json", "[not json")
    return rows


NEGATIVE_PROOFS = {
    "false_surface_expansion": '''
def counterfeit : Surface.Rule [] .unit [] .nat :=
  { Surface.Rule.atom "one" (.literal (.nat 1)) with
    expand := fun _ => .literal (.nat 2)
    correct := by intro args; rfl }
''',
    "captured_named_reference": '''
theorem counterfeit : Surface.Named.Reference [some "inner", some "outer"] "outer" 0 := by
  exact .here
''',
    "named_anonymous_reference": '''
theorem counterfeit : Surface.Named.Reference [none] "__saved_pair" 0 := by
  exact .here
''',
    "foreign_text_certificate": r'''
def counterfeit (p : Surface.Text.Program Surface.Destructure.registry "[\"nat\",[1],[]]" [] .unit) :
    Surface.Text.Program Surface.Destructure.registry "[\"nat\",[2],[]]" [] .unit := p
''',
    "foreign_registry_certificate": '''
def replacement : Surface.Text.Registry := fun name _ =>
  .ok (Surface.Named.Rule.constant name (.literal .nat (.nat 99)))
def counterfeit (p : Surface.Text.Program Surface.Destructure.registry source [] .unit) :
    Surface.Text.Program replacement source [] .unit := p
''',
    "wrong_destructure_cost": '''
theorem counterfeit (world : World [] .unit) :
    Reaches (.returning (Checked.pair (.nat 1) (.nat 2))
      (.bind Environment.empty (Surface.Destructure.rest (.literal (.nat 3))) .done)) world
      (.evaluate (.literal (.nat 3))
        (Environment.cons (.nat 2) (Environment.cons (.nat 1)
          (Environment.cons (Checked.pair (.nat 1) (.nat 2)) Environment.empty))) .done) world 10 7 := by
  exact Surface.Destructure.enter_body (.nat 1) (.nat 2) Environment.empty (.literal (.nat 3)) world .done
''',
    "wrong_decoder_lookup": '''
def original : Surface.Named.Rule := .constant "same-name" (.literal .nat (.nat 1))
def replacement : Surface.Named.Rule := .constant "same-name" (.literal .nat (.nat 2))
theorem counterfeit : Surface.Text.Decodes (fun _ _ => .ok original)
    (.arr ⟨[.str "same-name", .arr ⟨[]⟩, .arr ⟨[]⟩]⟩)
    (.application replacement (fun i => Fin.elim0 i)) := by
  exact .application (by rfl) rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
''',
    "wrong_decoded_reference": '''
theorem counterfeit : Surface.Text.Decodes Surface.Named.registry
    (.arr ⟨[.str "var", .str "x"]⟩) (.reference "y") := by
  exact .reference
''',
    "template_static_capture": '''
def counterfeit : Surface.Named.Rule :=
  .define "capture" 2 Surface.Named.outer
    (.call .nat (some "parameter") (.hole 0 (by rfl)) (.hole 1 rfl))
''',
    "template_inserted_binder_capture": '''
def counterfeit : Surface.Named.Rule :=
  .define "capture" 1 Surface.Named.outer
    (.bind none (.literal .nat (.nat 99)) (.hole 0 (by rfl)))
''',
    "template_undeclared_outer": '''
def counterfeit : Surface.Named.Rule :=
  .constant "read-outer" (.bound ⟨0, by change 0 < 0; decide⟩)
''',
    "wrong_named_expander": '''
def counterfeit : Surface.Named.Rule :=
  { Surface.Named.Rule.constant "one" (.literal .nat (.nat 1)) with
    expand := fun _ => .literal .nat (.nat 2)
    correct := by intro args; rfl }
''',
}


def check_surface(root: Path, output: Path, lean: str, execute, reports, require, manifest):
    helper = root / "proofs/surface_checks.py"
    data = helper.read_bytes()
    manifest["sources"][str(helper.relative_to(root))] = digest(data)
    (output / helper.name).write_bytes(data)
    directory = output / "surface"
    directory.mkdir()
    results = []
    default_world = {"memory": [["Nat", ["nat", 3]]], "event": "Nat", "events": []}
    for case in cases():
        name = case["name"]
        source = directory / (name + ".json")
        world = directory / (name + "-world.json")
        source.write_text(case["source"] if isinstance(case["source"], str) else json.dumps(case["source"], ensure_ascii=False) + "\n")
        world.write_text(json.dumps(case["world"] or default_world, ensure_ascii=False) + "\n")
        record = execute("surface_" + name, [lean, "--run", str(output / "Ral/SurfaceRun.lean"),
                         str(source), str(world), str(case["steps"]), str(case["cells"])])
        require(record["status"] == "exited" and record["returncode"] == case["exit"], "surface CLI exit mismatch: " + name)
        observed = json.loads((output / "commands" / ("surface_" + name) / "stdout").read_text())
        if case["exit"] == 0:
            require(observed.get("status") == "executed" and observed.get("observation") == case["expected"], "surface semantics mismatch: " + name)
            if case["remaining"] is not None:
                require((observed["steps_left"], observed["cells_left"]) == case["remaining"], "surface exact cost mismatch: " + name)
        else:
            require(observed.get("status") == "rejected", "invalid surface program executed: " + name)
        results.append({**case, "actual": observed, "actual_exit": record["returncode"],
                        "source_sha256": digest(source.read_bytes()), "world_sha256": digest(world.read_bytes())})
    manifest["surface_runtime"] = results
    for name, body in NEGATIVE_PROOFS.items():
        fixture = directory / (name + ".lean")
        fixture.write_text("import Ral.SurfaceRun\nopen Ral\n" + body + "\n#print axioms counterfeit\n")
        record = execute(name, [lean, str(fixture)])
        policy_ok, dependencies = reports(name, {"counterfeit"})
        accepted = record["returncode"] == 0 and policy_ok
        require(record["returncode"] == 1 and not accepted, "forged surface witness admitted: " + name)
        manifest["negative_controls"].append({"name": name, "exit": record["returncode"], "accepted": accepted, "axioms": dependencies})
