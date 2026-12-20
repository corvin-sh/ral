import Ral.Named
import Lean.Data.Json.Parser

namespace Ral.Surface.Text
open Lean

abbrev Registry := String → Json → Except String Named.Rule

/- Rule lookup is part of the indexed witness. Matching a textual name alone
   cannot replace its actual definition from the caller-owned registry. -/
inductive Decodes (registry : Registry) : Json → Named.Syntax → Prop where
  | reference : Decodes registry (.arr ⟨[.str "var", .str name]⟩) (.reference name)
  | application {rule : Named.Rule} {children : Array Json}
      (selected : registry name parameters = .ok rule)
      (arity : children.size = rule.arity)
      (decoded : Fin rule.arity → Named.Syntax)
      (witnesses : ∀ i, Decodes registry (children[i.val]'(by omega)) (decoded i)) :
      Decodes registry (.arr ⟨[.str name, parameters, .arr children]⟩) (.application rule decoded)

theorem Decodes.unique (first : Decodes registry json lhs) (second : Decodes registry json rhs) : lhs = rhs := by
  induction first generalizing rhs with
  | reference => cases second; rfl
  | application selected arity decoded witnesses ih =>
    cases second with
    | application otherSelected otherArity other otherWitnesses =>
      have sameRule := Except.ok.inj (selected.symm.trans otherSelected)
      cases sameRule
      exact congrArg _ (funext (fun i => ih i (otherWitnesses i)))

def decode (registry : Registry) (json : Json) :
    Except String { tree : Named.Syntax // Decodes registry json tree } :=
  match json with
  | .arr ⟨[.str "var", .str name]⟩ => .ok ⟨.reference name, .reference⟩
  | .arr ⟨[.str name, parameters, .arr children]⟩ =>
    match selected : registry name parameters with
    | .error reason => .error reason
    | .ok rule =>
      if arity : children.size = rule.arity then do
        let decoded ← Named.collect (fun i : Fin rule.arity => decode registry (children[i.val]'(by omega)))
        pure ⟨.application rule decoded.val, .application selected arity decoded.val decoded.property⟩
      else .error s!"{name}: expected {rule.arity} children, found {children.size}"
  | _ => .error "expected [\"var\",name] or [form,parameters,children]"
termination_by sizeOf json

theorem decode_complete (decoded : Decodes registry json tree) :
    ∃ result, decode registry json = .ok result := by
  induction decoded with
  | reference =>
    refine ⟨⟨.reference _, .reference⟩, ?_⟩
    rw [decode]
  | application selected arity children witnesses ih =>
    obtain ⟨values, hv⟩ := Named.collect_success _ ih
    refine ⟨⟨.application _ values.val, .application selected arity values.val values.property⟩, ?_⟩
    rw [decode]
    split
    · rename_i reason rejected
      simp_all
    · rename_i found accepted
      have sameRule := Except.ok.inj (accepted.symm.trans selected)
      cases sameRule
      simp only [dif_pos arity, hv, Except.bind]
      rfl

structure Parsed (registry : Registry) (text : String) where
  json : Json
  parsed : Json.parse text = .ok json
  tree : Named.Syntax
  decoded : Decodes registry json tree

def parse (registry : Registry) (text : String) : Except String (Parsed registry text) :=
  match parsed : Json.parse text with
  | .error reason => .error reason
  | .ok json => do
    let decoded ← decode registry json
    pure ⟨json, parsed, decoded.val, decoded.property⟩

structure Program (registry : Registry) (text : String) (store : List Ty) (event : Ty) where
  source : Parsed registry text
  admitted : Named.Admitted store event source.tree

def elaborate (registry : Registry) (text : String) (store : List Ty) (event : Ty) :
    Except String (Program registry text store event) := do
  let source ← parse registry text
  match Named.admit store event source.tree with
  | .error reason => .error (reprStr reason)
  | .ok admitted => pure ⟨source, admitted⟩

theorem Program.text_exact (program : Program registry text store event) :
    Json.parse text = .ok program.source.json := program.source.parsed

theorem Program.decode_exact (program : Program registry text store event) :
    Decodes registry program.source.json program.source.tree := program.source.decoded

theorem Program.meaning_exact (program : Program registry text store event) :
    Named.Meaning [] program.source.tree program.admitted.raw := program.admitted.meaning

theorem Program.code_exact (program : Program registry text store event) :
    (Surface.elaborate program.admitted.form).code.erase = program.admitted.raw :=
  program.admitted.source_exact

theorem elaborate_sound (program : Program registry text store event)
    (_accepted : elaborate registry text store event = .ok program) :
    Json.parse text = .ok program.source.json ∧
    Decodes registry program.source.json program.source.tree ∧
    Named.Meaning [] program.source.tree program.admitted.raw ∧
    (Surface.elaborate program.admitted.form).code.erase = program.admitted.raw :=
  ⟨program.text_exact, program.decode_exact, program.meaning_exact, program.code_exact⟩

def Program.execute (program : Program registry text store event) (steps cells : Nat)
    (world : World store event) : Outcome store event program.admitted.checked.fst :=
  program.admitted.execute steps cells world

theorem Program.execution_preserved (program : Program registry text store event) (steps cells : Nat)
    (world : World store event) :
    program.execute steps cells world =
      evaluate steps cells program.admitted.checked.snd.val Environment.empty world :=
  program.admitted.execution_preserved steps cells world

end Ral.Surface.Text
