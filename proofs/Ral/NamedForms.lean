import Ral.SurfaceData

namespace Ral.Surface.Named
open Lean

/- The registry is a library definition. Extension registries can compose it;
   neither named elaboration nor the P0 checker needs another branch. -/
def Rule.define (name : String) (arity : Nat) (scopes : Fin arity → Scope)
    (template : Template scopes (.inherit [])) : Rule :=
  ⟨⟨name, 1⟩, arity, scopes, template, fun arguments => template.fill arguments, fun _ => rfl⟩

def Rule.constant (name : String) (value : Template (fun i : Fin 0 => Fin.elim0 i) (.inherit [])) : Rule :=
  .define name 0 (fun i => Fin.elim0 i) value

def outer (_ : Fin n) : Scope := .inherit []

def recordCode (values : Fin n → Raw) : Raw :=
  match n with
  | 0 => .literal .unit .unit
  | n + 1 => .pair (values 0) (recordCode (fun i : Fin n => values i.succ))

def fieldCode : Nat → Raw → Raw
  | 0, value => .first value
  | n + 1, value => fieldCode n (.second value)

def recordTemplate (values : Fin n → Template scopes scope) : Template scopes scope :=
  match n with
  | 0 => .literal .unit .unit
  | n + 1 => .pair (values 0) (recordTemplate (fun i : Fin n => values i.succ))

def fieldTemplate : Nat → Template scopes scope → Template scopes scope
  | 0, value => .first value
  | n + 1, value => fieldTemplate n (.second value)

theorem fill_recordTemplate {scopes : Fin arity → Scope} (values : Fin n → Template scopes scope)
    (arguments : Fin arity → Raw) :
    (recordTemplate values).fill arguments = recordCode (fun i => (values i).fill arguments) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [recordTemplate, Template.fill, recordCode, ih]

theorem fill_fieldTemplate {scopes : Fin arity → Scope} (index : Nat) (value : Template scopes scope)
    (arguments : Fin arity → Raw) :
    (fieldTemplate index value).fill arguments = fieldCode index (value.fill arguments) := by
  induction index generalizing value <;> simp_all [fieldTemplate, Template.fill, fieldCode]

def labelsOf (json : Json) : Except String (List String) := do
  let values ← json.getArr?
  let labels ← values.toList.mapM Json.getStr?
  if labels.Nodup then pure labels else .error "duplicate record label"

def registry : Text.Registry
  | "unit", .arr ⟨[]⟩ => .ok (.constant "unit" (.literal .unit .unit))
  | "nat", .arr ⟨[value]⟩ => return .constant "nat" (.literal .nat (.nat (← value.getNat?)))
  | "true", .arr ⟨[]⟩ => .ok (.constant "true" (.literal .boolean (.left .unit)))
  | "false", .arr ⟨[]⟩ => .ok (.constant "false" (.literal .boolean (.right .unit)))
  | "literal", .arr ⟨[type, value]⟩ =>
    return .constant "literal" (.literal (← Text.typeOf type) (← Text.valueOf value))
  | "let", .arr ⟨[.str name]⟩ =>
    .ok (.define "let" 2 (Fin.cases (motive := fun _ => Scope) (.inherit []) (fun _ => .inherit [some name]))
      (.bind (some name) (.hole 0 rfl) (.hole 1 rfl)))
  | "seq", .arr ⟨[]⟩ =>
    .ok (.define "seq" 2 (Fin.cases (motive := fun _ => Scope) (.inherit []) (fun _ => .inherit [none]))
      (.bind none (.hole 0 rfl) (.hole 1 rfl)))
  | "successor", .arr ⟨[]⟩ => .ok (.define "successor" 1 outer (.successor (.hole 0 rfl)))
  | "pair", .arr ⟨[]⟩ => .ok (.define "pair" 2 outer (.pair (.hole 0 rfl) (.hole 1 rfl)))
  | "first", .arr ⟨[]⟩ => .ok (.define "first" 1 outer (.first (.hole 0 rfl)))
  | "second", .arr ⟨[]⟩ => .ok (.define "second" 1 outer (.second (.hole 0 rfl)))
  | "left", .arr ⟨[other]⟩ => do
    let type ← Text.typeOf other
    pure (.define "left" 1 outer (.left type (.hole 0 rfl)))
  | "right", .arr ⟨[other]⟩ => do
    let type ← Text.typeOf other
    pure (.define "right" 1 outer (.right type (.hole 0 rfl)))
  | "match", .arr ⟨[.str leftName, .str rightName]⟩ =>
    .ok (.define "match" 3
      (Fin.cases (motive := fun _ => Scope) (.inherit [])
        (Fin.cases (motive := fun _ => Scope) (.inherit [some leftName]) (fun _ => .inherit [some rightName])))
      (.cases (some leftName) (some rightName) (.hole 0 rfl) (.hole 1 rfl) (.hole 2 rfl)))
  | "nat-fold", .arr ⟨[.str indexName, .str stateName]⟩ =>
    if indexName = stateName then .error "duplicate iteration binder"
    else .ok (.define "nat-fold" 3
      (Fin.cases (motive := fun _ => Scope) (.inherit [])
        (Fin.cases (motive := fun _ => Scope) (.inherit []) (fun _ => .inherit [some indexName, some stateName])))
      (.natFold (some indexName) (some stateName) (.hole 0 rfl) (.hole 1 rfl) (.hole 2 rfl)))
  | "roll", .arr ⟨[description]⟩ => do
    let d ← Text.descriptionOf description
    pure (.define "roll" 1 outer (.roll d (.hole 0 rfl)))
  | "unroll", .arr ⟨[]⟩ => .ok (.define "unroll" 1 outer (.unroll (.hole 0 rfl)))
  | "fold", .arr ⟨[result, .str name]⟩ => do
    let type ← Text.typeOf result
    pure (.define "fold" 2
      (Fin.cases (motive := fun _ => Scope) (.inherit []) (fun _ => .inherit [some name]))
      (.fold type (some name) (.hole 0 rfl) (.hole 1 rfl)))
  | "call", .arr ⟨[parameter, .str name]⟩ => do
    let type ← Text.typeOf parameter
    pure (.define "call" 2
      (Fin.cases (motive := fun _ => Scope) (.closed [some name]) (fun _ => .inherit []))
      (.call type (some name) (.hole 0 rfl) (.hole 1 rfl)))
  | "get", .arr ⟨[address]⟩ => return .constant "get" (.get (← address.getNat?))
  | "put", .arr ⟨[address]⟩ => do
    let index ← address.getNat?
    pure (.define "put" 1 outer (.put index (.hole 0 rfl)))
  | "emit", .arr ⟨[]⟩ => .ok (.define "emit" 1 outer (.emit (.hole 0 rfl)))
  | "fail", .arr ⟨[type, code]⟩ => return .constant "fail" (.fail (← Text.typeOf type) (← code.getNat?))
  | "record", labels => do
    let fields ← labelsOf labels
    pure (.define "record" fields.length outer (recordTemplate (fun i => .hole i rfl)))
  | "field", .arr ⟨[labels, .str requested]⟩ => do
    let fields ← labelsOf labels
    match resolve (fields.map some) requested with
    | none => .error ("unknown record field: " ++ requested)
    | some found => pure (.define "field" 1 outer (fieldTemplate found.val (.hole 0 rfl)))
  | name, _ => .error ("unknown form or invalid parameters: " ++ name)

end Ral.Surface.Named
