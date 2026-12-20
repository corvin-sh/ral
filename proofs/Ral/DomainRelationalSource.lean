import Ral.DomainRelational

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalSource

open Library SnapshotData DomainRelationalData

/- Decoded source values retain kind, nominal enum/decimal/compound identity,
    and every compound payload. Text is a canonical UTF-8 byte vector, distinct
    from Bytes. Canonical decoding and nominal validation are adapter duties. -/
mutual
inductive Value where
  | integer (value : Int)
  | boolean (value : Bool)
  | enumeration (nominal : String) (tag : Nat)
  | decimal (nominal : String) (scaled : Int)
  | text (utf8 : List Nat)
  | bytes (value : List Nat)
  | bigint (value : Int)
  | recordFields (nominal : String) (fields : Fields)
  | variantEmpty (nominal tag : String)
  | variantPayload (nominal tag : String) (payload : Value)
inductive Fields where
  | nil
  | cons (name : String) (value : Value) (rest : Fields)
end

deriving instance DecidableEq for Value, Fields

def Fields.ofList : List (String × Value) → Fields
  | [] => .nil
  | (name, value) :: rest => .cons name value (ofList rest)

def Value.record (nominal : String) (fields : List (String × Value)) : Value :=
  .recordFields nominal (Fields.ofList fields)

def Value.variant (nominal tag : String) : Option Value → Value
  | none => .variantEmpty nominal tag
  | some payload => .variantPayload nominal tag payload

def Value.kind : Value → Kind
  | .integer _ => .integer
  | .boolean _ => .boolean
  | .enumeration .. => .enumeration
  | .decimal .. => .decimal
  | .text _ => .text
  | .bytes _ => .bytes
  | .bigint _ => .bigint
  | .recordFields .. => .record
  | .variantEmpty .. | .variantPayload .. => .variant

def compareInteger (left right : Int) : Ordering :=
  if left < right then .lt else if left = right then .eq else .gt

/-- Only the source-orderable kinds compare; distinct nominal declarations do
    not accidentally compare as their integer representations. -/
def compareValue : Value → Value → Option Ordering
  | .integer left, .integer right => some (compareInteger left right)
  | .boolean left, .boolean right => some (compareInteger (if left then 1 else 0) (if right then 1 else 0))
  | .enumeration ln left, .enumeration rn right =>
      if ln = rn then some (compareInteger left right) else none
  | .decimal ln left, .decimal rn right =>
      if ln = rn then some (compareInteger left right) else none
  | _, _ => none

/-- This record describes source FIELD interpretation, not materialization,
    sorting, aggregation, or admission. decoded records the external ingress
    domain, separately from rowValid. serializerBytes is the mathematical length
    of each selected JSON object (no surrounding page/array punctuation); its
    relation to the host serializer remains an explicit codec premise. -/
structure Interpretation (row item : Ty) where
  field : Field → Checked row → Option Value
  output : Checked item → List (String × Value)
  rootId : Checked row → Nat
  joinedId : Checked row → Nat
  ownerTenant : Checked row → Bool
  decoded : Checked row → Prop
  rowValid : Checked row → Bool
  protectedSources : Checked row → List Nat
  serializerBytes : Checked item → Nat

/-- Implicit IDs cannot be reinterpreted by a supplied field adapter. Missing
    field interpretations are explicit failure, never fabricated defaults. -/
def readField (source : Interpretation row item) (field : Field) (value : Checked row) : Option Value :=
  if field.name = "id" then some (.integer (if field.joined then source.joinedId value else source.rootId value))
  else source.field field value

def projectionModel (source : Interpretation row item) (root : Table) (joined : Option Table)
    (q : Query) (value : Checked row) : List (String × Option Value) :=
  q.projection.map fun name => (name, (qualify root joined name).bind fun field => readField source field value)

def filterModel (source : Interpretation row item) (root : Table) (joined : Option Table)
    (bindings : List (String × Value)) (value : Checked row) : Bool :=
  source.ownerTenant value && bindings.all (fun (name, expected) =>
    match qualify root joined name with
    | none => false
    | some field => decide (readField source field value = some expected))

/-- Declared ordering precedes BOTH ID tie-breakers, even when a declared
    column already names a.id. Equal keys retain duplicate rows. -/
def compareRows (source : Interpretation row item) (root : Table) (joined : Option Table)
    (left right : Checked row) : List String → Option Ordering
  | [] =>
    let ids := compareInteger (source.rootId left) (source.rootId right)
    if ids = .eq then some (compareInteger (source.joinedId left) (source.joinedId right)) else some ids
  | name :: rest => do
    let field ← qualify root joined name
    let leftValue ← readField source field left
    let rightValue ← readField source field right
    let result ← compareValue leftValue rightValue
    if result = .eq then compareRows source root joined left right rest else some result

def ordered (source : Interpretation row item) (root : Table) (joined : Option Table)
    (q : Query) (left right : Checked row) : Bool :=
  match compareRows source root joined left right q.order with
  | some .lt | some .eq => true
  | _ => false

def aggregateField (source : Interpretation row item) (root : Table) (joined : Option Table)
    (q : Query) (value : Checked row) : Option Int :=
  match q.aggregate with
  | .absent => none
  | .count => some 1
  | .sum name => do
    let field ← qualify root joined name
    let fieldValue ← readField source field value
    match fieldValue with
    | .integer number => some number
    | _ => none

def referencedFields (q : Query) : List String :=
  q.filters ++ q.projection ++ q.order ++ match q.aggregate with
    | .sum name => [name]
    | _ => []

/-- Source clients must supply proofs of all specialization boundaries. This is
    not an allow flag: dropping a projected record field, changing an order/tie,
    replacing an aggregate, omitting an off-page source, or lying about bytes
    fails a specific universally quantified equation. -/
structure Coherent (source : Interpretation row item) (root : Table) (joined : Option Table)
    (catalog : List ForeignKey) (q : Query) (bindings : List (String × Value)) (p : Plan row item) : Prop where
  descriptor : validate root joined catalog q = true
  arguments : bindings.map Prod.fst = q.filters
  selection : ∀ value, DomainAuthority.truth (p.select.meaning value) = filterModel source root joined bindings value
  validity : ∀ value, DomainAuthority.truth (p.valid.meaning value) = source.rowValid value
  projection : ∀ value, (source.output (p.project.meaning value)).map (fun (name, field) => (name, some field)) =
    projectionModel source root joined q value
  ordering : ∀ left right, p.order.le left right = ordered source root joined q left right
  provenance : ∀ value, sequenceValues (p.sources.meaning value) = (source.protectedSources value).map Checked.nat
  aggregate : ∀ value, p.delta.map (fun delta => SignedWord.signedValue (Binary.decode (delta.meaning value))) =
    aggregateField source root joined q value
  aggregateWidth : ∀ delta, p.delta = some delta → ∀ value, (Binary.decode (delta.meaning value)).length = 64
  cardinality : p.cardinality = q.cardinality
  bytes : ∀ value, source.decoded value → source.rowValid value = true →
    FixedWord.value 64 (p.bytes.meaning (p.project.meaning value)) = source.serializerBytes (p.project.meaning value)
  fieldKinds : ∀ name field value, name ∈ referencedFields q →
    qualify root joined name = some field → source.rowValid value = true →
    ∃ interpreted, readField source field value = some interpreted ∧ interpreted.kind = field.kind
  rootBounds : ∀ value, source.rootId value < 2^63
  joinedBounds : ∀ value, source.joinedId value < 2^63

def definition (p : Plan row item) :
    Module.Definition (PureFunction (.product Binding (.list row)) (.option (Content item))) :=
  ⟨⟨"domain.relational.source-bound", 1⟩, (DomainRelational.client p).val⟩

def specification (source : Interpretation row item) (root : Table) (joined : Option Table)
    (catalog : List ForeignKey) (q : Query) (bindings : List (String × Value)) (p : Plan row item) :
    Module.Specification (PureFunction (.product Binding (.list row)) (.option (Content item))) :=
  ⟨⟨"domain.relational.source-coherence", 1⟩, fun f =>
    Coherent source root joined catalog q bindings p ∧ ∀ input,
      f.meaning input = Library.optional (materializeModel p input.parts.1 (sequenceValues input.parts.2))⟩

theorem certificate (source : Interpretation row item) (root : Table) (joined : Option Table)
    (catalog : List ForeignKey) (q : Query) (bindings : List (String × Value)) (p : Plan row item) :
    Module.Certificate (Coherent source root joined catalog q bindings p)
      (specification source root joined catalog q bindings p) (definition p) :=
  ⟨fun coherence => ⟨coherence, fun input => (DomainRelational.client p).property.2 input⟩⟩

def client (source : Interpretation row item) (root : Table) (joined : Option Table)
    (catalog : List ForeignKey) (q : Query) (bindings : List (String × Value)) (p : Plan row item)
    (coherence : Coherent source root joined catalog q bindings p) :=
  Module.importDefinition (definition p) (specification source root joined catalog q bindings p)
    (certificate source root joined catalog q bindings p) coherence

theorem output_linkage (source : Interpretation row item) (root : Table) (joined : Option Table)
    (catalog : List ForeignKey) (q : Query) (bindings : List (String × Value)) (p : Plan row item)
    (coherence : Coherent source root joined catalog q bindings p) (binding : Checked Binding)
    (rows : List (Checked row)) (content : Checked (Content item))
    (success : materializeModel p binding rows = some content) :
    (sequenceValues ((DomainSnapshot.rows item Totals).meaning content)).map
      (fun output => (source.output output).map fun (name, value) => (name, some value)) =
      (selected p rows).map (projectionModel source root joined q) := by
  rw [materialize_payloads p binding rows content success, List.map_map]
  apply List.map_congr_left
  intro value _
  exact coherence.projection value

theorem provenance_linkage (source : Interpretation row item) (root : Table) (joined : Option Table)
    (catalog : List ForeignKey) (q : Query) (bindings : List (String × Value)) (p : Plan row item)
    (coherence : Coherent source root joined catalog q bindings p) (binding : Checked Binding)
    (rows : List (Checked row)) (content : Checked (Content item))
    (success : materializeModel p binding rows = some content) :
    sequenceValues ((DomainSnapshot.sources item Totals).meaning content) =
      (selected p rows).flatMap (fun value => (source.protectedSources value).map Checked.nat) := by
  rw [materialize_provenance p binding rows content success]
  induction selected p rows with
  | nil => rfl
  | cons value rest ih => simp only [List.flatMap_cons, coherence.provenance value, ih]

/-- Foreign-key predicates are independently bound to the first matching
    catalog declaration, not to an arbitrary caller-supplied join relation. -/
def foreignMatch (source : Interpretation (.product left right) item) (root target : Table)
    (edge : ForeignKey) (pair : Checked (.product left right)) : Bool :=
  edge.fields.all fun names =>
    match qualify root none names.1, qualify target none names.2 with
    | some lhs, some rhs =>
      match readField source lhs pair, readField source { rhs with joined := true } pair with
      | some leftValue, some rightValue => decide (leftValue = rightValue)
      | _, _ => false
    | _, _ => false

structure JoinCoherent (source : Interpretation (.product left right) item) (root target : Table)
    (catalog : List ForeignKey) (edge : ForeignKey) (predicate : PureFunction (.product left right) .boolean) : Prop where
  declared : catalog.find? (fun entry => entry.source == root.name && entry.target == target.name) = some edge
  nonempty : edge.fields ≠ []
  predicate : ∀ pair, DomainAuthority.truth (predicate.meaning pair) = foreignMatch source root target edge pair

theorem join_linkage (source : Interpretation (.product left right) item) (root target : Table)
    (catalog : List ForeignKey) (edge : ForeignKey) (predicate : PureFunction (.product left right) .boolean)
    (coherence : JoinCoherent source root target catalog edge predicate)
    (lhs : List (Checked left)) (rhs : List (Checked right)) :
    DomainRelational.joinModel predicate lhs rhs = lhs.flatMap (fun left =>
      (rhs.filter fun right => foreignMatch source root target edge (.pair left right)).map (Checked.pair left)) := by
  simp only [DomainRelational.joinModel, DomainRelational.joinOneModel, coherence.predicate]

end Ral.DomainRelationalSource
