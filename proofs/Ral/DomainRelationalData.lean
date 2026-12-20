import Ral.DomainCollection
import Ral.DomainSnapshot
import Ral.RetentionData

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalData

open Library SnapshotData

inductive Kind where
  | integer | boolean | enumeration | decimal | text | bytes | bigint | record | variant
  deriving DecidableEq, Repr

def orderable : Kind → Bool
  | .integer | .boolean | .enumeration | .decimal => true
  | _ => false

structure Table where
  name : String
  fields : List (String × Kind)
  deriving DecidableEq, Repr

structure ForeignKey where
  source : String
  target : String
  fields : List (String × String)
  deriving DecidableEq, Repr

structure Field where
  joined : Bool
  name : String
  kind : Kind
  deriving DecidableEq, Repr

/-- The separator and aliases are ASCII bytes; valid UTF-8 cannot hide an ASCII
    period inside a multibyte character. Structural parsing avoids the legacy
    opaque String.Pos.Raw.extract used by String.splitOn. No source field name
    is privileged: names are matched exactly against the supplied catalog. -/
def qualifyName (name : String) : Option (Bool × List UInt8) :=
  let bytes := name.toUTF8.toList
  match bytes with
  | alias :: delimiter :: field =>
    if delimiter == 46 && (alias == 97 || alias == 98) then
      if field.contains 46 then none else some (alias == 98, field)
    else if bytes.contains 46 then none else some (false, bytes)
  | _ => if bytes.contains 46 then none else some (false, bytes)

/-- Qualification uses exactly a/b, with unqualified names selecting a. The id
    field is implicit, nonnegative i64 and eligible for ordering and sum. The
    catalog's matching spelling is retained without decoding a substring. -/
def qualify (root : Table) (joined : Option Table) (name : String) : Option Field := do
  let (alias, field) ← qualifyName name
  let source ← if alias then joined else some root
  if field == "id".toUTF8.toList then return ⟨alias, "id", .integer⟩
  let entry ← source.fields.find? (fun entry => entry.1.toUTF8.toList == field)
  return ⟨alias, entry.1, entry.2⟩

inductive Cardinality where
  | many | optional | one
  deriving DecidableEq, Repr

inductive Aggregate where
  | absent | count | sum (field : String)
  deriving DecidableEq, Repr

structure Query where
  filters : List String
  projection : List String
  order : List String
  limit : Nat
  aggregate : Aggregate
  cardinality : Cardinality
  deriving DecidableEq, Repr

/-- This is descriptor validation, not a parser. Duplicate JSON keys, exact
    aggregate-object keys and canonical value decoding belong to ingress. -/
def validate (root : Table) (joined : Option Table) (catalog : List ForeignKey) (q : Query) : Bool :=
  !q.projection.isEmpty && !q.order.isEmpty && decide (1 ≤ q.limit ∧ q.limit ≤ 100) &&
  (match joined with
    | none => true
    | some target => catalog.any (fun edge => edge.source == root.name && edge.target == target.name &&
        !edge.fields.isEmpty && edge.fields.all (fun pair =>
          (qualify root none pair.1).isSome && (qualify target none pair.2).isSome))) &&
  (q.filters ++ q.projection).all (fun name => (qualify root joined name).isSome) &&
  q.order.all (fun name => ((qualify root joined name).map (fun f => orderable f.kind)).getD false) &&
  (match q.aggregate with
    | .absent | .count => true
    | .sum field => q.projection.contains field &&
        ((qualify root joined field).map (fun f => f.kind == .integer)).getD false)

def cardinalityAllowed (cardinality : Cardinality) (count : Nat) : Bool :=
  match cardinality with
  | .many => true
  | .optional => decide (count ≤ 1)
  | .one => decide (count = 1)

/-- Root and joined identities are retained alongside each payload before any
    page is taken. The final flat source vector contains injective table+row
    encodings; public rows may legitimately supply an empty protected vector. -/
abbrev Materialized (item : Ty) := Ty.product item (.list .nat)
abbrev Totals := Ty.product .nat (.option Binary.word)
abbrev Content (item : Ty) := SnapshotData.Content item Totals

/-- A descriptor specialization supplies FIELD operations, never an opaque
    materialization/aggregate oracle. The library implements every traversal,
    duplicate-preserving join, sort, projection, sum and admission step.
    valid is current typed-row/invariant/read-authorization checking, distinct
    from the owner/tenant SQL selection predicate. Its false result rejects the
    WHOLE materialization rather than dropping an invalid selected row. -/
structure Plan (row item : Ty) where
  select : PureFunction row .boolean
  valid : PureFunction row .boolean
  project : PureFunction row item
  sources : PureFunction row (.list .nat)
  bytes : PureFunction item Scalar
  order : Order row
  delta : Option (PureFunction row Binary.word)
  cardinality : Cardinality

/-- Full semantic vectors, before LIMIT; no fidelity assumption about this
    algorithm appears in any contract. SQL completeness remains an adapter duty. -/
def selected (p : Plan row item) (rows : List (Checked row)) : List (Checked row) :=
  sortModel p.order (rows.filter fun row => DomainAuthority.truth (p.select.meaning row))
def window (p : Plan row item) (rows : List (Checked row)) := (selected p rows).take 1001

def projected (p : Plan row item) (rows : List (Checked row)) := rows.map p.project.meaning
def provenance (p : Plan row item) (rows : List (Checked row)) :=
  rows.flatMap fun row => sequenceValues (p.sources.meaning row)

def aggregate (p : Plan row item) (rows : List (Checked row)) : Option (Option (List Bool)) :=
  match p.delta with
  | none => some none
  | some delta => (DomainCollectionData.foldWords (some DomainCollectionData.zeroWord)
      (rows.map fun row => Binary.decode (delta.meaning row))).map some

def byteStep (acc : Option (Checked Scalar)) (size : Checked Scalar) : Option (Checked Scalar) :=
  acc.bind fun previous => FixedWord.checkedAddModel 64 previous size

def byteTotal (p : Plan row item) (rows : List (Checked row)) : Option (Checked Scalar) :=
  (rows.map fun row => p.bytes.meaning (p.project.meaning row)).foldl byteStep
    (some (FixedWord.ofNat 64 0))

def packed (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row))
    (sum : Option (List Bool)) : Checked (Content item) :=
  .pair binding (.pair (sequence (projected p rows))
    (.pair (sequence (provenance p rows))
      (.pair (.nat rows.length) (Library.optional (sum.map Binary.encode)))))

def admit (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :
    Option (Checked (Content item)) := do
  if !(decide (rows.length ≤ 1000) && cardinalityAllowed p.cardinality rows.length &&
      rows.all (fun row => DomainAuthority.truth (p.valid.meaning row))) then none else do
    let sum ← aggregate p rows
    let bytes ← byteTotal p rows
    if scalarValue bytes ≤ 8 * 1024 * 1024 then some (packed p binding rows sum) else none

def materializeModel (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :=
  admit p binding (window p rows)

theorem selected_permutation (p : Plan row item) (rows : List (Checked row)) :
    (selected p rows).Perm (rows.filter fun row => DomainAuthority.truth (p.select.meaning row)) :=
  sortModel_perm _ _

theorem selected_ordered (p : Plan row item) (rows : List (Checked row)) :
    (selected p rows).Pairwise (fun a b => p.order.le a b = true) := sortModel_sorted _ _

theorem selected_membership (p : Plan row item) (rows : List (Checked row)) (row : Checked row) :
    row ∈ selected p rows ↔ row ∈ rows ∧ DomainAuthority.truth (p.select.meaning row) = true := by
  rw [(selected_permutation p rows).mem_iff, List.mem_filter]

theorem sentinel_rejects (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row))
    (oversized : 1000 < (selected p rows).length) : materializeModel p binding rows = none := by
  have size : (window p rows).length = 1001 := by
    simp only [window, List.length_take]
    omega
  have over : decide ((window p rows).length ≤ 1000) = false := by
    rw [size]
    decide
  unfold materializeModel admit
  rw [over]
  rfl

theorem packed_payloads (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row))
    (sum : Option (List Bool)) :
    sequenceValues ((DomainSnapshot.rows item Totals).meaning (packed p binding rows sum)) = projected p rows := by
  simp only [DomainSnapshot.rows, packed, PureTerm.toFunction_meaning, PureTerm.first_value,
    PureTerm.second_value, PureTerm.ref_value, Environment.cons, Checked.parts_pair,
    sequenceValues_sequence]

theorem packed_sources (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row))
    (sum : Option (List Bool)) :
    sequenceValues ((DomainSnapshot.sources item Totals).meaning (packed p binding rows sum)) = provenance p rows := by
  simp only [DomainSnapshot.sources, packed, PureTerm.toFunction_meaning, PureTerm.first_value,
    PureTerm.second_value, PureTerm.ref_value, Environment.cons, Checked.parts_pair,
    sequenceValues_sequence]

/-- Full-source linkage, including sources beyond the first page. Snapshot
    currentAllowed compares this complete vector and fresh fact-vector length. -/
theorem provenance_contains (p : Plan row item) (rows : List (Checked row)) (key : Checked .nat) :
    key ∈ provenance p rows ↔ ∃ row ∈ rows, key ∈ sequenceValues (p.sources.meaning row) := by
  exact List.mem_flatMap

/-- Decompose checked admission before instantiating its machine-word type.
    This keeps Option control-flow proofs independent of bit representation. -/
private theorem checkedBind_success {α β γ : Type}
    (first : Option α) (second : Option β) (allowed : β → Prop) [DecidablePred allowed]
    (packValue : α → γ) (value : γ)
    (success : (first.bind fun a => second.bind fun b =>
      if allowed b then some (packValue a) else none) = some value) :
    ∃ a b, first = some a ∧ second = some b ∧ allowed b ∧ value = packValue a := by
  cases first with
  | none => cases success
  | some a =>
    cases second with
    | none => cases success
    | some b =>
      by_cases permitted : allowed b
      · simp only [Option.bind_some, if_pos permitted, Option.some.injEq] at success
        exact ⟨a, b, rfl, rfl, permitted, success.symm⟩
      · simp only [Option.bind_some, if_neg permitted] at success
        cases success

/-- Admission exposes the exact materialization, successful arithmetic, full
    row validation and production bounds. There is no successful truncated
    content and no unlinked caller-supplied provenance vector. -/
theorem admit_success (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (content : Checked (Content item))
    (success : admit p binding rows = some content) :
    rows.length ≤ 1000 ∧ cardinalityAllowed p.cardinality rows.length = true ∧
      rows.all (fun row => DomainAuthority.truth (p.valid.meaning row)) = true ∧
      ∃ sum bytes, aggregate p rows = some sum ∧ byteTotal p rows = some bytes ∧
        scalarValue bytes ≤ 8 * 1024 * 1024 ∧ content = packed p binding rows sum := by
  unfold admit at success
  cases guard : decide (rows.length ≤ 1000) && cardinalityAllowed p.cardinality rows.length &&
    rows.all (fun row => DomainAuthority.truth (p.valid.meaning row)) with
  | false =>
    rw [guard] at success
    change (none : Option (Checked (Content item))) = some content at success
    cases success
  | true =>
    rw [guard] at success
    change (aggregate p rows).bind (fun sum => (byteTotal p rows).bind (fun bytes =>
      if scalarValue bytes ≤ 8 * 1024 * 1024 then some (packed p binding rows sum) else none)) =
        some content at success
    have guards : rows.length ≤ 1000 ∧ cardinalityAllowed p.cardinality rows.length = true ∧
        rows.all (fun row => DomainAuthority.truth (p.valid.meaning row)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using guard
    refine ⟨guards.1, guards.2.1, guards.2.2, ?_⟩
    exact checkedBind_success
      (α := Option (List Bool)) (β := Checked Scalar) (γ := Checked (Content item))
      (aggregate p rows) (byteTotal p rows)
      (fun bytes => scalarValue bytes ≤ 8 * 1024 * 1024)
      (fun sum => packed p binding rows sum) content success

theorem materialize_complete (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (content : Checked (Content item))
    (success : materializeModel p binding rows = some content) :
    (selected p rows).length ≤ 1000 ∧
      ∃ sum, content = packed p binding (selected p rows) sum := by
  have bounded : (selected p rows).length ≤ 1000 := by
    by_cases small : (selected p rows).length ≤ 1000
    · exact small
    · have rejected := sentinel_rejects p binding rows (by omega)
      rw [rejected] at success
      cases success
  have exactWindow : window p rows = selected p rows := by
    apply List.take_of_length_le
    omega
  have admitted : admit p binding (selected p rows) = some content := by
    simpa only [materializeModel, exactWindow] using success
  obtain ⟨_, _, _, sum, bytes, _, _, _, equal⟩ := admit_success p binding _ content admitted
  exact ⟨bounded, sum, equal⟩

theorem materialize_provenance (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (content : Checked (Content item))
    (success : materializeModel p binding rows = some content) :
    sequenceValues ((DomainSnapshot.sources item Totals).meaning content) =
      (selected p rows).flatMap (fun row => sequenceValues (p.sources.meaning row)) := by
  obtain ⟨_, sum, same⟩ := materialize_complete p binding rows content success
  rw [same, packed_sources]
  rfl

theorem materialize_payloads (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (content : Checked (Content item))
    (success : materializeModel p binding rows = some content) :
    sequenceValues ((DomainSnapshot.rows item Totals).meaning content) =
      (selected p rows).map p.project.meaning := by
  obtain ⟨_, sum, same⟩ := materialize_complete p binding rows content success
  rw [same, packed_payloads]
  rfl

end Ral.DomainRelationalData
