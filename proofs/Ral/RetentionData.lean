import Ral.SnapshotData
import Ral.BinaryNatural
import Ral.LibrarySort

namespace Ral.RetentionData

open PureTerm Library SnapshotData

/- Runtime refinement boundary (evolution.rs:516-564): the adapter obtains the
   complete table-scoped snapshot, retained IDs, canonical schema description and
   optional history generation from one IMMEDIATE transaction. Each Entry.second
   is the actual read_row result for Entry.first's ID. Read/type/schema-discovery
   failures abort, rather than replacing facts or omitting rows. The row validator
   must bind the duplicated expiry/hold projections to the full payload and prove
   the source's validate_row predicate, including its declared numeric bounds.
   Signed wire values go through DomainRetention.checkedNatural/admitRow; a None
   aborts admission of the whole snapshot. Production i64 wire-range checks remain
   adapter obligations; this library does not impose a smaller numeric limit.
   Exact identity equality computes the schema/history guard on those data; it
   does not authenticate an arbitrary caller-supplied description of a database.
   The proposal has no database side effect until the adapter inserts tombstones
   and deletes rows together in one transaction. CommitEvidence is required for
   a statement about the actual committed state. No DB/OS axiom is introduced. -/

abbrev Number := BinaryNatural.type
/-- Left encodes -(magnitude+1); right encodes a nonnegative integer. -/
abbrev Signed := Ty.sum Number Number
abbrev Identity := Ty.list .nat
/-- id, absolute expiry, hold, complete source row payload. -/
abbrev Row (payload : Ty) := Ty.product Number (.product Number (.product Number payload))
/-- Query snapshot followed by the row reread inside the same transaction. -/
abbrev Entry (payload : Ty) := Ty.product (Row payload) (Row payload)
/-- Signed clock; exact schema identity; current and presented history identities;
    table-scoped tombstones; complete source/reread vector. History identities are
    injective encodings of Option generation, including the legacy None case. -/
abbrev Input (payload : Ty) := Ty.product Signed
  (.product Identity (.product Identity (.product Identity
    (.product (.list Number) (.list (Entry payload))))))
abbrev Proposal := Ty.product (.list Number) (.list Number)
abbrev Result := Ty.sum .nat Proposal

/-- Validation is executable certified code, never a caller-supplied authoritative
    Boolean. Instantiating this record with the production table requires proving
    its predicate equivalent to that table's source-declared validate_row rules.
    The schema identity includes table and retention declaration, not just version. -/
structure Policy (payload : Ty) where
  schema : Checked Identity
  valid : Checked (Row payload) → Bool
  validate : PureFunction (Row payload) .boolean
  correct : ∀ row, validate.meaning row = boolean (valid row)

def idOf (row : Checked (Row payload)) : Nat := BinaryNatural.value row.parts.1
def expiryOf (row : Checked (Row payload)) : Nat := BinaryNatural.value row.parts.2.parts.1
def holdOf (row : Checked (Row payload)) : Nat := BinaryNatural.value row.parts.2.parts.2.parts.1

def clock (x : Checked (Input payload)) : Nat :=
  match x.parts.1.branch with
  | .inl n => BinaryNatural.value n
  | .inr n => BinaryNatural.value n

def nonnegative (x : Checked Signed) : Bool :=
  match x.branch with | .inl _ => false | .inr _ => true

def schemaOf (x : Checked (Input payload)) := x.parts.2.parts.1
def historyOf (x : Checked (Input payload)) := x.parts.2.parts.2.parts.1
def presentedOf (x : Checked (Input payload)) := x.parts.2.parts.2.parts.2.parts.1
def tombstonesOf (x : Checked (Input payload)) :=
  (sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.1).map BinaryNatural.value
def entriesOf (x : Checked (Input payload)) :=
  sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.2

def eligible (now : Nat) (row : Checked (Row payload)) : Bool :=
  decide (expiryOf row ≤ now) && decide (holdOf row = 0)

def idCompare : PureFunction (.product (Entry payload) (Entry payload)) .boolean :=
  (call BinaryNatural.lessEqual
    (pair (first (first (first (ref .zero))))
      (first (first (second (ref .zero)))))).toFunction

def idOrder (payload : Ty) : Order (Entry payload) where
  compare := idCompare
  le a b := decide (idOf a.parts.1 ≤ idOf b.parts.1)
  compare_spec a b := BinaryNatural.lessEqual_checked _ _
  transitive := by intro a b c ab bc; simp only [decide_eq_true_eq] at *; omega
  total := by intro a b; simp only [decide_eq_true_eq]; omega

/-- Independent sequence specification: SQL ORDER BY id LIMIT 128, not an
    arbitrary cap on table size, identifier magnitude, or clock magnitude. -/
def selected (x : Checked (Input payload)) : List (Checked (Entry payload)) :=
  (sortModel (idOrder payload) ((entriesOf x).filter (fun e => eligible (clock x) e.parts.1))).take 128

def rowOK (policy : Policy payload) (x : Checked (Input payload))
    (entry : Checked (Entry payload)) : Bool :=
  policy.valid entry.parts.2 &&
    (eligible (clock x) entry.parts.2 &&
      (decide (idOf entry.parts.1 = idOf entry.parts.2) &&
        decide (idOf entry.parts.1 ∉ tombstonesOf x)))

def ids (x : Checked (Input payload)) : List (Checked Number) :=
  (selected x).map (fun e => e.parts.1.parts.1)

def proposal (x : Checked (Input payload)) : Checked Proposal :=
  .pair (sequence (ids x)) (sequence (ids x))

/-- Error codes: 1 invalid clock, 2 absent source policy, 3 schema mismatch,
    4 history mismatch (including required/missing), 5 failed row recheck.
    A right result is only a proposal, never a claim of successful DB commit. -/
def prepare (policy : Option (Policy payload)) (x : Checked (Input payload)) : Checked Result :=
  if nonnegative x.parts.1 then
    match policy with
    | none => .left (.nat 2)
    | some p =>
      if schemaOf x = p.schema then
        if historyOf x = presentedOf x then
          if (selected x).all (rowOK p x) then .right (proposal x) else .left (.nat 5)
        else .left (.nat 4)
      else .left (.nat 3)
  else .left (.nat 1)

/-- Reusable context-carrying structural filter. No host callback is executed. -/
def filterBody (predicate : PureFunction (.product ctx item) .boolean) :
    PureTerm [.sum .unit (.product item (.list item)), .product ctx (.list item)] (.list item) :=
  cases (ref .zero) (literal (sequence []))
    (cases (call predicate (pair (first (ref (.successor (.successor .zero)))) (first (ref .zero))))
      (sequenceCons (first (ref (.successor .zero))) (second (ref (.successor .zero))))
      (second (ref (.successor .zero))))

def filterWith (predicate : PureFunction (.product ctx item) .boolean) :
    PureFunction (.product ctx (.list item)) (.list item) :=
  (sequenceFold (second (ref .zero)) (filterBody predicate)).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem filter_loop (predicate : PureFunction (.product ctx item) .boolean)
    (model : Checked ctx → Checked item → Bool)
    (correct : ∀ c row, predicate.meaning (.pair c row) = boolean (model c row))
    (env : Environment [.product ctx (.list item)]) (values : List (Checked item)) :
    (sequenceFoldRun (filterBody predicate) env values).value =
      sequence (values.filter (model (env .zero).parts.1)) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change ((filterBody predicate).run (env.cons (.right (.pair head
      (sequenceFoldRun (filterBody predicate) env tail).value)))).value = _
    rw [ih]
    simp only [filterBody, cases_value, call_value, pair_value, first_value, second_value,
      ref_value, Environment.cons, Checked.branch_right, Checked.parts_pair, correct]
    cases h : model (env .zero).parts.1 head <;>
      simp [h, boolean, Checked.branch_left, Checked.branch_right,
        sequenceCons_value, first_value, second_value, ref_value, Environment.cons,
        Checked.parts_pair] <;> rfl

theorem filterWith_spec (predicate : PureFunction (.product ctx item) .boolean)
    (model : Checked ctx → Checked item → Bool)
    (correct : ∀ c row, predicate.meaning (.pair c row) = boolean (model c row))
    (x : Checked (.product ctx (.list item))) :
    (filterWith predicate).meaning x =
      sequence ((sequenceValues x.parts.2).filter (model x.parts.1)) :=
  filter_loop predicate model correct (Environment.empty.cons x) _

def allBody (predicate : PureFunction (.product ctx item) .boolean) :
    PureTerm [.sum .unit (.product item .boolean), .product ctx (.list item)] .boolean :=
  cases (ref .zero) (literal (boolean true))
    (call DomainAuthority.conjunction (pair
      (call predicate (pair (first (ref (.successor (.successor .zero)))) (first (ref .zero))))
      (second (ref .zero))))

def allWith (predicate : PureFunction (.product ctx item) .boolean) :
    PureFunction (.product ctx (.list item)) .boolean :=
  (sequenceFold (second (ref .zero)) (allBody predicate)).toFunction

theorem all_loop (predicate : PureFunction (.product ctx item) .boolean)
    (model : Checked ctx → Checked item → Bool)
    (correct : ∀ c row, predicate.meaning (.pair c row) = boolean (model c row))
    (env : Environment [.product ctx (.list item)]) (values : List (Checked item)) :
    (sequenceFoldRun (allBody predicate) env values).value =
      boolean (values.all (model (env .zero).parts.1)) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change DomainAuthority.conjunction.meaning (.pair
      (predicate.meaning (.pair (env .zero).parts.1 head))
      (sequenceFoldRun (allBody predicate) env tail).value) = _
    rw [ih, correct, DomainAuthority.conjunction_spec,
      DomainAuthority.truth_boolean, DomainAuthority.truth_boolean]
    rfl

theorem allWith_spec (predicate : PureFunction (.product ctx item) .boolean)
    (model : Checked ctx → Checked item → Bool)
    (correct : ∀ c row, predicate.meaning (.pair c row) = boolean (model c row))
    (x : Checked (.product ctx (.list item))) :
    (allWith predicate).meaning x =
      boolean ((sequenceValues x.parts.2).all (model x.parts.1)) :=
  all_loop predicate model correct (Environment.empty.cons x) _

theorem selected_bounded (x : Checked (Input payload)) : (selected x).length ≤ 128 := by
  simp only [selected, List.length_take]; exact Nat.min_le_left _ _

theorem selected_ordered (x : Checked (Input payload)) :
    (selected x).Pairwise (fun a b => idOf a.parts.1 ≤ idOf b.parts.1) := by
  have h := (sortModel_sorted (idOrder payload)
    ((entriesOf x).filter (fun e => eligible (clock x) e.parts.1))).take (i := 128)
  simpa only [selected, idOrder, decide_eq_true_eq] using h

theorem selected_eligible (x : Checked (Input payload)) (entry : Checked (Entry payload))
    (member : entry ∈ selected x) : entry ∈ entriesOf x ∧ eligible (clock x) entry.parts.1 = true := by
  have h := List.mem_of_mem_take member
  have original := (sortModel_perm (idOrder payload)
    ((entriesOf x).filter (fun e => eligible (clock x) e.parts.1))).mem_iff.mp h
  exact List.mem_filter.mp original

theorem proposal_paired (x : Checked (Input payload)) :
    (proposal x).parts.1 = (proposal x).parts.2 := rfl

/-- Adapter semantics for one atomic DB transaction. The two lists in Proposal
    MUST be interpreted as insert-tombstone and delete-row within the SAME commit.
    This definition is not an assertion about SQLite, isolation, or durability. -/
def applyRows (deleted : List Nat) (rows : List (Checked (Row payload))) :=
  rows.filter (fun row => !deleted.contains (idOf row))
def applyTombstones (deleted old : List Nat) := old ++ deleted

theorem no_new_rows (deleted : List Nat) (rows : List (Checked (Row payload)))
    (row : Checked (Row payload)) (present : row ∈ applyRows deleted rows) : row ∈ rows :=
  (List.mem_filter.mp present).1

theorem unchanged_unselected (deleted : List Nat) (rows : List (Checked (Row payload)))
    (row : Checked (Row payload)) (notSelected : idOf row ∉ deleted) :
    row ∈ applyRows deleted rows ↔ row ∈ rows := by
  simp [applyRows, notSelected]

theorem tombstones_monotone (deleted old : List Nat) (id : Nat) (present : id ∈ old) :
    id ∈ applyTombstones deleted old := List.mem_append_left _ present

theorem deleted_tombstoned (deleted old : List Nat) (id : Nat) (present : id ∈ deleted) :
    id ∈ applyTombstones deleted old := List.mem_append_right _ present

theorem no_resurrection (deleted old : List Nat) (rows : List (Checked (Row payload)))
    (consistent : ∀ row ∈ rows, idOf row ∉ old) :
    ∀ row ∈ applyRows deleted rows, idOf row ∉ applyTombstones deleted old := by
  intro row member
  obtain ⟨original, retained⟩ := List.mem_filter.mp member
  have fresh := consistent row original
  have notDeleted : idOf row ∉ deleted := by simpa using retained
  simp [applyTombstones, fresh, notDeleted]

/-- Mathematical identifiers corresponding to the two executable intent vectors. -/
def deletedIds (x : Checked (Input payload)) : List Nat :=
  (selected x).map (fun e => idOf e.parts.1)

theorem proposal_ids (x : Checked (Input payload)) :
    (sequenceValues (proposal x).parts.1).map BinaryNatural.value = deletedIds x := by
  simp only [proposal, Checked.parts_pair, sequenceValues_sequence, ids, List.map_map,
    deletedIds, idOf, Function.comp_def]

theorem proposal_count (x : Checked (Input payload)) :
    (sequenceValues (proposal x).parts.1).length ≤ 128 := by
  simpa only [proposal, Checked.parts_pair, sequenceValues_sequence, ids, List.length_map]
    using selected_bounded x

theorem rechecked_rows (policy : Policy payload) (x : Checked (Input payload))
    (valid : (selected x).all (rowOK policy x) = true)
    (entry : Checked (Entry payload)) (member : entry ∈ selected x) :
    policy.valid entry.parts.2 = true ∧
      eligible (clock x) entry.parts.2 = true ∧
      idOf entry.parts.1 = idOf entry.parts.2 ∧
      idOf entry.parts.1 ∉ tombstonesOf x := by
  have checked := List.all_eq_true.mp valid entry member
  simpa only [rowOK, Bool.and_eq_true, decide_eq_true_eq] using checked

theorem selected_not_tombstoned (policy : Policy payload) (x : Checked (Input payload))
    (valid : (selected x).all (rowOK policy x) = true) :
    ∀ id ∈ deletedIds x, id ∉ tombstonesOf x := by
  intro id member
  obtain ⟨entry, present, equal⟩ := List.mem_map.mp member
  subst id
  exact (rechecked_rows policy x valid entry present).2.2.2

/-- A real table's unique primary key supplies this premise. It is not inferred
    from P0 typing, nor from the source/reread vector having a Boolean flag. -/
def UniqueSource (x : Checked (Input payload)) : Prop :=
  ∀ a ∈ entriesOf x, ∀ b ∈ entriesOf x,
    idOf a.parts.1 = idOf b.parts.1 → a.parts.1 = b.parts.1

theorem ineligible_id_not_selected (x : Checked (Input payload)) (unique : UniqueSource x)
    (entry : Checked (Entry payload)) (present : entry ∈ entriesOf x)
    (ineligible : eligible (clock x) entry.parts.1 = false) :
    idOf entry.parts.1 ∉ deletedIds x := by
  intro member
  obtain ⟨other, selectedMember, equal⟩ := List.mem_map.mp member
  obtain ⟨original, eligibleOther⟩ := selected_eligible x other selectedMember
  have same := unique other original entry present equal
  rw [same, ineligible] at eligibleOther
  cases eligibleOther

theorem ineligible_unchanged (x : Checked (Input payload)) (unique : UniqueSource x)
    (entry : Checked (Entry payload)) (present : entry ∈ entriesOf x)
    (ineligible : eligible (clock x) entry.parts.1 = false)
    (rows : List (Checked (Row payload))) :
    entry.parts.1 ∈ applyRows (deletedIds x) rows ↔ entry.parts.1 ∈ rows :=
  unchanged_unselected _ _ _ (ineligible_id_not_selected x unique entry present ineligible)

theorem held_unchanged (x : Checked (Input payload)) (unique : UniqueSource x)
    (entry : Checked (Entry payload)) (present : entry ∈ entriesOf x)
    (held : holdOf entry.parts.1 ≠ 0) (rows : List (Checked (Row payload))) :
    entry.parts.1 ∈ applyRows (deletedIds x) rows ↔ entry.parts.1 ∈ rows :=
  ineligible_unchanged x unique entry present (by simp [eligible, held]) rows

theorem unexpired_unchanged (x : Checked (Input payload)) (unique : UniqueSource x)
    (entry : Checked (Entry payload)) (present : entry ∈ entriesOf x)
    (unexpired : clock x < expiryOf entry.parts.1) (rows : List (Checked (Row payload))) :
    entry.parts.1 ∈ applyRows (deletedIds x) rows ↔ entry.parts.1 ∈ rows :=
  ineligible_unchanged x unique entry present (by simp [eligible, Nat.not_le.mpr unexpired]) rows

end Ral.RetentionData
