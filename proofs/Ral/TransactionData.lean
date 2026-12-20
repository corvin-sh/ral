import Ral.DomainAuthority
import Ral.HistoryData
import Ral.BinaryNaturalAdd
import Ral.BinaryNaturalSubtract
import TransactionComposition
import Observability

namespace Ral.TransactionData
open PureTerm Library
set_option backward.isDefEq.respectTransparency.types false
attribute [local simp] Checked.parts_pair

/-- Complete immutable identity: operation, key, inbox ID, outbox ID, ordered
physical participants, producer (subject, tenant), binary amount and entire
payload. No digest or supplied equality decision replaces field comparison. -/
abbrev Identity := Ty.product (.product BinaryNatural.type
  (.product BinaryNatural.type (.product BinaryNatural.type BinaryNatural.type)))
  (.product (.product BinaryNatural.type BinaryNatural.type)
    (.product DomainAuthority.Identity (.product BinaryNatural.type (.list .nat))))
abbrev Balances := Ty.product BinaryNatural.type BinaryNatural.type
abbrev Receipt (state : Ty) := Ty.product Identity state
abbrev Table (item : Ty) := Ty.list (.product BinaryNatural.type item)
abbrev Audit (state : Ty) := Ty.product Identity (.product state state)
/-- Generation and ordinary-key namespace, business state, keyed, inbox,
immutable outbox, mandatory audit. Tables are finite, first-match, and never
capacity-truncated. -/
abbrev State (state : Ty) := Ty.product (.product .nat (Table .unit)) (.product state
  (.product (Table (Receipt state)) (.product (Table (Receipt state))
    (.product (Table (Receipt state)) (.list (Audit state))))))
/-- Current facts, claimed generation, key, event, immutable identity. Facts
must be authentic current snapshots for exactly these ordered participants;
that adapter obligation is not inferred from an old receipt. -/
abbrev Request := Ty.product DomainAuthority.Facts
  (.product .nat (.product BinaryNatural.type (.product BinaryNatural.type Identity)))
abbrev Input (state : Ty) := Ty.product (State state) Request
/-- fresh/replay, conflict/rejected, denied/stale generation. -/
abbrev Result (state : Ty) := Ty.sum (.sum state state)
  (.sum (.sum .unit .unit) (.sum .unit .unit))
abbrev Output (state : Ty) := Ty.product (State state) (Result state)
abbrev Business (state : Ty) := PureFunction (.product state Identity) (.option state)

def generation (s : Checked (State state)) := s.parts.1.parts.1
def ordinary (s : Checked (State state)) := s.parts.1.parts.2
def businessState (s : Checked (State state)) := s.parts.2.parts.1
def keyed (s : Checked (State state)) := s.parts.2.parts.2.parts.1
def inbox (s : Checked (State state)) := s.parts.2.parts.2.parts.2.parts.1
def outbox (s : Checked (State state)) := s.parts.2.parts.2.parts.2.parts.2.parts.1
def audits (s : Checked (State state)) := s.parts.2.parts.2.parts.2.parts.2.parts.2
def identity (r : Checked Request) := r.parts.2.parts.2.parts.2.parts.2
def key (r : Checked Request) := BinaryNatural.value r.parts.2.parts.2.parts.1
def event (r : Checked Request) := BinaryNatural.value r.parts.2.parts.2.parts.2.parts.1
def outboxId (r : Checked Request) := BinaryNatural.value (identity r).parts.1.parts.2.parts.2.parts.2

def fresh (value : Checked state) : Checked (Result state) := .left (.left value)
def replay (value : Checked state) : Checked (Result state) := .left (.right value)
def conflict : Checked (Result state) := .right (.left (.left .unit))
def rejected : Checked (Result state) := .right (.left (.right .unit))
def denied : Checked (Result state) := .right (.right (.left .unit))
def stale : Checked (Result state) := .right (.right (.right .unit))

def tableEntry (value : Nat × Checked item) : Checked (.product BinaryNatural.type item) :=
  .pair (BinaryNatural.encode value.1) value.2

def tableEntries (values : Entries item) : Checked (Table item) := sequence (values.map tableEntry)

def tableEntryValue (value : Checked (.product BinaryNatural.type item)) : Nat × Checked item :=
  (BinaryNatural.value value.parts.1, value.parts.2)

def tableValues (value : Checked (Table item)) : Entries item :=
  (sequenceValues value).map tableEntryValue

theorem tableValues_entries (values : Entries item) : tableValues (tableEntries values) = values := by
  simp [tableValues, tableEntries, tableEntryValue, tableEntry, sequenceValues_sequence,
    List.map_map, Function.comp_def, Checked.parts_pair, BinaryNatural.value_encode]

theorem tableEntries_values (value : Checked (Table item)) : tableEntries (tableValues value) = value := by
  simp [tableEntries, tableValues, List.map_map, Function.comp_def, tableEntry,
    tableEntryValue, BinaryNatural.encode_value, Domain.FiniteHistoryCore.pair_eta,
    sequence_sequenceValues]

def lookup (table : Checked (Table item)) (k : Nat) : Option (Checked item) :=
  lookupModel k (tableValues table)

def lookupBody (item : Ty) : PureTerm
    (.sum .unit (.product (.product BinaryNatural.type item) (.option item)) ::
      [.product BinaryNatural.type (Table item)]) (.option item) :=
  cases (ref .zero) (literal (Checked.left (b := item) .unit))
    (cases (call BinaryNatural.equal
      (pair (first (first (ref .zero))) (first (ref (.successor (.successor .zero))))))
      (right (second (first (ref (.successor .zero))))) (second (ref (.successor .zero))))

def tableLookup (item : Ty) : PureFunction (.product BinaryNatural.type (Table item)) (.option item) :=
  (sequenceFold (second (ref .zero)) (lookupBody item)).toFunction

private theorem fold_cons_value {entry result : Ty} {context : List Ty}
    (body : PureTerm (.sum .unit (.product entry result) :: context) result)
    (env : Environment context) (head : Checked entry) (tail : List (Checked entry)) :
    (sequenceFoldRun body env (head :: tail)).value =
      (body.run (env.cons (.right (.pair head (sequenceFoldRun body env tail).value)))).value := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem lookup_loop (key : Nat) (env : Environment [.product BinaryNatural.type (Table item)])
    (keyExact : (env .zero).parts.1 = BinaryNatural.encode key) (values : Entries item) :
    (sequenceFoldRun (lookupBody item) env (values.map tableEntry)).value =
      Library.optional (lookupModel key values) := by
  induction values with
  | nil => rfl
  | cons current rest ih =>
    obtain ⟨name, value⟩ := current
    simp only [List.map_cons, fold_cons_value]
    rw [ih]
    simp only [lookupBody, cases_value, ref_value, Environment.cons, Checked.branch_right,
      call_value, pair_value, first_value, second_value, right_value, Checked.parts_pair,
      tableEntry, keyExact, BinaryNatural.equal_values, BinaryNatural.value_encode]
    by_cases same : name = key
    · simp [same, boolean, lookupModel, Library.optional, Checked.branch_left]
    · simp [same, boolean, lookupModel, Library.optional, Checked.branch_right]

theorem lookup_encoded (key : Nat) (values : Entries item) :
    (tableLookup item).meaning (.pair (BinaryNatural.encode key) (tableEntries values)) =
      Library.optional (lookupModel key values) := by
  change (sequenceFoldRun (lookupBody item)
    (Environment.empty.cons (.pair (BinaryNatural.encode key) (tableEntries values)))
    (sequenceValues (sequence (values.map tableEntry)))).value = _
  rw [sequenceValues_sequence]
  exact lookup_loop key _ rfl values

theorem lookup_checked (table : Checked (Table item)) (k : Checked BinaryNatural.type) :
    (tableLookup item).meaning (.pair k table) = Library.optional (lookup table (BinaryNatural.value k)) := by
  have h := lookup_encoded (BinaryNatural.value k) (tableValues table)
  rw [tableEntries_values, BinaryNatural.encode_value] at h
  exact h

def cons (head : Checked item) (tail : Checked (.list item)) : Checked (.list item) :=
  .roll (.right (.pair head tail))

def insert (table : Checked (Table item)) (k : Nat) (v : Checked item) : Checked (Table item) :=
  cons (.pair (BinaryNatural.encode k) v) table

theorem lookup_insert (table : Checked (Table item)) (k candidate : Nat) (v : Checked item) :
    lookup (insert table k v) candidate = if k = candidate then some v else lookup table candidate := by
  change lookupModel candidate ((BinaryNatural.value (BinaryNatural.encode k), v) :: tableValues table) = _
  rw [BinaryNatural.value_encode]
  rfl

/-- Pair equality is derived from public equality dictionaries. -/
def productEquality (a : Equality leftTy) (b : Equality rightTy) : Equality (.product leftTy rightTy) where
  compare := (DomainAuthority.both
    (call a.compare (pair (first (first (ref .zero))) (first (second (ref .zero)))))
    (call b.compare (pair (second (first (ref .zero))) (second (second (ref .zero)))))).toFunction
  correct := by
    intro x y
    simp only [toFunction_meaning, DomainAuthority.both_value, call_value, pair_value,
      first_value, second_value, ref_value, Environment.cons, Checked.parts_pair,
      a.correct, b.correct, DomainAuthority.truth_boolean]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [← Domain.FiniteHistoryCore.pair_eta x, ← Domain.FiniteHistoryCore.pair_eta y, h₁, h₂]
    · intro h; subst y; exact ⟨rfl, rfl⟩

/-- Canonical binary equality can itself be derived from the representation:
zero/positive are distinguished; positive values compare their bit spines. -/
def binaryEquality : Equality BinaryNatural.type where
  compare := BinaryNatural.equal
  correct := by
    intro x y
    exact BinaryNatural.equality.correct x y

/-- Historical request equality excludes producer provenance, exactly as
runtime identity_bytes. A newly authorized principal may replay old work;
outbox/audit disclosure separately checks immutable producer provenance. -/
abbrev ReplayIdentity := Ty.product (.product BinaryNatural.type
  (.product BinaryNatural.type (.product BinaryNatural.type BinaryNatural.type)))
  (.product (.product BinaryNatural.type BinaryNatural.type) (.product BinaryNatural.type (.list .nat)))

def requestIdentity (value : Checked Identity) : Checked ReplayIdentity :=
  .pair value.parts.1 (.pair value.parts.2.parts.1 value.parts.2.parts.2.parts.2)

def requestIdentityFunction : PureFunction Identity ReplayIdentity :=
  (pair (first (ref .zero)) (pair (first (second (ref .zero)))
    (second (second (second (ref .zero)))))).toFunction

def replayIdentityEquality : Equality ReplayIdentity :=
  productEquality
    (productEquality binaryEquality (productEquality binaryEquality (productEquality binaryEquality binaryEquality)))
    (productEquality (productEquality binaryEquality binaryEquality)
      (productEquality binaryEquality (sequenceEquality natEquality)))

def replayCompare : PureFunction (.product Identity Identity) .boolean :=
  (call replayIdentityEquality.compare
    (pair (call requestIdentityFunction (first (ref .zero)))
      (call requestIdentityFunction (second (ref .zero))))).toFunction

theorem replayCompare_spec (a b : Checked Identity) :
    replayCompare.meaning (.pair a b) =
      boolean (decide (requestIdentity a = requestIdentity b)) := by
  simp only [replayCompare, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, Checked.parts_pair,
    requestIdentityFunction]
  exact replayIdentityEquality.correct _ _

/-- Delivery provenance is not historical request equality: an outbox reader
need not resubmit historical arguments, keys or payload. Only immutable
ordered sources and producer are compared with current authenticated facts. -/
abbrev Provenance := Ty.product (.product BinaryNatural.type BinaryNatural.type) DomainAuthority.Identity

def provenanceIdentity (value : Checked Identity) : Checked Provenance :=
  .pair value.parts.2.parts.1 value.parts.2.parts.2.parts.1

def provenanceFunction : PureFunction Identity Provenance :=
  (pair (first (second (ref .zero))) (first (second (second (ref .zero))))).toFunction

def provenanceEquality : Equality Provenance :=
  productEquality (productEquality binaryEquality binaryEquality) (productEquality natEquality natEquality)

def provenanceCompare : PureFunction (.product Identity Identity) .boolean :=
  (call provenanceEquality.compare
    (pair (call provenanceFunction (first (ref .zero)))
      (call provenanceFunction (second (ref .zero))))).toFunction

theorem provenanceCompare_spec (a b : Checked Identity) :
    provenanceCompare.meaning (.pair a b) =
      boolean (decide (provenanceIdentity a = provenanceIdentity b)) := by
  simp only [provenanceCompare, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, Checked.parts_pair, provenanceFunction]
  exact provenanceEquality.correct _ _

def withProducer (value : Checked Identity) (who : Checked DomainAuthority.Identity) : Checked Identity :=
  .pair value.parts.1 (.pair value.parts.2.parts.1 (.pair who value.parts.2.parts.2.parts.2))

theorem producer_not_request_identity (value : Checked Identity) (who : Checked DomainAuthority.Identity) :
    requestIdentity (withProducer value who) = requestIdentity value := rfl

/-- Lazy selection; only the chosen certified callback runs. -/
def choose (predicate : PureFunction input .boolean)
    (yes no : PureFunction input output) : PureFunction input output :=
  (cases (call predicate (ref .zero))
    (call yes (ref (.successor .zero))) (call no (ref (.successor .zero)))).toFunction

theorem choose_spec (predicate : PureFunction input .boolean)
    (yes no : PureFunction input output) (x : Checked input) :
    (choose predicate yes no).meaning x =
      if DomainAuthority.truth (predicate.meaning x) then yes.meaning x else no.meaning x := by
  simp only [choose, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons]
  rw [← DomainAuthority.boolean_truth (predicate.meaning x)]
  cases DomainAuthority.truth (predicate.meaning x) <;> rfl

/-- Absent/present dispatch retains the complete original argument. -/
def select (find : PureFunction input (.option item)) (absent : PureFunction input output)
    (present : PureFunction (.product input item) output) : PureFunction input output :=
  (cases (call find (ref .zero)) (call absent (ref (.successor .zero)))
    (call present (pair (ref (.successor .zero)) (ref .zero)))).toFunction

def optionValue (value : Checked (.option item)) : Option (Checked item) :=
  match value.branch with
  | .inl _ => none
  | .inr x => some x

theorem optional_optionValue (value : Checked (.option item)) :
    Library.optional (optionValue value) = value := by
  rcases Domain.FiniteHistoryCore.sum_cases value with ⟨u, rfl⟩ | ⟨x, rfl⟩
  · rw [Domain.FiniteHistoryCore.unit_eta u]; rfl
  · rfl

theorem select_spec (find : PureFunction input (.option item)) (absent : PureFunction input output)
    (present : PureFunction (.product input item) output) (x : Checked input) :
    (select find absent present).meaning x = match optionValue (find.meaning x) with
      | none => absent.meaning x
      | some value => present.meaning (.pair x value) := by
  simp only [select, toFunction_meaning, cases_value, call_value, pair_value, ref_value, Environment.cons]
  cases h : (find.meaning x).branch <;> simp [optionValue, h]

theorem optionValue_optional (value : Option (Checked item)) :
    optionValue (Library.optional value) = value := by cases value <;> rfl

/-- One complete successor; neither rejection nor replay invokes this operation. -/
def commit (old : Checked (State state)) (r : Checked Request) (next : Checked state) : Checked (State state) :=
  let receipt := Checked.pair (identity r) next
  .pair old.parts.1 (.pair next
    (.pair (insert (keyed old) (key r) receipt)
      (.pair (insert (inbox old) (event r) receipt)
        (.pair (insert (outbox old) (outboxId r) receipt)
          (cons (.pair (identity r) (.pair (businessState old) next)) (audits old))))))

theorem commit_components (old : Checked (State state)) (r : Checked Request) (next : Checked state) :
    businessState (commit old r next) = next ∧
    lookup (keyed (commit old r next)) (key r) = some (.pair (identity r) next) ∧
    lookup (inbox (commit old r next)) (event r) = some (.pair (identity r) next) ∧
    lookup (outbox (commit old r next)) (outboxId r) = some (.pair (identity r) next) ∧
    audits (commit old r next) = cons (.pair (identity r) (.pair (businessState old) next)) (audits old) := by
  simp [commit, businessState, keyed, inbox, outbox, audits, Checked.parts_pair, lookup_insert]

/-- Delivery/rollback acknowledgement is external evidence, never a guessed
consequence of a local return. Unknown forbids automatic fresh retry. -/
inductive Acknowledgement where
  | committed | aborted | unknown
  deriving DecidableEq, Repr

def classify (commitAcknowledged rollbackAcknowledged : Bool) : Acknowledgement :=
  if commitAcknowledged then .committed else if rollbackAcknowledged then .aborted else .unknown

theorem failed_rollback_unknown : classify false false = .unknown := rfl

def retryAuthorized : Acknowledgement → Bool
  | .aborted => true
  | _ => false

theorem unknown_not_retry : retryAuthorized .unknown = false := rfl

end Ral.TransactionData
