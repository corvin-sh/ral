import Ral.LibraryOrder
import Ral.Module

namespace Ral.DomainAuthority

open PureTerm Library

/- This module computes decisions from current facts. It does not authenticate
   those facts, fetch SQL rows, lock a transaction, or implement a remote ACL.
   Nat identities are an injective adapter representation, not native i64s.
   All costs are the exact P0 credits in PureFunction, not constant native cost. -/

abbrev Identity := Ty.product .nat .nat
abbrev IdentityPair := Ty.product Identity Identity
/-- Request/immutable owner identities, source existence, and current policy. -/
abbrev Row := Ty.product IdentityPair (.product .boolean .boolean)
/-- Active current session, current authority row, live ancestry, complete sources. -/
abbrev Facts := Ty.product .boolean
  (.product Row (.product (.list .boolean) (.list Row)))

/-- True is the left unit constructor, as in the existing arithmetic library. -/
def truth (value : Checked .boolean) : Bool :=
  match value.branch with
  | .inl _ => true
  | .inr _ => false

@[simp] theorem truth_boolean (value : Bool) : truth (boolean value) = value := by
  cases value <;> rfl

theorem boolean_truth (value : Checked .boolean) : boolean (truth value) = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed with
  | left h => cases h; rfl
  | right h => cases h; rfl

def conjunction : PureFunction (.product .boolean .boolean) .boolean :=
  (cases (first (ref .zero)) (second (ref (.successor .zero)))
    (literal (boolean false))).toFunction

theorem conjunction_boolean (a b : Bool) :
    conjunction.meaning (.pair (boolean a) (boolean b)) = boolean (a && b) := by
  cases a <;> rfl

theorem conjunction_spec (a b : Checked .boolean) :
    conjunction.meaning (.pair a b) = boolean (truth a && truth b) := by
  have h := conjunction_boolean (truth a) (truth b)
  rw [boolean_truth a, boolean_truth b] at h
  exact h

def both (a b : PureTerm context .boolean) : PureTerm context .boolean :=
  call conjunction (pair a b)

theorem both_value (a b : PureTerm context .boolean) (env : Environment context) :
    ((both a b).run env).value =
      boolean (truth (a.run env).value && truth (b.run env).value) :=
  conjunction_spec _ _

theorem nat_equal_spec (a b : Checked .nat) :
    equal.meaning (.pair a b) = boolean (a.asNat == b.asNat) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  cases ha
  cases hb
  exact equal_spec _ _

/-- Equality of both immutable authority fields; also usable on old/new fields
    before a proposed mutation. No lease or cached receipt appears here. -/
def identityMatch : PureFunction IdentityPair .boolean :=
  (both
    (call equal (pair (first (first (ref .zero))) (first (second (ref .zero)))))
    (call equal (pair (second (first (ref .zero))) (second (second (ref .zero)))))).toFunction

def identitiesMatch (value : Checked IdentityPair) : Bool :=
  (value.parts.1.parts.1.asNat == value.parts.2.parts.1.asNat) &&
  (value.parts.1.parts.2.asNat == value.parts.2.parts.2.asNat)

theorem identityMatch_spec (value : Checked IdentityPair) :
    identityMatch.meaning value = boolean (identitiesMatch value) := by
  simp only [identityMatch, toFunction_meaning, both_value, call_value, pair_value,
    first_value, second_value, ref_value, Environment.cons, nat_equal_spec,
    truth_boolean, identitiesMatch]

theorem immutable_owner_tenant (value : Checked IdentityPair) :
    identityMatch.meaning value = boolean true ↔
      value.parts.1.parts.1.asNat = value.parts.2.parts.1.asNat ∧
      value.parts.1.parts.2.asNat = value.parts.2.parts.2.asNat := by
  rw [identityMatch_spec]
  constructor
  · intro h
    have h' := congrArg truth h
    simpa only [truth_boolean, identitiesMatch, Bool.and_eq_true, beq_iff_eq] using h'
  · intro h
    have good : identitiesMatch value = true := by
      simpa only [identitiesMatch, Bool.and_eq_true, beq_iff_eq] using h
    rw [good]

/-- A row requires immutable identity equality, existence, and live policy. -/
def rowAllowed : PureFunction Row .boolean :=
  (both (call identityMatch (first (ref .zero)))
    (both (first (second (ref .zero))) (second (second (ref .zero))))).toFunction

def rowPermitted (row : Checked Row) : Bool :=
  identitiesMatch row.parts.1 && (truth row.parts.2.parts.1 && truth row.parts.2.parts.2)

theorem rowAllowed_spec (row : Checked Row) :
    rowAllowed.meaning row = boolean (rowPermitted row) := by
  simp only [rowAllowed, toFunction_meaning, both_value, call_value, first_value,
    second_value, ref_value, Environment.cons, identityMatch_spec, truth_boolean,
    rowPermitted]

/-- Structural conjunction runs the actual certified predicate on every source. -/
def everyBody (predicate : PureFunction item .boolean) (context : List Ty) :
    PureTerm (.sum .unit (.product item .boolean) :: context) .boolean :=
  cases (ref .zero) (literal (boolean true))
    (both (call predicate (first (ref .zero))) (second (ref .zero)))

def every (predicate : PureFunction item .boolean) : PureFunction (.list item) .boolean :=
  (sequenceFold (ref .zero) (everyBody predicate [.list item])).toFunction

theorem every_loop (predicate : PureFunction item .boolean) (env : Environment context)
    (values : List (Checked item)) :
    (sequenceFoldRun (everyBody predicate context) env values).value =
      boolean (values.all (fun value => truth (predicate.meaning value))) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change conjunction.meaning (.pair (predicate.meaning head)
      (sequenceFoldRun (everyBody predicate context) env tail).value) = _
    rw [ih, conjunction_spec, truth_boolean]
    rfl

theorem every_spec (predicate : PureFunction item .boolean) (value : Checked (.list item)) :
    (every predicate).meaning value =
      boolean ((sequenceValues value).all (fun v => truth (predicate.meaning v))) := by
  change (sequenceFoldRun (everyBody predicate [.list item])
    (Environment.empty.cons value) (sequenceValues value)).value = _
  exact every_loop _ _ _

/-- An ancestor flag asserts current non-revocation and validity, not a grant. -/
def allLive : PureFunction (.list .boolean) .boolean := every (PureFunction.identity .boolean)

theorem allLive_spec (value : Checked (.list .boolean)) :
    allLive.meaning value = boolean ((sequenceValues value).all truth) := by
  exact every_spec _ _

def provenance : PureFunction (.list Row) .boolean := every rowAllowed

theorem provenance_spec (value : Checked (.list Row)) :
    provenance.meaning value = boolean ((sequenceValues value).all rowPermitted) := by
  simp only [provenance, every_spec, rowAllowed_spec, truth_boolean]

theorem provenance_every_current_source (value : Checked (.list Row)) :
    provenance.meaning value = boolean true ↔
      ∀ row ∈ sequenceValues value, rowPermitted row = true := by
  rw [provenance_spec]
  constructor
  · intro h
    have h' := congrArg truth h
    simpa only [truth_boolean, List.all_eq_true] using h'
  · intro h
    rw [List.all_eq_true.mpr h]

def ancestry : PureFunction (.list .boolean) .boolean :=
  (both (call lessEqual (pair (call (length .boolean) (ref .zero)) (literal (.nat 16))))
    (call allLive (ref .zero))).toFunction

theorem length_checked_spec (value : Checked (.list item)) :
    (length item).meaning value = .nat (sequenceValues value).length := by
  have h := length_spec (sequenceValues value)
  rw [sequence_sequenceValues value] at h
  exact h

def ancestryPermitted (value : Checked (.list .boolean)) : Bool :=
  decide ((sequenceValues value).length ≤ 16) && (sequenceValues value).all truth

theorem ancestry_spec (value : Checked (.list .boolean)) :
    ancestry.meaning value = boolean (ancestryPermitted value) := by
  simp only [ancestry, toFunction_meaning, both_value, call_value, pair_value,
    literal_value, ref_value, Environment.cons, length_checked_spec,
    lessEqual_spec, allLive_spec, truth_boolean, ancestryPermitted]

theorem ancestry_bounded_and_live (value : Checked (.list .boolean)) :
    ancestry.meaning value = boolean true ↔
      (sequenceValues value).length ≤ 16 ∧
        ∀ ancestor ∈ sequenceValues value, truth ancestor = true := by
  rw [ancestry_spec]
  constructor
  · intro h
    have h' := congrArg truth h
    simpa only [truth_boolean, ancestryPermitted, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] using h'
  · intro h
    have good : ancestryPermitted value = true := by
      simpa only [ancestryPermitted, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] using h
    rw [good]

/-- Actual P0 guard: session AND current row AND bounded live ancestry AND
    universal current-source provenance. It is not an input allow bit. -/
def authority : PureFunction Facts .boolean :=
  (both (first (ref .zero))
    (both (call rowAllowed (first (second (ref .zero))))
      (both (call ancestry (first (second (second (ref .zero)))))
        (call provenance (second (second (second (ref .zero)))))))).toFunction

def permitted (facts : Checked Facts) : Bool :=
  truth facts.parts.1 &&
    (rowPermitted facts.parts.2.parts.1 &&
      (ancestryPermitted facts.parts.2.parts.2.parts.1 &&
        (sequenceValues facts.parts.2.parts.2.parts.2).all rowPermitted))

theorem authority_spec (facts : Checked Facts) :
    authority.meaning facts = boolean (permitted facts) := by
  simp only [authority, toFunction_meaning, both_value, call_value, first_value,
    second_value, ref_value, Environment.cons, rowAllowed_spec, ancestry_spec,
    provenance_spec, truth_boolean, permitted]

/-- Protected facts: current-object existence; optional historical entry with
    exact-identity equality and stored result; freshly prepared result. -/
abbrev Protected (payload : Ty) := Ty.product .boolean
  (.product (.option (.product .boolean payload)) payload)
/-- Missing, identity conflict, replay payload, or fresh payload. -/
abbrev Authorized (payload : Ty) := Ty.sum .unit (.sum .unit (.sum payload payload))
/-- Denial has no protected payload. -/
abbrev Outcome (payload : Ty) := Ty.sum .unit (Authorized payload)
abbrev Request (payload : Ty) := Ty.product Facts (Protected payload)

/-- Missing precedes history; an existing object exposes either a conflict,
    same-identity replay, or a fresh result. No keyed/inbox precedence claim. -/
def classify (payload : Ty) : PureFunction (Protected payload) (Authorized payload) :=
  (cases (first (ref .zero))
    (cases (first (second (ref (.successor .zero))))
      (right (right (right (second (second (ref (.successor (.successor .zero))))))))
      (cases (first (ref .zero))
        (right (right (left (second (ref (.successor .zero))))))
        (right (left (literal .unit)))))
    (left (literal .unit))).toFunction

def classified (value : Checked (Protected payload)) : Checked (Authorized payload) :=
  match value.parts.1.branch with
  | .inr _ => .left .unit
  | .inl _ =>
    match value.parts.2.parts.1.branch with
    | .inl _ => .right (.right (.right value.parts.2.parts.2))
    | .inr entry =>
      match entry.parts.1.branch with
      | .inl _ => .right (.right (.left entry.parts.2))
      | .inr _ => .right (.left .unit)

set_option backward.isDefEq.respectTransparency.types false in
theorem classify_spec (value : Checked (Protected payload)) :
    (classify payload).meaning value = classified value := by
  simp only [classify, toFunction_meaning, cases_value, left_value, right_value,
    literal_value, first_value, second_value, ref_value, Environment.cons, classified]
  cases h : value.parts.1.branch with
  | inr _ => erw [h]
  | inl _ =>
    erw [h]
    dsimp only
    cases k : value.parts.2.parts.1.branch with
    | inl _ => erw [k]; rfl
    | inr entry =>
      erw [k]
      dsimp only
      cases e : entry.parts.1.branch <;> erw [e] <;> rfl

theorem classify_missing (history : Checked (.option (.product .boolean payload)))
    (fresh : Checked payload) :
    (classify payload).meaning (.pair (boolean false) (.pair history fresh)) = .left .unit := rfl

theorem classify_fresh (fresh : Checked payload) :
    (classify payload).meaning (.pair (boolean true) (.pair (.left .unit) fresh)) =
      .right (.right (.right fresh)) := rfl

theorem classify_conflict (stored fresh : Checked payload) :
    (classify payload).meaning
      (.pair (boolean true) (.pair (.right (.pair (boolean false) stored)) fresh)) =
      .right (.left .unit) := rfl

theorem classify_replay (stored fresh : Checked payload) :
    (classify payload).meaning
      (.pair (boolean true) (.pair (.right (.pair (boolean true) stored)) fresh)) =
      .right (.right (.left stored)) := rfl

/-- The classifier is called only in the guard's allowed branch. This is output
    decision precedence, not timing noninterference or a database implementation. -/
def decideProtected (payload : Ty) : PureFunction (Request payload) (Outcome payload) :=
  (cases (call authority (first (ref .zero)))
    (right (call (classify payload) (second (ref (.successor .zero)))))
    (left (literal .unit))).toFunction

def decision (facts : Checked Facts) (protectedFacts : Checked (Protected payload)) :
    Checked (Outcome payload) :=
  if permitted facts then .right (classified protectedFacts) else .left .unit

set_option backward.isDefEq.respectTransparency.types false in
theorem decideProtected_spec (value : Checked (Request payload)) :
    (decideProtected payload).meaning value = decision value.parts.1 value.parts.2 := by
  simp only [decideProtected, toFunction_meaning, cases_value, right_value,
    left_value, literal_value]
  simp only [call_value, first_value, second_value, ref_value,
    Environment.cons]
  erw [authority_spec, classify_spec]
  cases h : permitted value.parts.1 <;>
    simp [decision, h, boolean, Checked.branch_left, Checked.branch_right]

theorem denial (facts : Checked Facts) (protectedFacts : Checked (Protected payload))
    (denied : permitted facts = false) :
    (decideProtected payload).meaning (.pair facts protectedFacts) = .left .unit := by
  rw [decideProtected_spec]
  simp [decision, denied, Checked.parts_pair]

/-- Arbitrary changes to current/history/fresh payload cannot affect denial. -/
theorem denial_nonDisclosure (facts : Checked Facts)
    (leftFacts rightFacts : Checked (Protected payload)) (denied : permitted facts = false) :
    (decideProtected payload).meaning (.pair facts leftFacts) =
      (decideProtected payload).meaning (.pair facts rightFacts) := by
  rw [denial _ _ denied, denial _ _ denied]

/-- The previous verdict is data, never authority. Every call computes afresh. -/
def revalidate (payload : Ty) : PureFunction (.product .boolean (Request payload)) (Outcome payload) :=
  (call (decideProtected payload) (second (ref .zero))).toFunction

theorem revalidate_spec (previous : Checked .boolean) (request : Checked (Request payload)) :
    (revalidate payload).meaning (.pair previous request) =
      (decideProtected payload).meaning request := by
  simp only [revalidate, toFunction_meaning, call_value, second_value, ref_value,
    Environment.cons, Checked.parts_pair]

theorem revoked_session (rest : Checked (.product Row (.product (.list .boolean) (.list Row)))) :
    permitted (.pair (boolean false) rest) = false := rfl

theorem current_revalidation (previous : Checked .boolean)
    (rest : Checked (.product Row (.product (.list .boolean) (.list Row))))
    (protectedFacts : Checked (Protected payload)) :
    (revalidate payload).meaning (.pair previous (.pair (.pair (boolean false) rest) protectedFacts)) =
      .left .unit := by
  rw [revalidate_spec]
  exact denial _ _ (revoked_session rest)

theorem authorized_result (facts : Checked Facts) (protectedFacts : Checked (Protected payload))
    (allowed : permitted facts = true) :
    (decideProtected payload).meaning (.pair facts protectedFacts) =
      .right (classified protectedFacts) := by
  rw [decideProtected_spec]
  simp [decision, allowed, Checked.parts_pair]

theorem ancestor_revocation_denies (facts : Checked Facts)
    (ancestor : Checked .boolean)
    (member : ancestor ∈ sequenceValues facts.parts.2.parts.2.parts.1)
    (revoked : truth ancestor = false) :
    permitted facts = false := by
  have notAll : (sequenceValues facts.parts.2.parts.2.parts.1).all truth = false := by
    cases h : (sequenceValues facts.parts.2.parts.2.parts.1).all truth with
    | false => rfl
    | true =>
      have live := List.all_eq_true.mp h ancestor member
      rw [revoked] at live
      contradiction
  simp [permitted, ancestryPermitted, notAll]

theorem current_ancestor_revalidation (previous : Checked .boolean) (facts : Checked Facts)
    (protectedFacts : Checked (Protected payload)) (ancestor : Checked .boolean)
    (member : ancestor ∈ sequenceValues facts.parts.2.parts.2.parts.1)
    (revoked : truth ancestor = false) :
    (revalidate payload).meaning (.pair previous (.pair facts protectedFacts)) = .left .unit := by
  rw [revalidate_spec]
  exact denial _ _ (ancestor_revocation_denies facts ancestor member revoked)

/-- Pure certificates have no remote premises. Applying them to production
    requires these separately named propositions to be proved by an adapter.
    The fields deliberately do not assert that any such adapter exists. -/
structure AdapterPremises (FactsAuthenticated SnapshotCurrent CompleteAncestry CompleteSources
    IdentityEncodingInjective PolicyFaithful SerializedRevalidation : Prop) : Prop where
  authenticated : FactsAuthenticated
  current : SnapshotCurrent
  ancestryComplete : CompleteAncestry
  sourcesComplete : CompleteSources
  identities : IdentityEncodingInjective
  policy : PolicyFaithful
  serialized : SerializedRevalidation

/- SnapshotCurrent includes clock/expiry/credential/session epochs and each
   ancestor's current validity. CompleteAncestry binds the actual ordered chain,
   not a caller-truncated list. CompleteSources includes *all* protected rows,
   with immutable producer subject/tenant, including absent/deleted sources as
   denied rows. PolicyFaithful covers role/attribute/resource/action narrowing.
   SerializedRevalidation requires checking again on each retried DB attempt
   before disclosure or publication; this pure module supplies no SQLite lock.
   Immutable owner/tenant preservation additionally requires the adapter to
   reject a proposed mutation when identityMatch on old/new fields is false.
   Anonymous/public provenance, route dispatch, expiry arithmetic and crypto
   are not implemented by this module. -/

def authorityDefinition : Module.Definition (PureFunction Facts .boolean) :=
  ⟨⟨"domain.authority", 1⟩, authority⟩

def authoritySpecification : Module.Specification (PureFunction Facts .boolean) :=
  ⟨authorityDefinition.identity, fun implementation =>
    ∀ facts, implementation.meaning facts = boolean (permitted facts)⟩

theorem authorityCertificate : Module.Certificate True authoritySpecification authorityDefinition :=
  ⟨fun _ => authority_spec⟩

def definition (payload : Ty) : Module.Definition (PureFunction (Request payload) (Outcome payload)) :=
  ⟨⟨"domain.authority.protectedDecision", 1⟩, decideProtected payload⟩

def specification (payload : Ty) : Module.Specification (PureFunction (Request payload) (Outcome payload)) :=
  ⟨(definition payload).identity, fun implementation =>
    ∀ input, implementation.meaning input = decision input.parts.1 input.parts.2⟩

theorem certificate (payload : Ty) : Module.Certificate True (specification payload) (definition payload) :=
  ⟨fun _ => decideProtected_spec⟩

/-- The client consumes the imported actual definition and its checked law. -/
def client (payload : Ty) : PureFunction (Request payload) (Outcome payload) :=
  (Module.importDefinition (definition payload) (specification payload) (certificate payload) True.intro).val

theorem client_spec (value : Checked (Request payload)) :
    (client payload).meaning value = decision value.parts.1 value.parts.2 :=
  Module.import_sound (definition payload) (specification payload) (certificate payload) True.intro value

theorem client_executes (value : Checked (Request payload)) (world : World [] .unit) :
    evaluate ((client payload).steps value + extraSteps) ((client payload).cells value + extraCells)
      (client payload).code (Environment.empty.cons value) world =
      .success (decision value.parts.1 value.parts.2) world extraSteps extraCells := by
  rw [← client_spec value]
  exact (client payload).executes value world

end Ral.DomainAuthority
