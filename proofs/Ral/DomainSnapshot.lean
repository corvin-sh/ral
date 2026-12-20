import Ral.SnapshotData
import Ral.Module

namespace Ral.DomainSnapshot

open PureTerm Library SnapshotData

/- Scope: frozen typed rows, admission, full identity checks, current authority,
   paging and disclosure. Selection, projection, joins, SQL ordering, aggregate
   arithmetic, serialization, token parsing/randomness, and durable publication
   are NOT implemented here. The aggregate is a separately typed opaque payload.
   There is no input row count and no truncating admission path. -/

def clock : PureFunction Current Scalar := (first (ref .zero)).toFunction
def liveBinding : PureFunction Current Binding := (first (second (ref .zero))).toFunction
def liveKeys : PureFunction Current (.list .nat) := (first (second (second (ref .zero)))).toFunction
def liveFacts : PureFunction Current DomainAuthority.Facts := (second (second (second (ref .zero)))).toFunction

def contentBinding (item aggregate : Ty) : PureFunction (Content item aggregate) Binding := fst _ _
def rows (item aggregate : Ty) : PureFunction (Content item aggregate) (.list item) :=
  (first (second (ref .zero))).toFunction
def sources (item aggregate : Ty) : PureFunction (Content item aggregate) (.list .nat) :=
  (first (second (second (ref .zero)))).toFunction
def aggregateValue (item aggregate : Ty) : PureFunction (Content item aggregate) aggregate :=
  (second (second (second (ref .zero)))).toFunction

def bindingEqual : PureFunction (.product Binding Binding) .boolean :=
  (DomainAuthority.both
    (call (sequenceEquality natEquality).compare
      (pair (first (first (ref .zero))) (first (second (ref .zero)))))
    (DomainAuthority.both
      (call (sequenceEquality natEquality).compare
        (pair (first (second (first (ref .zero)))) (first (second (second (ref .zero))))))
      (call (sequenceEquality natEquality).compare
        (pair (second (second (first (ref .zero)))) (second (second (second (ref .zero)))))))).toFunction

def sameBinding (a b : Checked Binding) : Bool :=
  decide (a.parts.1 = b.parts.1) &&
    (decide (a.parts.2.parts.1 = b.parts.2.parts.1) && decide (a.parts.2.parts.2 = b.parts.2.parts.2))

theorem bindingEqual_spec (x : Checked (.product Binding Binding)) :
    bindingEqual.meaning x = boolean (sameBinding x.parts.1 x.parts.2) := by
  simp only [bindingEqual, toFunction_meaning, DomainAuthority.both_value, call_value,
    pair_value, first_value, second_value, ref_value, Environment.cons,
    Equality.correct, DomainAuthority.truth_boolean, sameBinding]

abbrev GateInput (item aggregate : Ty) := Ty.product Current (Content item aggregate)

def sourceFacts : PureFunction DomainAuthority.Facts (.list DomainAuthority.Row) :=
  (second (second (second (ref .zero)))).toFunction

def authorityClient : PureFunction DomainAuthority.Facts .boolean :=
  (Module.importDefinition DomainAuthority.authorityDefinition DomainAuthority.authoritySpecification
    DomainAuthority.authorityCertificate True.intro).val

theorem authorityClient_spec (facts : Checked DomainAuthority.Facts) :
    authorityClient.meaning facts = boolean (DomainAuthority.permitted facts) :=
  Module.import_sound DomainAuthority.authorityDefinition DomainAuthority.authoritySpecification
    DomainAuthority.authorityCertificate True.intro facts

/-- Keys are compared in full, and their length must equal the freshly supplied
    complete source-fact vector. Facts are not limited to the next page. -/
def currentAllowed (item aggregate : Ty) : PureFunction (GateInput item aggregate) .boolean :=
  SnapshotData.conjunction ((fst _ _).compose (liveFacts.compose authorityClient))
    (SnapshotData.conjunction
      ((fork ((fst _ _).compose liveBinding) ((snd _ _).compose (contentBinding item aggregate))).compose bindingEqual)
      (SnapshotData.conjunction
        ((fork ((fst _ _).compose liveKeys) ((snd _ _).compose (sources item aggregate))).compose
          (sequenceEquality natEquality).compare)
        (eqNat
          ((fst _ _).compose (liveFacts.compose (sourceFacts.compose (length DomainAuthority.Row))))
          ((snd _ _).compose ((sources item aggregate).compose (length .nat))))))

def currentPermitted (current : Checked Current) (content : Checked (Content item aggregate)) : Bool :=
  DomainAuthority.permitted current.parts.2.parts.2.parts.2 &&
    (sameBinding current.parts.2.parts.1 content.parts.1 &&
      (decide (current.parts.2.parts.2.parts.1 = content.parts.2.parts.2.parts.1) &&
        ((sequenceValues current.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2).length ==
          (sequenceValues content.parts.2.parts.2.parts.1).length)))

theorem currentAllowed_spec (x : Checked (GateInput item aggregate)) :
    (currentAllowed item aggregate).meaning x = boolean (currentPermitted x.parts.1 x.parts.2) := by
  simp only [currentAllowed, SnapshotData.conjunction_spec, PureFunction.compose_meaning,
    fork_spec, fst_spec, snd_spec, bindingEqual_spec, Equality.correct,
    eqNat_spec, liveFacts, liveBinding, liveKeys, contentBinding, sources, sourceFacts,
    toFunction_meaning, first_value, second_value, ref_value, Environment.cons,
    authorityClient_spec, DomainAuthority.length_checked_spec,
    DomainAuthority.truth_boolean, Checked.asNat_nat, currentPermitted]
  rfl

abbrev PageInput (item aggregate : Ty) := Ty.product (Content item aggregate) (.product .nat .nat)
def pageRows (item aggregate : Ty) : PureFunction (PageInput item aggregate) (.list item) :=
  (fork ((snd _ _).compose (fst _ _))
    (fork ((snd _ _).compose (snd _ _)) ((fst _ _).compose (rows item aggregate)))).compose (slice item)
def pageCount (item aggregate : Ty) : PureFunction (PageInput item aggregate) .nat :=
  (fst _ _).compose ((rows item aggregate).compose (length item))
def pageEnd (item aggregate : Ty) : PureFunction (PageInput item aggregate) .nat :=
  plus ((snd _ _).compose (fst _ _)) ((snd _ _).compose (snd _ _))
def pageNext (item aggregate : Ty) : PureFunction (PageInput item aggregate) (.option .nat) :=
  choose (le (pageCount item aggregate) (pageEnd item aggregate)) (constant (.left .unit))
    (PureTerm.right (call (pageEnd item aggregate) (ref .zero))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem pageNext_spec (x : Checked (PageInput item aggregate)) :
    (pageNext item aggregate).meaning x =
      if (sequenceValues x.parts.1.parts.2.parts.1).length ≤
          x.parts.2.parts.1.asNat + x.parts.2.parts.2.asNat then .left .unit
      else .right (.nat (x.parts.2.parts.1.asNat + x.parts.2.parts.2.asNat)) := by
  unfold pageNext
  erw [SnapshotData.choose_spec]
  simp only [le_spec, pageCount, pageEnd, plus_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, rows, toFunction_meaning, first_value, second_value, ref_value,
    Environment.cons, DomainAuthority.length_checked_spec, Checked.asNat_nat,
    DomainAuthority.truth_boolean, decide_eq_true_eq, constant_spec, right_value, call_value] <;> rfl

def page (item aggregate : Ty) : PureFunction (PageInput item aggregate) (Page item aggregate) :=
  fork (pageRows item aggregate) (fork (pageCount item aggregate)
    (fork ((fst _ _).compose (aggregateValue item aggregate)) (pageNext item aggregate)))

def pageModel (content : Checked (Content item aggregate)) (offset limit : Nat) : Checked (Page item aggregate) :=
  let frozen := sequenceValues content.parts.2.parts.1
  .pair (sequence ((frozen.drop offset).take limit))
    (.pair (.nat frozen.length) (.pair content.parts.2.parts.2.parts.2
      (if frozen.length ≤ offset + limit then .left .unit else .right (.nat (offset + limit)))))

set_option backward.isDefEq.respectTransparency.types false in
theorem page_spec (x : Checked (PageInput item aggregate)) :
    (page item aggregate).meaning x = pageModel x.parts.1 x.parts.2.parts.1.asNat x.parts.2.parts.2.asNat := by
  simp only [page, fork_spec, pageRows, PureFunction.compose_meaning, fst_spec, snd_spec,
    slice_checked, Checked.parts_pair, pageCount, rows, toFunction_meaning, first_value,
    second_value, ref_value, Environment.cons, DomainAuthority.length_checked_spec,
    aggregateValue, pageNext_spec, pageModel] <;> rfl

/-- The creation input is current facts, serialized bytes, active nonexpired
    snapshots after collection, page limit, and the complete materialization. -/
def createCurrent (item aggregate : Ty) : PureFunction (CreateInput item aggregate) Current := fst _ _
def createBytes (item aggregate : Ty) : PureFunction (CreateInput item aggregate) Scalar :=
  (first (second (ref .zero))).toFunction
def createActive (item aggregate : Ty) : PureFunction (CreateInput item aggregate) .nat :=
  (first (second (second (ref .zero)))).toFunction
def createLimit (item aggregate : Ty) : PureFunction (CreateInput item aggregate) .nat :=
  (first (second (second (second (ref .zero))))).toFunction
def createContent (item aggregate : Ty) : PureFunction (CreateInput item aggregate) (Content item aggregate) :=
  (second (second (second (second (ref .zero))))).toFunction

def createAllowed (policy : Policy) (item aggregate : Ty) : PureFunction (CreateInput item aggregate) .boolean :=
  SnapshotData.conjunction
    ((fork (createCurrent item aggregate) (createContent item aggregate)).compose (currentAllowed item aggregate))
    (SnapshotData.conjunction
      (SnapshotData.conjunction (le (number 1) (createLimit item aggregate))
        (le (createLimit item aggregate) (number policy.page)))
      (SnapshotData.conjunction
        (le ((createContent item aggregate).compose ((rows item aggregate).compose (length item))) (number policy.rows))
        (SnapshotData.conjunction (scalarLe (createBytes item aggregate) (scalarNumber policy.bytes))
          (choose (le ((createContent item aggregate).compose ((rows item aggregate).compose (length item)))
            (createLimit item aggregate)) (constant (boolean true))
            (le (plus (createActive item aggregate) (number 1)) (number policy.active))))))

def createPermitted (policy : Policy) (x : Checked (CreateInput item aggregate)) : Bool :=
  let content := x.parts.2.parts.2.parts.2.parts.2
  let limit := x.parts.2.parts.2.parts.2.parts.1.asNat
  let count := (sequenceValues content.parts.2.parts.1).length
  currentPermitted x.parts.1 content &&
    ((decide (1 ≤ limit) && decide (limit ≤ policy.page)) &&
      (decide (count ≤ policy.rows) &&
        (decide (scalarValue x.parts.2.parts.1 ≤ policy.bytes.val) &&
          (if count ≤ limit then true else decide (x.parts.2.parts.2.parts.1.asNat + 1 ≤ policy.active)))))

theorem createAllowed_spec (policy : Policy) (x : Checked (CreateInput item aggregate)) :
    (createAllowed policy item aggregate).meaning x = boolean (createPermitted policy x) := by
  simp only [createAllowed, SnapshotData.conjunction_spec, PureFunction.compose_meaning,
    fork_spec, currentAllowed_spec, Checked.parts_pair, le_spec, plus_spec, number,
    scalarLe_spec, scalarNumber_spec, constant_spec, choose_spec,
    DomainAuthority.truth_boolean, Checked.asNat_nat,
    createCurrent, fst_spec, createContent, createLimit, createBytes, createActive,
    rows, toFunction_meaning, first_value, second_value, ref_value, Environment.cons,
    DomainAuthority.length_checked_spec, decide_eq_true_eq, createPermitted]
  split <;> simp only [DomainAuthority.truth_boolean] <;> rfl

/-- Overflow rejects creation; no wrapped expiry can become a snapshot. -/
def freeze (policy : Policy) (item aggregate : Ty) :
    PureFunction (CreateInput item aggregate) (.option (Snapshot item aggregate)) :=
  (cases (call (Library.FixedWord.client 64).val.checkedAdd
      (pair (call ((createCurrent item aggregate).compose clock) (ref .zero))
        (literal (Library.FixedWord.ofNat 64 policy.lifetime.val))))
    (left (literal .unit))
    (right (pair (ref .zero) (call (createContent item aggregate) (ref (.successor .zero)))))).toFunction
def firstPage (item aggregate : Ty) : PureFunction (CreateInput item aggregate) (Page item aggregate) :=
  (fork (createContent item aggregate) (fork (number 0) (createLimit item aggregate))).compose (page item aggregate)

def create (policy : Policy) (item aggregate : Ty) : PureFunction (CreateInput item aggregate) (Result item aggregate) :=
  choose (createAllowed policy item aggregate)
    (cases (call (freeze policy item aggregate) (ref .zero))
      (left (literal .unit))
      (right (pair (ref .zero) (call (firstPage item aggregate) (ref (.successor .zero)))))).toFunction
    (constant (.left .unit))

def frozenModel (policy : Policy) (x : Checked (CreateInput item aggregate)) :
    Option (Checked (Snapshot item aggregate)) :=
  (Library.FixedWord.checkedAddModel 64 x.parts.1.parts.1
    (Library.FixedWord.ofNat 64 policy.lifetime.val)).map
      (fun deadline => .pair deadline x.parts.2.parts.2.parts.2.parts.2)

set_option backward.isDefEq.respectTransparency.types false in
theorem freeze_spec (policy : Policy) (x : Checked (CreateInput item aggregate)) :
    (freeze policy item aggregate).meaning x = Library.optional (frozenModel policy x) := by
  simp only [freeze, toFunction_meaning, cases_value, call_value, pair_value, ref_value,
    literal_value, Environment.cons, PureFunction.compose_meaning, createCurrent,
    fst_spec, clock, first_value]
  erw [Library.FixedWord.client_checkedAdd_spec]
  unfold frozenModel
  cases Library.FixedWord.checkedAddModel 64 x.parts.1.parts.1
    (Library.FixedWord.ofNat 64 policy.lifetime.val) <;> rfl

def createModel (policy : Policy) (x : Checked (CreateInput item aggregate)) : Checked (Result item aggregate) :=
  if createPermitted policy x then Library.optional ((frozenModel policy x).map (fun saved =>
    .pair saved (pageModel x.parts.2.parts.2.parts.2.parts.2 0
      x.parts.2.parts.2.parts.2.parts.1.asNat)))
  else .left .unit

set_option backward.isDefEq.respectTransparency.types false in
theorem create_spec (policy : Policy) (x : Checked (CreateInput item aggregate)) :
    (create policy item aggregate).meaning x = createModel policy x := by
  simp only [create, choose_spec, createAllowed_spec, DomainAuthority.truth_boolean,
    toFunction_meaning, cases_value, call_value, ref_value, Environment.cons, freeze_spec,
    createModel]
  cases frozenModel policy x <;>
    simp only [Library.optional, Checked.branch_left, Checked.branch_right,
      left_value, literal_value, right_value, pair_value, call_value, ref_value,
      Environment.cons, firstPage, PureFunction.compose_meaning, fork_spec,
      createContent, createLimit, second_value, first_value, number, constant_spec,
      page_spec, Checked.parts_pair, Checked.asNat_nat, Option.map, toFunction_meaning, ite_self] <;> rfl

/-- Continuations never take current payload rows as input. Current source facts
    are reauthorization evidence only, never a replacement materialization. -/
def continueCurrent (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) Current := fst _ _
def frozen (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) (Snapshot item aggregate) :=
  (first (second (ref .zero))).toFunction
def offset (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) .nat :=
  (first (second (second (ref .zero)))).toFunction
def limit (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) .nat :=
  (first (second (second (second (ref .zero))))).toFunction
def quotient (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) .nat :=
  (second (second (second (second (ref .zero))))).toFunction

def continueAllowed (policy : Policy) (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) .boolean :=
  SnapshotData.conjunction
    ((fork (continueCurrent item aggregate) ((frozen item aggregate).compose (snd _ _))).compose (currentAllowed item aggregate))
    (SnapshotData.conjunction
      (scalarLt ((continueCurrent item aggregate).compose clock) ((frozen item aggregate).compose (fst _ _)))
      (SnapshotData.conjunction
        (SnapshotData.conjunction (le (number 1) (limit item aggregate)) (le (limit item aggregate) (number policy.page)))
        (SnapshotData.conjunction
          (le (plus (offset item aggregate) (number 1))
            ((frozen item aggregate).compose ((snd _ _).compose ((rows item aggregate).compose (length item)))))
          (eqNat (offset item aggregate) ((fork (quotient item aggregate) (limit item aggregate)).compose multiply)))))

def continuePermitted (policy : Policy) (x : Checked (ContinueInput item aggregate)) : Bool :=
  let saved := x.parts.2.parts.1
  let position := x.parts.2.parts.2.parts.1.asNat
  let size := x.parts.2.parts.2.parts.2.parts.1.asNat
  currentPermitted x.parts.1 saved.parts.2 &&
    (decide (scalarValue x.parts.1.parts.1 < scalarValue saved.parts.1) &&
      ((decide (1 ≤ size) && decide (size ≤ policy.page)) &&
        (decide (position + 1 ≤ (sequenceValues saved.parts.2.parts.2.parts.1).length) &&
          (position == x.parts.2.parts.2.parts.2.parts.2.asNat * size))))

theorem continueAllowed_spec (policy : Policy) (x : Checked (ContinueInput item aggregate)) :
    (continueAllowed policy item aggregate).meaning x = boolean (continuePermitted policy x) := by
  simp only [continueAllowed, SnapshotData.conjunction_spec, PureFunction.compose_meaning,
    fork_spec, currentAllowed_spec, Checked.parts_pair, le_spec, scalarLt_spec, plus_spec, eqNat_spec,
    multiply_spec, number, constant_spec, DomainAuthority.truth_boolean, Checked.asNat_nat,
    continueCurrent, fst_spec, snd_spec, frozen, offset, limit, quotient, clock, rows,
    toFunction_meaning, first_value, second_value, ref_value, Environment.cons,
    DomainAuthority.length_checked_spec, continuePermitted]

def nextPage (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) (Page item aggregate) :=
  (fork ((frozen item aggregate).compose (snd _ _)) (fork (offset item aggregate) (limit item aggregate))).compose (page item aggregate)

def continueSnapshot (policy : Policy) (item aggregate : Ty) : PureFunction (ContinueInput item aggregate) (Result item aggregate) :=
  choose (continueAllowed policy item aggregate)
    (right (call (fork (frozen item aggregate) (nextPage item aggregate)) (ref .zero))).toFunction
    (constant (.left .unit))

def continueModel (policy : Policy) (x : Checked (ContinueInput item aggregate)) : Checked (Result item aggregate) :=
  if continuePermitted policy x then .right (.pair x.parts.2.parts.1
    (pageModel x.parts.2.parts.1.parts.2 x.parts.2.parts.2.parts.1.asNat x.parts.2.parts.2.parts.2.parts.1.asNat))
  else .left .unit

theorem continue_spec (policy : Policy) (x : Checked (ContinueInput item aggregate)) :
    (continueSnapshot policy item aggregate).meaning x = continueModel policy x := by
  simp only [continueSnapshot, choose_spec, continueAllowed_spec, DomainAuthority.truth_boolean,
    toFunction_meaning, right_value, call_value, ref_value, Environment.cons, fork_spec,
    nextPage, PureFunction.compose_meaning, page_spec, snd_spec, frozen, offset,
    limit, first_value, second_value, Checked.parts_pair, constant_spec, continueModel]

theorem frozenModel_success (policy : Policy) (x : Checked (CreateInput item aggregate))
    (saved : Checked (Snapshot item aggregate)) (success : frozenModel policy x = some saved) :
    scalarValue saved.parts.1 = scalarValue x.parts.1.parts.1 + policy.lifetime.val ∧
      saved.parts.2 = x.parts.2.parts.2.parts.2.parts.2 := by
  unfold frozenModel at success
  cases result : Library.FixedWord.checkedAddModel 64 x.parts.1.parts.1
      (Library.FixedWord.ofNat 64 policy.lifetime.val) with
  | none => simp [result] at success
  | some deadline =>
    simp only [result, Option.map_some, Option.some.injEq] at success
    subst saved
    refine ⟨?_, rfl⟩
    have exactValue := Library.FixedWord.checkedAddModel_exact 64 _ _ deadline result
    simpa only [scalarValue, Checked.parts_pair,
      Library.FixedWord.ofNat_exact 64 policy.lifetime.val policy.lifetime.isLt] using exactValue

/-- Every successful production expiry is exactly one day later, never wrapped. -/
theorem production_expiry (x : Checked (CreateInput item aggregate))
    (saved : Checked (Snapshot item aggregate)) (success : frozenModel production x = some saved) :
    scalarValue saved.parts.1 = scalarValue x.parts.1.parts.1 + 86400 :=
  (frozenModel_success production x saved success).1

theorem creation_no_truncation (policy : Policy) (x : Checked (CreateInput item aggregate))
    (saved : Checked (Snapshot item aggregate)) (success : frozenModel policy x = some saved) :
    saved.parts.2 = x.parts.2.parts.2.parts.2.parts.2 :=
  (frozenModel_success policy x saved success).2

theorem expiry_overflow_rejected (policy : Policy) (x : Checked (CreateInput item aggregate))
    (overflow : 2 ^ 64 ≤ scalarValue x.parts.1.parts.1 + policy.lifetime.val) :
    (create policy item aggregate).meaning x = .left .unit := by
  have rejected := (Library.FixedWord.checkedAddModel_overflow 64 x.parts.1.parts.1
    (Library.FixedWord.ofNat 64 policy.lifetime.val)).mpr
      (by simpa only [scalarValue, Library.FixedWord.ofNat_exact 64 policy.lifetime.val policy.lifetime.isLt]
        using overflow)
  rw [create_spec]
  simp [createModel, frozenModel, rejected, Library.optional]

theorem continuation_frozen (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (allowed : continuePermitted policy x = true) :
    (continueSnapshot policy item aggregate).meaning x = .right (.pair x.parts.2.parts.1
      (pageModel x.parts.2.parts.1.parts.2 x.parts.2.parts.2.parts.1.asNat x.parts.2.parts.2.parts.2.parts.1.asNat)) := by
  rw [continue_spec]
  simp only [continueModel, allowed, ↓reduceIte]

theorem continuation_denied (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (denied : currentPermitted x.parts.1 x.parts.2.parts.1.parts.2 = false) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  rw [continue_spec]
  simp [continueModel, continuePermitted, denied]

theorem creation_denied (policy : Policy) (x : Checked (CreateInput item aggregate))
    (denied : currentPermitted x.parts.1 x.parts.2.parts.2.parts.2.parts.2 = false) :
    (create policy item aggregate).meaning x = .left .unit := by
  rw [create_spec]
  simp [createModel, createPermitted, denied]

theorem cursor_mismatch (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (mismatch : sameBinding x.parts.1.parts.2.parts.1 x.parts.2.parts.1.parts.2.parts.1 = false) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  apply continuation_denied
  simp [currentPermitted, mismatch]

theorem cursor_expired (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (expired : scalarValue x.parts.2.parts.1.parts.1 ≤ scalarValue x.parts.1.parts.1) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  have invalid : ¬ scalarValue x.parts.1.parts.1 < scalarValue x.parts.2.parts.1.parts.1 := by omega
  rw [continue_spec]
  simp [continueModel, continuePermitted, invalid]

/-- Universal production bounds, not named uninterpreted policy bits. Capacity
    applies only when another page requires persistent snapshot admission. -/
theorem production_admission (x : Checked (CreateInput item aggregate))
    (allowed : createPermitted production x = true) :
    (sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1).length ≤ 1000 ∧
    scalarValue x.parts.2.parts.1 ≤ 8388608 ∧
    1 ≤ x.parts.2.parts.2.parts.2.parts.1.asNat ∧
    x.parts.2.parts.2.parts.2.parts.1.asNat ≤ 100 ∧
    ((sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1).length >
      x.parts.2.parts.2.parts.2.parts.1.asNat → x.parts.2.parts.2.parts.1.asNat < 100) := by
  simp only [createPermitted, Bool.and_eq_true, decide_eq_true_eq] at allowed
  refine ⟨allowed.2.2.1, allowed.2.2.2.1, allowed.2.1.1, allowed.2.1.2, ?_⟩
  intro more
  have capacity := allowed.2.2.2.2
  have notDone : ¬ (sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1).length ≤
      x.parts.2.parts.2.parts.2.parts.1.asNat := by omega
  simp only [notDone, ↓reduceIte, production] at capacity
  exact Nat.lt_of_add_one_le (of_decide_eq_true capacity)

/-- A denied source anywhere, including outside the exposed page, rejects the
    whole response: no rows, total, aggregate, or retained snapshot is returned. -/
theorem denied_source (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (source : Checked DomainAuthority.Row)
    (member : source ∈ sequenceValues x.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2)
    (denied : DomainAuthority.rowPermitted source = false) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  have notAll : (sequenceValues x.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2).all
      DomainAuthority.rowPermitted = false := by
    cases h : (sequenceValues x.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2).all DomainAuthority.rowPermitted with
    | false => rfl
    | true =>
      have good := List.all_eq_true.mp h source member
      rw [denied] at good
      contradiction
  apply continuation_denied
  simp [currentPermitted, DomainAuthority.permitted, notAll]

/-- The exposed count is the same sequence's length, independent of offset;
    both rows and aggregate come from the frozen content. -/
theorem page_count_consistency (content : Checked (Content item aggregate)) (offset limit : Nat) :
    (pageModel content offset limit).parts.2.parts.1.asNat =
      (sequenceValues content.parts.2.parts.1).length ∧
    (pageModel content offset limit).parts.2.parts.2.parts.1 = content.parts.2.parts.2.parts.2 := ⟨rfl, rfl⟩

/-- An adapter must separately justify these concrete correspondences. Pure
    facts do not authenticate themselves; matching lists alone cannot prove
    their completeness or their connection to live database rows. -/
structure AdapterPremises
    (CanonicalQueryEncoding FullAuthorityEncoding HistoryEncodingInjective
      TokenLookupAuthentic CompleteProtectedSources CurrentFactsBoundToKeys
      FactsAuthenticated CurrentClockFaithful SerializedSizeExact
      ActiveCountAfterExpiryCollection AtomicAdmissionAndRevalidation
      MaterializationFaithful AggregatePayloadFaithful : Prop) : Prop where
  query : CanonicalQueryEncoding
  authority : FullAuthorityEncoding
  history : HistoryEncodingInjective
  token : TokenLookupAuthentic
  completeSources : CompleteProtectedSources
  factsBound : CurrentFactsBoundToKeys
  authenticated : FactsAuthenticated
  clock : CurrentClockFaithful
  bytes : SerializedSizeExact
  active : ActiveCountAfterExpiryCollection
  serialized : AtomicAdmissionAndRevalidation
  materialization : MaterializationFaithful
  aggregate : AggregatePayloadFaithful

structure Implementation (item aggregate : Ty) where
  create : PureFunction (CreateInput item aggregate) (Result item aggregate)
  continueSnapshot : PureFunction (ContinueInput item aggregate) (Result item aggregate)

structure Laws (policy : Policy) (functions : Implementation item aggregate) : Prop where
  create : ∀ input, functions.create.meaning input = createModel policy input
  continueSnapshot : ∀ input, functions.continueSnapshot.meaning input = continueModel policy input

def implementation (policy : Policy) (item aggregate : Ty) : Implementation item aggregate :=
  ⟨create policy item aggregate, continueSnapshot policy item aggregate⟩
def definition (policy : Policy) (item aggregate : Ty) : Module.Definition (Implementation item aggregate) :=
  ⟨⟨"domain.snapshot", 1⟩, implementation policy item aggregate⟩
def specification (policy : Policy) (item aggregate : Ty) : Module.Specification (Implementation item aggregate) :=
  ⟨(definition policy item aggregate).identity, Laws policy⟩
theorem certificate (policy : Policy) (item aggregate : Ty) :
    Module.Certificate True (specification policy item aggregate) (definition policy item aggregate) :=
  ⟨fun _ => ⟨create_spec policy, continue_spec policy⟩⟩
def client (policy : Policy) (item aggregate : Ty) : Implementation item aggregate :=
  (Module.importDefinition (definition policy item aggregate) (specification policy item aggregate)
    (certificate policy item aggregate) True.intro).val

theorem client_spec (policy : Policy) (item aggregate : Ty) : Laws policy (client policy item aggregate) :=
  Module.import_sound (definition policy item aggregate) (specification policy item aggregate)
    (certificate policy item aggregate) True.intro

theorem create_executes (policy : Policy) (x : Checked (CreateInput item aggregate)) (world : World [] .unit) :
    evaluate ((client policy item aggregate).create.steps x + extraSteps)
      ((client policy item aggregate).create.cells x + extraCells)
      (client policy item aggregate).create.code (Environment.empty.cons x) world =
      .success (createModel policy x) world extraSteps extraCells := by
  rw [← (client_spec policy item aggregate).create x]
  exact (client policy item aggregate).create.executes x world

theorem continue_executes (policy : Policy) (x : Checked (ContinueInput item aggregate)) (world : World [] .unit) :
    evaluate ((client policy item aggregate).continueSnapshot.steps x + extraSteps)
      ((client policy item aggregate).continueSnapshot.cells x + extraCells)
      (client policy item aggregate).continueSnapshot.code (Environment.empty.cons x) world =
      .success (continueModel policy x) world extraSteps extraCells := by
  rw [← (client_spec policy item aggregate).continueSnapshot x]
  exact (client policy item aggregate).continueSnapshot.executes x world

/-- Declaration-bound composition uses the actual authority library result,
    not a separately asserted permission bit or a cached prior verdict. -/
theorem authority_dependency (x : Checked (GateInput item aggregate))
    (allowed : (currentAllowed item aggregate).meaning x = boolean true) :
    authorityClient.meaning x.parts.1.parts.2.parts.2.parts.2 = boolean true := by
  have h := congrArg DomainAuthority.truth allowed
  rw [currentAllowed_spec, DomainAuthority.truth_boolean, DomainAuthority.truth_boolean] at h
  simp only [currentPermitted, Bool.and_eq_true] at h
  have permitted := h.1
  rw [authorityClient_spec, permitted]

theorem authority_denial_composes (x : Checked (GateInput item aggregate))
    (denied : authorityClient.meaning x.parts.1.parts.2.parts.2.parts.2 = boolean false) :
    (currentAllowed item aggregate).meaning x = boolean false := by
  have h := congrArg DomainAuthority.truth denied
  rw [authorityClient_spec, DomainAuthority.truth_boolean, DomainAuthority.truth_boolean] at h
  rw [currentAllowed_spec]
  simp [currentPermitted, h]
  rfl


theorem continuation_validity (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (allowed : continuePermitted policy x = true) :
    scalarValue x.parts.1.parts.1 < scalarValue x.parts.2.parts.1.parts.1 ∧
    1 ≤ x.parts.2.parts.2.parts.2.parts.1.asNat ∧
    x.parts.2.parts.2.parts.2.parts.1.asNat ≤ policy.page ∧
    x.parts.2.parts.2.parts.1.asNat <
      (sequenceValues x.parts.2.parts.1.parts.2.parts.2.parts.1).length ∧
    x.parts.2.parts.2.parts.1.asNat =
      x.parts.2.parts.2.parts.2.parts.2.asNat * x.parts.2.parts.2.parts.2.parts.1.asNat := by
  simp only [continuePermitted, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at allowed
  exact ⟨allowed.2.1, allowed.2.2.1.1, allowed.2.2.1.2,
    allowed.2.2.2.1, allowed.2.2.2.2⟩

theorem invalid_limit_rejected (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (invalid : x.parts.2.parts.2.parts.2.parts.1.asNat = 0 ∨
      policy.page < x.parts.2.parts.2.parts.2.parts.1.asNat) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  have rejected : continuePermitted policy x = false := by
    cases h : continuePermitted policy x with
    | false => rfl
    | true =>
      have valid := continuation_validity policy x h
      rcases invalid with zero | large <;> omega
  rw [continue_spec]
  simp only [continueModel, rejected, Bool.false_eq_true, ↓reduceIte]

theorem invalid_offset_rejected (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (invalid :
      (sequenceValues x.parts.2.parts.1.parts.2.parts.2.parts.1).length ≤ x.parts.2.parts.2.parts.1.asNat ∨
      x.parts.2.parts.2.parts.1.asNat ≠
        x.parts.2.parts.2.parts.2.parts.2.asNat * x.parts.2.parts.2.parts.2.parts.1.asNat) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  have rejected : continuePermitted policy x = false := by
    cases h : continuePermitted policy x with
    | false => rfl
    | true =>
      have valid := continuation_validity policy x h
      rcases invalid with outside | misaligned
      · omega
      · exact False.elim (misaligned valid.2.2.2.2)
  rw [continue_spec]
  simp only [continueModel, rejected, Bool.false_eq_true, ↓reduceIte]

/-- Equivalence to the runtime modulo condition, with a checked quotient
    witness instead of a new trusted modulo primitive. -/
theorem alignment_witness (position size : Nat) :
    (∃ quotient, position = quotient * size) ↔ position % size = 0 := by
  constructor
  · rintro ⟨quotient, rfl⟩
    simp
  · intro aligned
    refine ⟨position / size, ?_⟩
    have h := Nat.mod_add_div position size
    rw [aligned, Nat.zero_add, Nat.mul_comm] at h
    exact h.symm

theorem binding_fields (a b : Checked Binding) :
    sameBinding a b = true ↔
      a.parts.1 = b.parts.1 ∧ a.parts.2.parts.1 = b.parts.2.parts.1 ∧
        a.parts.2.parts.2 = b.parts.2.parts.2 := by
  simp only [sameBinding, Bool.and_eq_true, decide_eq_true_eq]

theorem query_authority_history_mismatch (policy : Policy) (x : Checked (ContinueInput item aggregate))
    (mismatch :
      x.parts.1.parts.2.parts.1.parts.1 ≠ x.parts.2.parts.1.parts.2.parts.1.parts.1 ∨
      x.parts.1.parts.2.parts.1.parts.2.parts.1 ≠ x.parts.2.parts.1.parts.2.parts.1.parts.2.parts.1 ∨
      x.parts.1.parts.2.parts.1.parts.2.parts.2 ≠ x.parts.2.parts.1.parts.2.parts.1.parts.2.parts.2) :
    (continueSnapshot policy item aggregate).meaning x = .left .unit := by
  apply cursor_mismatch
  cases h : sameBinding x.parts.1.parts.2.parts.1 x.parts.2.parts.1.parts.2.parts.1 with
  | false => rfl
  | true =>
    have fields := (binding_fields _ _).mp h
    rcases mismatch with query | authority | history
    · exact False.elim (query fields.1)
    · exact False.elim (authority fields.2.1)
    · exact False.elim (history fields.2.2)

theorem oversized_materialization_rejected (x : Checked (CreateInput item aggregate))
    (oversized : 1000 < (sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1).length) :
    (create production item aggregate).meaning x = .left .unit := by
  have rejected : createPermitted production x = false := by
    cases h : createPermitted production x with
    | false => rfl
    | true =>
      have bounded := (production_admission x h).1
      omega
  rw [create_spec]
  simp only [createModel, rejected, Bool.false_eq_true, ↓reduceIte]

theorem page_partition_consistency (content : Checked (Content item aggregate)) (position size : Nat) :
    sequenceValues (pageModel content position size).parts.1 ++
      ((sequenceValues content.parts.2.parts.1).drop position).drop size =
        (sequenceValues content.parts.2.parts.1).drop position := by
  simp only [pageModel, Checked.parts_pair, sequenceValues_sequence]
  exact page_partition _ _ _

theorem page_preserves_order (relation : Checked item → Checked item → Prop)
    (content : Checked (Content item aggregate)) (position size : Nat)
    (ordered : (sequenceValues content.parts.2.parts.1).Pairwise relation) :
    (sequenceValues (pageModel content position size).parts.1).Pairwise relation := by
  simp only [pageModel, Checked.parts_pair, sequenceValues_sequence]
  exact page_order relation _ ordered _ _

theorem page_size_consistency (content : Checked (Content item aggregate)) (position size : Nat) :
    (sequenceValues (pageModel content position size).parts.1).length =
      min size ((pageModel content position size).parts.2.parts.1.asNat - position) := by
  simp only [pageModel, Checked.parts_pair, Checked.asNat_nat, sequenceValues_sequence,
    List.length_take, List.length_drop]

/-- The concrete deployment policy is itself a certified instantiation. A
    returned snapshot with no next offset is ephemeral: it consumes no slot. -/
def productionClient (item aggregate : Ty) : Implementation item aggregate := client production item aggregate

theorem productionClient_spec (item aggregate : Ty) : Laws production (productionClient item aggregate) :=
  client_spec production item aggregate

theorem protected_source_vector_checked (x : Checked (GateInput item aggregate))
    (allowed : currentPermitted x.parts.1 x.parts.2 = true) :
    x.parts.1.parts.2.parts.2.parts.1 = x.parts.2.parts.2.parts.2.parts.1 ∧
    (sequenceValues x.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2).length =
      (sequenceValues x.parts.2.parts.2.parts.2.parts.1).length ∧
    ∀ source ∈ sequenceValues x.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2,
      DomainAuthority.rowPermitted source = true := by
  simp only [currentPermitted, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at allowed
  have authority := allowed.1
  simp only [DomainAuthority.permitted, Bool.and_eq_true] at authority
  exact ⟨allowed.2.2.1, allowed.2.2.2, List.all_eq_true.mp authority.2.2.2⟩

/-- Even changing every live reauthorization fact cannot change the frozen
    payload. Both requests must independently pass the entire fresh guard. -/
theorem frozen_continuation_stable (policy : Policy)
    (x y : Checked (ContinueInput item aggregate))
    (saved : x.parts.2.parts.1 = y.parts.2.parts.1)
    (position : x.parts.2.parts.2.parts.1.asNat = y.parts.2.parts.2.parts.1.asNat)
    (size : x.parts.2.parts.2.parts.2.parts.1.asNat = y.parts.2.parts.2.parts.2.parts.1.asNat)
    (allowedX : continuePermitted policy x = true)
    (allowedY : continuePermitted policy y = true) :
    (continueSnapshot policy item aggregate).meaning x =
      (continueSnapshot policy item aggregate).meaning y := by
  rw [continuation_frozen policy x allowedX, continuation_frozen policy y allowedY,
    saved, position, size]

theorem next_offset_aligned (position size quotient : Nat)
    (aligned : position = quotient * size) :
    position + size = (quotient + 1) * size := by
  rw [aligned, Nat.add_mul, Nat.one_mul]

/-- The first response and the next frozen response consume adjacent prefixes.
    This does not assert that later reauthorization will succeed. -/
theorem adjacent_pages (content : Checked (Content item aggregate)) (position size : Nat) :
    sequenceValues (pageModel content position size).parts.1 ++
      (sequenceValues content.parts.2.parts.1).drop (position + size) =
        (sequenceValues content.parts.2.parts.1).drop position := by
  rw [← List.drop_drop]
  exact page_partition_consistency content position size

/- Internal result separation: the snapshot component is retained state for
    storage; only its Page component is the public response. Authentication of
    the lookup, canonical encoding (including the separate limit field), and
    atomic storage remain adapter obligations, not consequences of Checked. -/

end Ral.DomainSnapshot
