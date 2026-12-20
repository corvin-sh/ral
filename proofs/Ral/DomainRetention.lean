import Ral.RetentionData

namespace Ral.DomainRetention

open PureTerm Library SnapshotData RetentionData

@[simp] private theorem identity_spec (x : Checked a) :
    (PureFunction.identity a).meaning x = x := rfl

/-- Checked signed ingress, rather than Int.toNat (which silently maps negatives
    to zero). Both alternatives carry arbitrary-size binary magnitudes. -/
def checkedNatural : PureFunction Signed (.option Number) :=
  (cases (ref .zero) (literal (.left .unit)) (right (ref .zero))).toFunction

theorem checkedNatural_negative (n : Checked Number) :
    checkedNatural.meaning (.left n) = .left .unit := rfl
theorem checkedNatural_nonnegative (n : Checked Number) :
    checkedNatural.meaning (.right n) = .right n := rfl

abbrev RawRow (payload : Ty) := Ty.product Signed (.product Signed (.product Signed payload))
/-- All-or-nothing external row decoding; no filtering away invalid signed fields.
    The adapter must reject the request/snapshot on None, not drop that row. -/
def admitRow (payload : Ty) : PureFunction (RawRow payload) (.option (Row payload)) :=
  let data : PureTerm [Number, Number, Number, RawRow payload] payload :=
    second (second (second (ref (.successor (.successor (.successor .zero))))))
  let accepted : PureTerm [Number, Number, Number, RawRow payload] (.option (Row payload)) :=
    right (pair (ref (.successor (.successor .zero)))
      (pair (ref (.successor .zero)) (pair (ref .zero) data)))
  let holdChecked : PureTerm [Number, Number, RawRow payload] (.option (Row payload)) :=
    cases (first (second (second (ref (.successor (.successor .zero))))))
      (literal (.left .unit)) accepted
  let expiryChecked : PureTerm [Number, RawRow payload] (.option (Row payload)) :=
    cases (first (second (ref (.successor .zero))))
      (literal (.left .unit)) holdChecked
  (cases (first (ref .zero)) (literal (.left .unit)) expiryChecked).toFunction

theorem admitRow_nonnegative (id expires hold : Checked Number) (data : Checked payload) :
    (admitRow payload).meaning (.pair (.right id) (.pair (.right expires) (.pair (.right hold) data))) =
      .right (.pair id (.pair expires (.pair hold data))) := rfl

theorem admitRow_negative_id (id : Checked Number) (rest : Checked (.product Signed (.product Signed payload))) :
    (admitRow payload).meaning (.pair (.left id) rest) = .left .unit := rfl

theorem admitRow_negative_expiry (id expires : Checked Number) (rest : Checked (.product Signed payload)) :
    (admitRow payload).meaning (.pair (.right id) (.pair (.left expires) rest)) = .left .unit := rfl

theorem admitRow_negative_hold (id expires hold : Checked Number) (data : Checked payload) :
    (admitRow payload).meaning (.pair (.right id) (.pair (.right expires) (.pair (.left hold) data))) =
      .left .unit := rfl

private def signedMagnitude : PureFunction Signed Number :=
  (cases (ref .zero) (ref .zero) (ref .zero)).toFunction
private def signedNonnegative : PureFunction Signed .boolean :=
  (cases (ref .zero) (literal (boolean false)) (literal (boolean true))).toFunction

private theorem signed_cases (x : Checked Signed) :
    (∃ n, x = Checked.left n) ∨ (∃ n, x = Checked.right n) := by
  obtain ⟨raw, typed⟩ := x
  cases typed with
  | left h => exact .inl ⟨⟨_, h⟩, rfl⟩
  | right h => exact .inr ⟨⟨_, h⟩, rfl⟩

private def clockCode : PureFunction (Input payload) Number :=
  (fst _ _).compose signedMagnitude
private def clockGuard : PureFunction (Input payload) .boolean :=
  (fst _ _).compose signedNonnegative

@[simp] private theorem clockCode_spec (x : Checked (Input payload)) :
    BinaryNatural.value (clockCode.meaning x) = clock x := by
  rcases signed_cases x.parts.1 with ⟨n, h⟩ | ⟨n, h⟩ <;>
    simp only [clockCode, PureFunction.compose_meaning, fst_spec, signedMagnitude,
      toFunction_meaning, cases_value, ref_value, Environment.cons,
      Checked.branch_left, Checked.branch_right, clock, h]

@[simp] private theorem clockGuard_spec (x : Checked (Input payload)) :
    clockGuard.meaning x = boolean (nonnegative x.parts.1) := by
  rcases signed_cases x.parts.1 with ⟨n, h⟩ | ⟨n, h⟩ <;>
    simp only [clockGuard, PureFunction.compose_meaning, fst_spec, signedNonnegative,
      toFunction_meaning, cases_value, literal_value, ref_value, Environment.cons,
      Checked.branch_left, Checked.branch_right, nonnegative, h]

private def schemaCode : PureFunction (Input payload) Identity :=
  (first (second (ref .zero))).toFunction
private def historyCode : PureFunction (Input payload) Identity :=
  (first (second (second (ref .zero)))).toFunction
private def presentedCode : PureFunction (Input payload) Identity :=
  (first (second (second (second (ref .zero))))).toFunction
private def tombstonesCode : PureFunction (Input payload) (.list Number) :=
  (first (second (second (second (second (ref .zero)))))).toFunction
private def entriesCode : PureFunction (Input payload) (.list (Entry payload)) :=
  (second (second (second (second (second (ref .zero)))))).toFunction
private def sourceId : PureFunction (Entry payload) Number :=
  (first (first (ref .zero))).toFunction
private def rereadId : PureFunction (Entry payload) Number :=
  (first (second (ref .zero))).toFunction
private def expiryCode : PureFunction (Row payload) Number :=
  (first (second (ref .zero))).toFunction
private def holdCode : PureFunction (Row payload) Number :=
  (first (second (second (ref .zero)))).toFunction

private def equalNumber (a b : PureFunction input Number) : PureFunction input .boolean :=
  (fork a b).compose BinaryNatural.equal
private def leNumber (a b : PureFunction input Number) : PureFunction input .boolean :=
  (fork a b).compose BinaryNatural.lessEqual

@[simp] private theorem equalNumber_spec (a b : PureFunction input Number) (x : Checked input) :
    (equalNumber a b).meaning x = boolean
      (decide (BinaryNatural.value (a.meaning x) = BinaryNatural.value (b.meaning x))) := by
  simp only [equalNumber, PureFunction.compose_meaning, fork_spec, BinaryNatural.equal_values]
  congr 1

@[simp] private theorem leNumber_spec (a b : PureFunction input Number) (x : Checked input) :
    (leNumber a b).meaning x = boolean
      (decide (BinaryNatural.value (a.meaning x) ≤ BinaryNatural.value (b.meaning x))) := by
  simp only [leNumber, PureFunction.compose_meaning, fork_spec, BinaryNatural.lessEqual_checked]

private def eligibility : PureFunction (.product Number (Row payload)) .boolean :=
  conjunction (leNumber ((snd _ _).compose expiryCode) (fst _ _))
    (equalNumber ((snd _ _).compose holdCode) (constant BinaryNatural.zero))

private theorem eligibility_spec (now : Checked Number) (row : Checked (Row payload)) :
    eligibility.meaning (.pair now row) = boolean (eligible (BinaryNatural.value now) row) := by
  simp only [eligibility, conjunction_spec, leNumber_spec, equalNumber_spec,
    PureFunction.compose_meaning, fst_spec, snd_spec, Checked.parts_pair,
    constant_spec, DomainAuthority.truth_boolean, BinaryNatural.value_zero]
  rfl

private def candidate : PureFunction (.product (Input payload) (Entry payload)) .boolean :=
  (fork ((fst _ _).compose clockCode) ((snd _ _).compose (fst _ _))).compose eligibility

private theorem candidate_spec (x : Checked (Input payload)) (entry : Checked (Entry payload)) :
    candidate.meaning (.pair x entry) = boolean (eligible (clock x) entry.parts.1) := by
  simp only [candidate, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, eligibility_spec, clockCode_spec]

/-- Filtering and sorting traverse the actual sequence; LIMIT alone uses unary
    Nat, with exactly the source constant 128. Scalars remain binary throughout. -/
def select : PureFunction (Input payload) (.list (Entry payload)) :=
  ((fork (PureFunction.identity _) entriesCode).compose (filterWith candidate)).compose
    ((sort (idOrder payload)).compose
      ((fork (constant (.nat 128)) (PureFunction.identity _)).compose (Traversal.takeRows _)))

theorem select_spec (x : Checked (Input payload)) :
    select.meaning x = sequence (selected x) := by
  simp only [select, PureFunction.compose_meaning, fork_spec, identity_spec,
    filterWith_spec candidate (fun x e => eligible (clock x) e.parts.1) candidate_spec,
    Checked.parts_pair, sort_spec, constant_spec, Traversal.takeRows_spec]
  rfl

private def different : PureFunction (.product Number Number) .boolean :=
  choose (equalNumber (fst _ _) (snd _ _)) (constant (boolean false)) (constant (boolean true))

private theorem different_spec (id other : Checked Number) :
    different.meaning (.pair id other) =
      boolean (decide (BinaryNatural.value id ≠ BinaryNatural.value other)) := by
  simp only [different, choose_spec, equalNumber_spec, fst_spec, snd_spec, Checked.parts_pair,
    DomainAuthority.truth_boolean, constant_spec]
  by_cases h : BinaryNatural.value id = BinaryNatural.value other <;> simp [h] <;> rfl

private def fresh : PureFunction (.product (Input payload) (Entry payload)) .boolean :=
  (fork ((snd _ _).compose sourceId) ((fst _ _).compose tombstonesCode)).compose (allWith different)

private theorem fresh_spec (x : Checked (Input payload)) (entry : Checked (Entry payload)) :
    fresh.meaning (.pair x entry) = boolean (decide (idOf entry.parts.1 ∉ tombstonesOf x)) := by
  simp only [fresh, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec, Checked.parts_pair,
    allWith_spec different (fun a b => decide (BinaryNatural.value a ≠ BinaryNatural.value b)) different_spec]
  apply congrArg boolean
  apply Bool.eq_iff_iff.mpr
  change
    ((sequenceValues x.parts.2.parts.2.parts.2.parts.2.parts.1).all
      (fun other => decide (idOf entry.parts.1 ≠ BinaryNatural.value other)) = true) ↔
      decide (idOf entry.parts.1 ∉ tombstonesOf x) = true
  simp only [List.all_eq_true, decide_eq_true_eq, tombstonesOf, List.mem_map]
  constructor
  · intro all absent
    obtain ⟨other, member, same⟩ := absent
    exact all other member same.symm
  · intro absent other member same
    exact absent ⟨other, member, same.symm⟩

private def recheck (policy : Policy payload) : PureFunction (.product (Input payload) (Entry payload)) .boolean :=
  conjunction (((snd _ _).compose (snd _ _)).compose policy.validate)
    (conjunction
      ((fork ((fst _ _).compose clockCode) ((snd _ _).compose (snd _ _))).compose eligibility)
      (conjunction (equalNumber ((snd _ _).compose sourceId) ((snd _ _).compose rereadId)) fresh))

private theorem recheck_spec (policy : Policy payload) (x : Checked (Input payload))
    (entry : Checked (Entry payload)) :
    (recheck policy).meaning (.pair x entry) = boolean (rowOK policy x entry) := by
  simp only [recheck, conjunction_spec, PureFunction.compose_meaning, fork_spec,
    fst_spec, snd_spec, Checked.parts_pair, policy.correct, eligibility_spec,
    clockCode_spec, equalNumber_spec, fresh_spec, DomainAuthority.truth_boolean]
  rfl

private def identityEqual (a b : PureFunction input Identity) : PureFunction input .boolean :=
  (fork a b).compose (sequenceEquality natEquality).compare

@[simp] private theorem identityEqual_spec (a b : PureFunction input Identity) (x : Checked input) :
    (identityEqual a b).meaning x = boolean (decide (a.meaning x = b.meaning x)) := by
  simp only [identityEqual, PureFunction.compose_meaning, fork_spec, Equality.correct]

private def proposalCode : PureFunction (.list (Entry payload)) Proposal :=
  ((map sourceId).compose
    (fork (PureFunction.identity _) (PureFunction.identity _)))

private theorem proposalCode_spec (rows : List (Checked (Entry payload))) :
    proposalCode.meaning (sequence rows) =
      .pair (sequence (rows.map (fun e => e.parts.1.parts.1)))
        (sequence (rows.map (fun e => e.parts.1.parts.1))) := by
  simp only [proposalCode, PureFunction.compose_meaning, map_spec, fork_spec,
    identity_spec]
  rfl

private def reject (reason : Nat) : PureFunction input Result := constant (.left (.nat reason))

private def finish (policy : Policy payload) :
    PureFunction (.product (Input payload) (.list (Entry payload))) Result :=
  choose (allWith (recheck policy))
    (((snd _ _).compose proposalCode).compose ((right (ref .zero)).toFunction)) (reject 5)

private theorem finish_spec (policy : Policy payload) (x : Checked (Input payload))
    (rows : List (Checked (Entry payload))) :
    (finish policy).meaning (.pair x (sequence rows)) =
      if rows.all (rowOK policy x) then
        .right (.pair (sequence (rows.map (fun e => e.parts.1.parts.1)))
          (sequence (rows.map (fun e => e.parts.1.parts.1))))
      else .left (.nat 5) := by
  simp only [finish, choose_spec,
    allWith_spec (recheck policy) (rowOK policy) (recheck_spec policy),
    Checked.parts_pair, sequenceValues_sequence, DomainAuthority.truth_boolean,
    PureFunction.compose_meaning, snd_spec, proposalCode_spec, reject, constant_spec]
  rfl

/-- Policy is a source-time parameter, not an input bit that authorizes deletion.
    Selection is let-bound once and reused for rechecks and both intent vectors. -/
def constructor (policy : Option (Policy payload)) : PureFunction (Input payload) Result :=
  choose clockGuard
    (match policy with
    | none => reject 2
    | some p =>
      choose (identityEqual schemaCode (constant p.schema))
        (choose (identityEqual historyCode presentedCode)
          ((fork (PureFunction.identity _) select).compose (finish p)) (reject 4)) (reject 3))
    (reject 1)

theorem constructor_spec (policy : Option (Policy payload)) (x : Checked (Input payload)) :
    (constructor policy).meaning x = prepare policy x := by
  cases policy with
  | none =>
    simp only [constructor, choose_spec, clockGuard_spec, DomainAuthority.truth_boolean,
      reject, constant_spec, prepare]
  | some p =>
    simp only [constructor, choose_spec, clockGuard_spec, identityEqual_spec,
      DomainAuthority.truth_boolean, constant_spec, PureFunction.compose_meaning,
      fork_spec, identity_spec, select_spec, finish_spec, reject, decide_eq_true_eq]
    change (if nonnegative x.parts.1 then
      if decide (schemaOf x = p.schema) then
        if historyOf x = presentedOf x then
          if (selected x).all (rowOK p x) then .right (proposal x) else .left (.nat 5)
        else .left (.nat 4)
      else .left (.nat 3)
      else .left (.nat 1)) = prepare (some p) x
    simp only [decide_eq_true_eq]
    rfl

def definition (policy : Option (Policy payload)) : Module.Definition (PureFunction (Input payload) Result) :=
  ⟨⟨"retention.prepare", 1⟩, constructor policy⟩
def specification (policy : Option (Policy payload)) : Module.Specification (PureFunction (Input payload) Result) :=
  ⟨⟨"retention.checked-atomic-proposal", 1⟩, fun f => ∀ x, f.meaning x = prepare policy x⟩
theorem certificate (policy : Option (Policy payload)) :
    Module.Certificate True (specification policy) (definition policy) :=
  ⟨fun _ => constructor_spec policy⟩
def client (policy : Option (Policy payload)) : PureFunction (Input payload) Result :=
  (Module.importDefinition (definition policy) (specification policy) (certificate policy) True.intro).val

theorem client_spec (policy : Option (Policy payload)) (x : Checked (Input payload)) :
    (client policy).meaning x = prepare policy x :=
  Module.import_sound (definition policy) (specification policy) (certificate policy) True.intro x

theorem client_executes (policy : Option (Policy payload)) (x : Checked (Input payload))
    (world : World [] .unit) :
    evaluate ((client policy).steps x + extraSteps) ((client policy).cells x + extraCells)
      (client policy).code (Environment.empty.cons x) world =
      .success (prepare policy x) world extraSteps extraCells := by
  rw [← client_spec policy x]
  exact ((client policy).correct x world).execute

theorem client_negative_clock (policy : Option (Policy payload)) (x : Checked (Input payload))
    (negative : nonnegative x.parts.1 = false) :
    (client policy).meaning x = .left (.nat 1) := by
  rw [client_spec]; simp [prepare, negative]

theorem client_stale_history (policy : Policy payload) (x : Checked (Input payload))
    (clockOK : nonnegative x.parts.1 = true) (schemaOK : schemaOf x = policy.schema)
    (stale : historyOf x ≠ presentedOf x) :
    (client (some policy)).meaning x = .left (.nat 4) := by
  rw [client_spec]; simp [prepare, clockOK, schemaOK, stale]

theorem client_recheck_failure (policy : Policy payload) (x : Checked (Input payload))
    (clockOK : nonnegative x.parts.1 = true) (schemaOK : schemaOf x = policy.schema)
    (historyOK : historyOf x = presentedOf x)
    (failed : (selected x).all (rowOK policy x) = false) :
    (client (some policy)).meaning x = .left (.nat 5) := by
  rw [client_spec]; simp [prepare, clockOK, schemaOK, historyOK, failed]

def isPrepared (result : Checked Result) : Bool :=
  match result.branch with | .inl _ => false | .inr _ => true

theorem client_admission (policy : Policy payload) (x : Checked (Input payload)) :
    isPrepared ((client (some policy)).meaning x) =
      (nonnegative x.parts.1 && (decide (schemaOf x = policy.schema) &&
        (decide (historyOf x = presentedOf x) && (selected x).all (rowOK policy x)))) := by
  rw [client_spec]
  cases clockOK : nonnegative x.parts.1 <;>
    by_cases schemaOK : schemaOf x = policy.schema <;>
    by_cases historyOK : historyOf x = presentedOf x <;>
    cases rowsOK : (selected x).all (rowOK policy x) <;>
    simp [prepare, isPrepared, clockOK, schemaOK, historyOK, rowsOK,
      Checked.branch_left, Checked.branch_right]

theorem client_success_requirements (policy : Policy payload) (x : Checked (Input payload))
    (success : isPrepared ((client (some policy)).meaning x) = true) :
    nonnegative x.parts.1 = true ∧ schemaOf x = policy.schema ∧
      historyOf x = presentedOf x ∧ (selected x).all (rowOK policy x) = true := by
  rw [client_admission] at success
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using success

theorem client_prepares (policy : Policy payload) (x : Checked (Input payload))
    (clockOK : nonnegative x.parts.1 = true) (schemaOK : schemaOf x = policy.schema)
    (historyOK : historyOf x = presentedOf x) (rowsOK : (selected x).all (rowOK policy x) = true) :
    (client (some policy)).meaning x = .right (proposal x) := by
  rw [client_spec]; simp [prepare, clockOK, schemaOK, historyOK, rowsOK]

theorem client_success_exact (policy : Policy payload) (x : Checked (Input payload))
    (success : isPrepared ((client (some policy)).meaning x) = true) :
    (client (some policy)).meaning x = .right (proposal x) := by
  obtain ⟨clockOK, schemaOK, historyOK, rowsOK⟩ := client_success_requirements policy x success
  exact client_prepares policy x clockOK schemaOK historyOK rowsOK

theorem client_selected_rechecked (policy : Policy payload) (x : Checked (Input payload))
    (success : isPrepared ((client (some policy)).meaning x) = true)
    (entry : Checked (Entry payload)) (member : entry ∈ selected x) :
    policy.valid entry.parts.2 = true ∧ eligible (clock x) entry.parts.2 = true ∧
      idOf entry.parts.1 = idOf entry.parts.2 ∧ idOf entry.parts.1 ∉ tombstonesOf x :=
  rechecked_rows policy x (client_success_requirements policy x success).2.2.2 entry member

theorem client_missing_policy (x : Checked (Input payload))
    (clockOK : nonnegative x.parts.1 = true) :
    (client none).meaning x = .left (.nat 2) := by
  rw [client_spec]; simp [prepare, clockOK]

theorem client_schema_mismatch (policy : Policy payload) (x : Checked (Input payload))
    (clockOK : nonnegative x.parts.1 = true) (mismatch : schemaOf x ≠ policy.schema) :
    (client (some policy)).meaning x = .left (.nat 3) := by
  rw [client_spec]; simp [prepare, clockOK, mismatch]

/-- Acknowledgement classifier. Codes: 0 unknown, 1 acknowledged committed,
    2 failed. All other observations remain unknown. This classifies evidence;
    untrusted input 1 is NOT proof that a database actually committed. -/
def resolve : PureFunction .nat .nat :=
  choose (eqNat (PureFunction.identity _) (number 1)) (number 1)
    (choose (eqNat (PureFunction.identity _) (number 2)) (number 2) (number 0))

theorem resolve_spec (input : Checked .nat) :
    resolve.meaning input = .nat (if input.asNat = 1 then 1 else if input.asNat = 2 then 2 else 0) := by
  simp only [resolve, choose_spec, eqNat_spec, identity_spec,
    number, constant_spec, Checked.asNat_nat, DomainAuthority.truth_boolean]
  simp only [beq_iff_eq]
  by_cases one : input.asNat = 1 <;> by_cases two : input.asNat = 2 <;>
    simp [one, two] <;> rfl

theorem failed_not_applied : resolve.meaning (.nat 2) = .nat 2 := by rw [resolve_spec]; rfl
theorem unknown_not_applied : resolve.meaning (.nat 0) = .nat 0 := by rw [resolve_spec]; rfl

/-- The external adapter must establish this proposition from its actual commit
    protocol, not construct it from a wire Boolean. Unknown/failure conveys no
    knowledge of which state survived. Atomicity disallows a tombstone-only or
    delete-only state, but is an explicit assumption about the DB transaction. -/
structure CommitEvidence (before after actual : state) (observation : Nat) : Prop where
  atomic : actual = before ∨ actual = after
  acknowledged : observation = 1 → actual = after

theorem definitely_applied (before after actual : state) (observation : Nat)
    (evidence : CommitEvidence before after actual observation)
    (acknowledged : observation = 1) : actual = after := evidence.acknowledged acknowledged

theorem unknown_allows_before (before after : state) : CommitEvidence before after before 0 :=
  ⟨Or.inl rfl, by intro h; cases h⟩
theorem unknown_allows_after (before after : state) : CommitEvidence before after after 0 :=
  ⟨Or.inr rfl, by intro h; cases h⟩
theorem failure_allows_after (before after : state) : CommitEvidence before after after 2 :=
  ⟨Or.inr rfl, by intro h; cases h⟩

end Ral.DomainRetention
