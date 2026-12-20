import Ral.TableConstraintData
import Ral.BinaryNaturalAdd

namespace Ral.DomainTableConstraint
open PureTerm Library SnapshotData TableConstraintData

private def checkedChoose (p : Check a) (yes no : PureFunction a b) : PureFunction a b :=
  choose p.code yes no

private theorem checkedChoose_spec (p : Check a) (yes no : PureFunction a b) (x : Checked a) :
    (checkedChoose p yes no).meaning x =
      if p.model x then yes.meaning x else no.meaning x := by
  rw [checkedChoose, choose_spec, p.correct, DomainAuthority.truth_boolean]

def rowProtection (s : Schema row) (p : Check (.product row row)) :
    Check (.product (.list row) row) :=
  Check.pull (fork (snd _ _) (fst _ _))
    (Check.allWith (Check.implies
      (Check.equal s.physical.equality
        ((fst _ _).compose s.physical.project) ((snd _ _).compose s.physical.project)) p))

theorem rowProtection_model (s : Schema row) (p : Check (.product row row))
    (old : Checked (.list row)) (r : Checked row) :
    (rowProtection s p).model (.pair old r) =
      (sequenceValues old).all (fun previous =>
        !decide (s.physical.project.meaning r = s.physical.project.meaning previous) ||
          p.model (.pair r previous)) := by
  simp only [rowProtection, Check.pull, Check.allWith, Check.implies, Check.either,
    Check.neg, Check.both, Check.equal, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, PureFunction.compose_meaning, Bool.not_and, Bool.not_not]
  congr 1

/-- First failing row, in supplied participant-first order. Within each row the
    source order is immutable owner, immutable tenant, then validate_row. -/
def rowError (s : Schema row) : PureFunction (.product (.list row) row) .nat :=
  checkedChoose (rowProtection s s.ownerPreserved)
    (checkedChoose (rowProtection s s.tenantPreserved)
      (checkedChoose (Check.pull (snd _ _) s.rowValid) (constant (.nat 0)) (constant (.nat 5)))
      (constant (.nat 4)))
    (constant (.nat 3))

def rowErrorModel (s : Schema row) (old : Checked (.list row)) (r : Checked row) : Nat :=
  let matching := fun previous => decide (s.physical.project.meaning r = s.physical.project.meaning previous)
  if (sequenceValues old).all (fun previous => !matching previous || s.ownerPreserved.model (.pair r previous)) then
    if (sequenceValues old).all (fun previous => !matching previous || s.tenantPreserved.model (.pair r previous)) then
      if s.rowValid.model r then 0 else 5
    else 4
  else 3

theorem rowError_spec (s : Schema row) (old : Checked (.list row)) (r : Checked row) :
    (rowError s).meaning (.pair old r) = .nat (rowErrorModel s old r) := by
  simp only [rowError, checkedChoose_spec, rowProtection_model, Check.pull, snd_spec,
    Checked.parts_pair, constant_spec, rowErrorModel]
  split <;> (try split) <;> (try split) <;> simp_all only [↓reduceIte] <;> rfl

def firstErrorBody (f : PureFunction (.product ctx row) .nat) :
    PureTerm [.sum .unit (.product row .nat), .product ctx (.list row)] .nat :=
  cases (ref .zero) (literal (.nat 0))
    (bind (call f (pair (first (ref (.successor (.successor .zero)))) (first (ref .zero))))
      (cases (call Library.equal (pair (ref .zero) (literal (.nat 0))))
        (second (ref (.successor (.successor .zero)))) (ref (.successor .zero))))

def firstError (f : PureFunction (.product ctx row) .nat) :
    PureFunction (.product ctx (.list row)) .nat :=
  (sequenceFold (second (ref .zero)) (firstErrorBody f)).toFunction

def firstErrorModel (f : Checked ctx → Checked row → Nat) (c : Checked ctx) : List (Checked row) → Nat
  | [] => 0
  | r :: rs => let n := f c r; if n = 0 then firstErrorModel f c rs else n

theorem firstError_loop (f : PureFunction (.product ctx row) .nat)
    (model : Checked ctx → Checked row → Nat)
    (correct : ∀ c r, f.meaning (.pair c r) = .nat (model c r))
    (env : Environment [.product ctx (.list row)]) (rows : List (Checked row)) :
    (sequenceFoldRun (firstErrorBody f) env rows).value =
      .nat (firstErrorModel model (env .zero).parts.1 rows) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((firstErrorBody f).run (env.cons (.right (.pair r
      (sequenceFoldRun (firstErrorBody f) env rs).value)))).value = _
    rw [ih]
    simp only [firstErrorBody, cases_value, bind_value, call_value, pair_value,
      first_value, second_value, ref_value, literal_value, Environment.cons,
      Checked.branch_right, Checked.parts_pair, correct]
    erw [call_value]
    simp only [pair_value, ref_value, literal_value, Environment.cons,
      DomainAuthority.nat_equal_spec, Checked.asNat_nat]
    by_cases h : model (env .zero).parts.1 r = 0 <;>
      simp [h, firstErrorModel, boolean, Checked.branch_left, Checked.branch_right,
        first_value, second_value, ref_value, Environment.cons, Checked.parts_pair]

theorem firstError_spec (f : PureFunction (.product ctx row) .nat)
    (model : Checked ctx → Checked row → Nat)
    (correct : ∀ c r, f.meaning (.pair c r) = .nat (model c r))
    (x : Checked (.product ctx (.list row))) :
    (firstError f).meaning x = .nat (firstErrorModel model x.parts.1 (sequenceValues x.parts.2)) :=
  firstError_loop f model correct (Environment.empty.cons x) _

def rowErrors (s : Schema row) : PureFunction (Input row) .nat :=
  (fork beforeCode afterCode).compose (firstError (rowError s))

def uniqueCheck (s : Schema row) : Check (.list row) := allChecks (s.uniques.map Key.unique)
def foreignCheck (s : Schema row) : Check (.list row) := allChecks s.foreignKeys

/-- 1 duplicate physical participant, 2 duplicate final physical row, 3 owner,
    4 tenant, 5 declared type/invariant, 6 UNIQUE, 7 FK. These are normalized
    proof-interface errors, not HTTP statuses. Source front-end guards/authz and
    SQLite engine failure ordering are outside this complete-poststate stage. -/
def error (s : Schema row) (x : Checked (Input row)) : Nat :=
  if s.physical.unique.model (participantsCode.meaning x) then
    if s.physical.unique.model (afterCode.meaning x) then
      let n := firstErrorModel (rowErrorModel s) x.parts.1 (sequenceValues x.parts.2.parts.1)
      if n = 0 then
        if (uniqueCheck s).model x.parts.2.parts.1 then
          if (foreignCheck s).model x.parts.2.parts.1 then 0 else 7
        else 6
      else n
    else 2
  else 1

def errorCode (s : Schema row) : PureFunction (Input row) .nat :=
  checkedChoose (Check.pull participantsCode s.physical.unique)
    (checkedChoose (Check.pull afterCode s.physical.unique)
      (checkedChoose (Check.equal natEquality (rowErrors s) (constant (.nat 0)))
        (checkedChoose (Check.pull afterCode (uniqueCheck s))
          (checkedChoose (Check.pull afterCode (foreignCheck s)) (constant (.nat 0)) (constant (.nat 7)))
          (constant (.nat 6)))
        (rowErrors s))
      (constant (.nat 2)))
    (constant (.nat 1))

private theorem nat_decide_zero (n : Nat) :
    decide (Checked.nat n = Checked.nat 0) = decide (n = 0) := by
  congr 1
  exact propext ⟨fun h => congrArg Checked.asNat h, fun h => congrArg Checked.nat h⟩

theorem errorCode_spec (s : Schema row) (x : Checked (Input row)) :
    (errorCode s).meaning x = .nat (error s x) := by
  have rows : (rowErrors s).meaning x = .nat
      (firstErrorModel (rowErrorModel s) x.parts.1 (sequenceValues x.parts.2.parts.1)) := by
    simp only [rowErrors, PureFunction.compose_meaning, fork_spec,
      firstError_spec (rowError s) (rowErrorModel s) (rowError_spec s), Checked.parts_pair]
    rfl
  simp only [errorCode, checkedChoose_spec, Check.pull, Check.equal, rows, constant_spec,
    nat_decide_zero, decide_eq_true_eq]
  change (if s.physical.unique.model (participantsCode.meaning x) then
    if s.physical.unique.model (afterCode.meaning x) then
      if firstErrorModel (rowErrorModel s) x.parts.1 (sequenceValues x.parts.2.parts.1) = 0 then
        if (uniqueCheck s).model x.parts.2.parts.1 then
          if (foreignCheck s).model x.parts.2.parts.1 then Checked.nat 0 else Checked.nat 7
        else Checked.nat 6
      else Checked.nat (firstErrorModel (rowErrorModel s) x.parts.1 (sequenceValues x.parts.2.parts.1))
    else Checked.nat 2 else Checked.nat 1) = _
  unfold error
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all only [↓reduceIte]

def prepare (s : Schema row) (x : Checked (Input row)) : Checked (Output row) :=
  .pair (if error s x = 0 then x.parts.2.parts.1 else x.parts.1) (.nat (error s x))

def implementation (s : Schema row) : PureFunction (Input row) (Output row) :=
  (bind (call (errorCode s) (ref .zero))
    (pair
      (cases (call Library.equal (pair (ref .zero) (literal (.nat 0))))
        (first (second (ref (.successor (.successor .zero)))))
        (first (ref (.successor (.successor .zero)))))
      (ref .zero))).toFunction

theorem implementation_spec (s : Schema row) (x : Checked (Input row)) :
    (implementation s).meaning x = prepare s x := by
  simp only [implementation, toFunction_meaning, bind_value, call_value, ref_value,
    literal_value, Environment.cons, errorCode_spec, pair_value, cases_value]
  erw [call_value]
  simp only [pair_value, ref_value, literal_value, Environment.cons,
    DomainAuthority.nat_equal_spec, Checked.asNat_nat]
  by_cases h : error s x = 0 <;>
    simp [h, prepare, boolean, Checked.branch_left, Checked.branch_right,
      first_value, second_value, ref_value, Environment.cons, Checked.parts_pair]

def definition (s : Schema row) : Module.Definition (PureFunction (Input row) (Output row)) :=
  ⟨⟨"table.complete-poststate", 1⟩, implementation s⟩
def specification (s : Schema row) : Module.Specification (PureFunction (Input row) (Output row)) :=
  ⟨⟨"table.complete-poststate.ordered-rejection", 1⟩, fun f => ∀ x, f.meaning x = prepare s x⟩
theorem certificate (s : Schema row) : Module.Certificate True (specification s) (definition s) :=
  ⟨fun _ => implementation_spec s⟩
def client (s : Schema row) : PureFunction (Input row) (Output row) :=
  (Module.importDefinition (definition s) (specification s) (certificate s) True.intro).val
theorem client_spec (s : Schema row) (x : Checked (Input row)) :
    (client s).meaning x = prepare s x :=
  Module.import_sound (definition s) (specification s) (certificate s) True.intro x

theorem rejection_preserves_snapshot (s : Schema row) (x : Checked (Input row))
    (rejected : error s x ≠ 0) : ((client s).meaning x).parts.1 = x.parts.1 := by
  rw [client_spec]; simp only [prepare, rejected, ↓reduceIte, Checked.parts_pair]

theorem acceptance_constraints (s : Schema row) (x : Checked (Input row))
    (accepted : error s x = 0) :
    s.physical.unique.model x.parts.2.parts.1 = true ∧
    (uniqueCheck s).model x.parts.2.parts.1 = true ∧
    (foreignCheck s).model x.parts.2.parts.1 = true := by
  unfold error at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  rename_i physical
  dsimp only at accepted
  split at accepted
  · split at accepted <;> try contradiction
    rename_i unique
    split at accepted <;> try contradiction
    exact ⟨physical, unique, by assumption⟩
  · contradiction

theorem firstError_zero (f : Checked ctx → Checked row → Nat) (c : Checked ctx)
    (rows : List (Checked row)) (h : firstErrorModel f c rows = 0) :
    ∀ r ∈ rows, f c r = 0 := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [firstErrorModel] at h
    by_cases hz : f c r = 0
    · simp only [hz, ↓reduceIte] at h
      intro q member
      rcases List.mem_cons.mp member with eq | member
      · subst q; exact hz
      · exact ih h q member
    · exact False.elim (hz (by simpa only [hz, ↓reduceIte] using h))

theorem acceptance_rows (s : Schema row) (x : Checked (Input row))
    (accepted : error s x = 0) :
    ∀ r ∈ sequenceValues x.parts.2.parts.1,
      rowErrorModel s x.parts.1 r = 0 ∧ s.rowValid.model r = true := by
  have scan : firstErrorModel (rowErrorModel s) x.parts.1
      (sequenceValues x.parts.2.parts.1) = 0 := by
    unfold error at accepted
    split at accepted <;> try contradiction
    split at accepted <;> try contradiction
    dsimp only at accepted
    split at accepted
    · assumption
    · contradiction
  intro r member
  have h := firstError_zero (rowErrorModel s) x.parts.1 _ scan r member
  refine ⟨h, ?_⟩
  unfold rowErrorModel at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  assumption

theorem acceptance_participants (s : Schema row) (x : Checked (Input row))
    (accepted : error s x = 0) :
    s.physical.unique.model x.parts.2.parts.2 = true := by
  unfold error at accepted
  split at accepted
  · assumption
  · contradiction

theorem acceptance_immutable (s : Schema row) (x : Checked (Input row))
    (accepted : error s x = 0) (next previous : Checked row)
    (newMember : next ∈ sequenceValues x.parts.2.parts.1)
    (oldMember : previous ∈ sequenceValues x.parts.1)
    (same : s.physical.project.meaning next = s.physical.project.meaning previous) :
    s.ownerPreserved.model (.pair next previous) = true ∧
    s.tenantPreserved.model (.pair next previous) = true := by
  have h := (acceptance_rows s x accepted next newMember).1
  unfold rowErrorModel at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i owner
  split at h <;> try contradiction
  rename_i tenant
  constructor
  · have one := List.all_eq_true.mp owner previous oldMember
    simpa only [same, decide_true, Bool.not_true, Bool.false_or] using one
  · have one := List.all_eq_true.mp tenant previous oldMember
    simpa only [same, decide_true, Bool.not_true, Bool.false_or] using one

theorem rejected_atomic_state (s : Schema row)
    (world : World [.list row, .product (.list row) (.list row)] event)
    (rejected : error s (AtomicPreparation.input world) ≠ 0) :
    (AtomicPreparation.commit world
      ((client s).meaning (AtomicPreparation.input world)).parts.1).memory .zero =
      world.memory .zero := by
  rw [AtomicPreparation.commit_state, rejection_preserves_snapshot s _ rejected]
  rfl

/-- Exact P0 evaluation leaves the entire external world unchanged. Publication
    must be performed separately via AtomicPreparation's single packed slot,
    or the SQLite locking/atomic-commit adapter premise, never during validation. -/
theorem client_executes (s : Schema row) (x : Checked (Input row)) (world : World [] .unit) :
    evaluate ((client s).steps x + extraSteps) ((client s).cells x + extraCells)
      (client s).code (Environment.empty.cons x) world =
      .success (prepare s x) world extraSteps extraCells := by
  rw [← client_spec s x]
  exact ((client s).correct x world).execute

/-- Compiles an actual proposal and then validates its complete final state.
    The proposal never publishes; rejection returns the original snapshot. -/
def composeProposal (s : Schema row)
    (proposal : PureFunction a (Input row)) : PureFunction a (Output row) := proposal.compose (client s)
theorem composeProposal_spec (s : Schema row) (proposal : PureFunction a (Input row)) (x : Checked a) :
    (composeProposal s proposal).meaning x = prepare s (proposal.meaning x) := by
  simp only [composeProposal, PureFunction.compose_meaning, client_spec]

namespace Source
open RetentionData (Number Signed)
/-- Canonical scalar decoding of the two original constrained examples. Five
    payload slots are declaration-ordered; unused slots MUST be zero. Tag 0/1
    selects the first/second table; implicit IDs are not payload AccountIds. -/
abbrev Payload := Ty.product Signed (.product Signed (.product Signed (.product Signed Signed)))
abbrev Row := Ty.product .nat (.product Number Payload)
def tag : PureFunction Row .nat := fst _ _
def id : PureFunction Row Number := (snd _ _).compose (fst _ _)
def payload : PureFunction Row Payload := (snd _ _).compose (snd _ _)
def field : Fin 5 → PureFunction Row Signed
  | 0 => payload.compose (fst _ _)
  | 1 => payload.compose ((snd _ _).compose (fst _ _))
  | 2 => payload.compose ((snd _ _).compose ((snd _ _).compose (fst _ _)))
  | 3 => payload.compose ((snd _ _).compose ((snd _ _).compose ((snd _ _).compose (fst _ _))))
  | 4 => payload.compose ((snd _ _).compose ((snd _ _).compose ((snd _ _).compose (snd _ _))))
def table (n : Nat) : Check Row := Check.equal natEquality tag (constant (.nat n))
def nonnegativeId : PureFunction Number Signed := (right (ref .zero)).toFunction
def signedId : PureFunction Row Signed := id.compose nonnegativeId

def physical : Key Row :=
  ⟨.product .nat Number, Check.pairEquality natEquality BinaryNatural.equality,
    fork tag id, Check.yes Row⟩
def key (n : Nat) (projection : PureFunction Row ty) (equality : Equality ty) : Key Row :=
  ⟨ty, equality, projection, table n⟩
def scalarKey (n : Nat) (slot : Fin 5) : Key Row := key n (field slot) Check.signedEquality
def tupleKey (n : Nat) (a b : PureFunction Row Signed) : Key Row :=
  key n (fork a b) (Check.pairEquality Check.signedEquality Check.signedEquality)
def fieldBound (slot : Fin 5) (maximum : Nat) : Check Row := Check.pull (field slot) (Check.bounded maximum)
def zero (slot : Fin 5) : Check Row := Check.equal Check.signedEquality (field slot)
  (constant (.right BinaryNatural.zero))
def idValid : Check Row := Check.pull signedId (Check.bounded 9223372036854775807)
def sameField (slot : Fin 5) : Check (.product Row Row) := Check.equal Check.signedEquality
  ((fst _ _).compose (field slot)) ((snd _ _).compose (field slot))

/-- Exact examples/unique-swap.ral scalar rules. No NULL is legal in these
    declarations; nonnumeric/NULL ingress is rejected by the canonical decoder. -/
def swapRow : Check Row := Check.both idValid (Check.either
  (allChecks [table 0, fieldBound 0 3, Check.neg (zero 0), zero 1, zero 2, zero 3, zero 4])
  (allChecks [table 1, fieldBound 0 10, fieldBound 1 3, Check.neg (zero 1), zero 2, zero 3, zero 4]))
def itemValue : Key Row := scalarKey 0 0
def itemTuple : Key Row := tupleKey 0 signedId (field 0)
def linkTuple : Key Row := tupleKey 1 (field 0) (field 1)
def swapSchema : Schema Row where
  physical := physical
  rowValid := swapRow
  ownerPreserved := Check.yes _
  tenantPreserved := Check.yes _
  uniques := [itemValue, itemTuple]
  foreignKeys := [foreign linkTuple itemTuple rfl]

def protectedRow : Check Row := Check.both idValid (Check.either
  (allChecks [table 0, fieldBound 0 1000000, fieldBound 1 1000000,
    fieldBound 2 1000000, fieldBound 3 4102444800, fieldBound 4 1])
  (allChecks [table 1, fieldBound 0 1000000, fieldBound 1 1000000,
    fieldBound 2 1000000, fieldBound 3 1000000, zero 4]))
def accountUnique : Key Row := tupleKey 0 (field 1) (field 3)
def reservationUnique : Key Row := tupleKey 1 (field 0) (field 2)
def accountId : Key Row := key 0 signedId Check.signedEquality
def reservationAccount : Key Row := scalarKey 1 2
def protectedSchema : Schema Row where
  physical := physical
  rowValid := protectedRow
  ownerPreserved := sameField 0
  tenantPreserved := sameField 1
  uniques := [accountUnique, reservationUnique]
  foreignKeys := [foreign reservationAccount accountId rfl]

def swapClient := client swapSchema
def protectedClient := client protectedSchema

/-- examples/audited-inventory.ral adds a genuine declared row invariant.
    Its two operands are range-checked nonnegative before this signed-case
    eliminator is used; negative inputs fail the declared bounds, not clamping. -/
def magnitude : PureFunction Signed Number :=
  (cases (ref .zero) (ref .zero) (ref .zero)).toFunction
def inventoryConservation : Check Row :=
  Check.numberIs ((fork ((field 0).compose magnitude) ((field 1).compose magnitude)).compose
    BinaryNaturalAdd.addClient.val) 10
def inventoryRow : Check Row := allChecks [table 0, idValid, fieldBound 0 10,
  fieldBound 1 10, fieldBound 2 1000, zero 3, zero 4, inventoryConservation]
def inventorySchema : Schema Row where
  physical := physical
  rowValid := inventoryRow
  ownerPreserved := sameField 2
  tenantPreserved := Check.yes _
  uniques := []
  foreignKeys := []
def inventoryClient := client inventorySchema

/-- Source evolution is a rename-only scalar map: balance→available,
    expires_absolute→expires_at, hold_flag→legal_hold. Every scalar, owner,
    tenant, physical ID and declared tuple is preserved, including Reservations.
    Metadata/catalog/history/key and atomic schema publication are the separate
    EvolutionData engine's obligations; this is its concrete final-table check. -/
def migrationProposal : PureFunction (.list Row) (Input Row) :=
  fork (PureFunction.identity _) (fork (PureFunction.identity _) (constant (sequence [])))
def migrationClient := composeProposal protectedSchema migrationProposal

/-- Retention takes the actual selected IDs, e.g. DomainRetention.client's
    proposal. It computes remaining Accounts before checking every surviving
    FK; deleting a referenced Account fails instead of dropping Reservations. -/
abbrev RetentionInput := Ty.product (.list Row) (.list Number)
def keepAccount : Check (.product (.list Number) Row) :=
  let member := Check.pull (fork ((snd _ _).compose id) (fst _ _))
    (Check.anyWith (Check.equal BinaryNatural.equality (fst _ _) (snd _ _)))
  Check.neg (Check.both (Check.pull (snd _ _) (table 0)) member)
def retentionRemaining : PureFunction RetentionInput (.list Row) :=
  (fork (snd _ _) (fst _ _)).compose (RetentionData.filterWith keepAccount.code)
def retentionProposal : PureFunction RetentionInput (Input Row) :=
  fork (fst _ _) (fork retentionRemaining (constant (sequence [])))
def retentionClient := composeProposal protectedSchema retentionProposal

/-- Generic callback boundary for the transaction library: actual computed
    proposal, complete snapshot validation, Some only on acceptance. -/
def transactionBusiness (proposal : PureFunction (.product (.list Row) identity) (Input Row)) :
    PureFunction (.product (.list Row) identity) (.option (.list Row)) :=
  (proposal.compose swapClient).compose
    (choose (Check.equal natEquality (snd _ _) (constant (.nat 0))).code
      ((fst _ _).compose (right (ref .zero)).toFunction)
      (constant (.left Checked.unit)))


/-- The retention engine's actual signed clock, schema/history checks, sorted
    LIMIT 128 selection and row reread checks execute before the complete FK
    check. Adapter binds each entry to the same locked complete snapshot. -/
def retentionSchemaText : String :=
  "Accounts{owner_id:Int[0,1000000];tenant_id:Int[0,1000000];available:Int[0,1000000];expires_at:Int[0,4102444800];legal_hold:Bool;owned_by:owner_id;tenant_by:tenant_id;version:2;unique:(tenant_id,expires_at);retention:expires_at,legal_hold}"
def retentionPayload : PureFunction (RetentionData.Row Row) Row :=
  (snd _ _).compose ((snd _ _).compose (snd _ _))
def retentionValidity : Check (RetentionData.Row Row) := allChecks [
  Check.pull retentionPayload (Check.both (table 0) protectedRow),
  Check.equal BinaryNatural.equality (fst _ _) (retentionPayload.compose id),
  Check.equal Check.signedEquality
    (((snd _ _).compose (fst _ _)).compose nonnegativeId) (retentionPayload.compose (field 3)),
  Check.equal Check.signedEquality
    (((snd _ _).compose ((snd _ _).compose (fst _ _))).compose nonnegativeId)
    (retentionPayload.compose (field 4))]
def retentionPolicy : RetentionData.Policy Row where
  schema := sequence (retentionSchemaText.toList.map (fun c => Checked.nat c.toNat))
  valid := retentionValidity.model
  validate := retentionValidity.code
  correct := retentionValidity.correct
abbrev CheckedRetentionInput := Ty.product (.list Row) (RetentionData.Input Row)
def checkedRetentionClient : PureFunction CheckedRetentionInput (Output Row) :=
  (cases (call (DomainRetention.client (some retentionPolicy)) (second (ref .zero)))
    (pair (first (ref (.successor .zero))) (literal (.nat 8)))
    (call retentionClient
      (pair (first (ref (.successor .zero))) (first (ref .zero))))).toFunction

/-- Actual two-row plain_swap/orphan proposal. `others` is the complete locked
    remainder, including Links and nonparticipant Items; none are discarded. -/
abbrev SwapInput := Ty.product Row (.product Row (.list Row))
def leftRow : PureFunction SwapInput Row := fst _ _
def rightRow : PureFunction SwapInput Row := (snd _ _).compose (fst _ _)
def otherRows : PureFunction SwapInput (.list Row) := (snd _ _).compose (snd _ _)
def setFirst : PureFunction (.product Row Signed) Row :=
  fork ((fst _ _).compose tag)
    (fork ((fst _ _).compose id)
      (fork (snd _ _) ((fst _ _).compose (payload.compose (snd _ _)))))
def consRow : PureFunction (.product Row (.list Row)) (.list Row) :=
  (sequenceCons (first (ref .zero)) (second (ref .zero))).toFunction
def twoRows (a b : PureFunction input Row) (rest : PureFunction input (.list Row)) :
    PureFunction input (.list Row) := (fork a ((fork b rest).compose consRow)).compose consRow
def originalSwap : PureFunction SwapInput (.list Row) := twoRows leftRow rightRow otherRows
def plainProposal : PureFunction SwapInput (Input Row) :=
  fork originalSwap (fork
    (twoRows ((fork leftRow (rightRow.compose (field 0))).compose setFirst)
      ((fork rightRow (leftRow.compose (field 0))).compose setFirst) otherRows)
    (twoRows leftRow rightRow (constant (sequence []))))
def plainGuard : Check SwapInput := allChecks [
  Check.pull leftRow (table 0), Check.pull rightRow (table 0),
  Check.neg (Check.equal Check.signedEquality
    (leftRow.compose (field 0)) (rightRow.compose (field 0)))]
def plainSwapClient : PureFunction SwapInput (Output Row) :=
  let prepared := composeProposal swapSchema plainProposal
  let distinct := Check.pull (twoRows leftRow rightRow (constant (sequence []))) physical.unique
  choose distinct.code
    (choose plainGuard.code prepared (fork originalSwap (constant (.nat 8))))
    prepared

/-- Sequential /batch does not use simultaneous final-state UNIQUE. Its first
    patch must pass immediate UNIQUE even when the second would repair it.
    FK alone is deferred until the final snapshot. Any failure rolls back BOTH
    steps. The original operation parsing/authz/expect errors precede this API. -/
def immediateSchema : Schema Row := { swapSchema with foreignKeys := [] }
def firstStage : PureFunction (Input Row) (Input Row) :=
  fork beforeCode (fork afterCode (constant (sequence [])))
def lastStage : PureFunction (Input Row) (Input Row) :=
  fork afterCode (fork participantsCode (constant (sequence [])))
def sequentialTwo : PureFunction (Input Row) (Output Row) :=
  let firstResult := firstStage.compose (client immediateSchema)
  let lastResult := lastStage.compose swapClient
  let firstOK := Check.equal natEquality (firstResult.compose (snd _ _)) (constant (.nat 0))
  let lastOK := Check.equal natEquality (lastResult.compose (snd _ _)) (constant (.nat 0))
  choose firstOK.code
    (choose lastOK.code lastResult (fork beforeCode (lastResult.compose (snd _ _))))
    (fork beforeCode (firstResult.compose (snd _ _)))

/-- The existing evolution engine can use this concrete constraint dictionary
    after assembling target rows and the complete unchanged-table context.
    The mapping is the source's rename-only mapping, never a policy allow bit. -/
def evolutionRows : PureFunction
    (.product (.list Row) (.list (EvolutionData.Row Row))) (.list Row) :=
  (fork ((snd _ _).compose (map (snd _ _))) (fst _ _)).compose (append Row)
def evolutionConstraint : Check (.product (.list Row) (.list (EvolutionData.Row Row))) :=
  Check.both
    (Check.pull (snd _ _) (Check.every
      (Check.equal BinaryNatural.equality (fst _ _) ((snd _ _).compose id))))
    (Check.pull evolutionRows (allChecks [Check.every protectedRow, physical.unique,
      uniqueCheck protectedSchema, foreignCheck protectedSchema]))
/- Concrete two-table source migration. The entry boundary is immediately after
    evolution.rs creates BOTH phase-zero metadata rows in one transaction.
    These clients execute backfill, prune, refresh, cutover and completed status;
    they do not model that separate all-table bootstrap as a one-table insert. -/
namespace ProtectedEvolution
open EvolutionData (Metadata Identity Cursor)

def text (s : String) : Checked Identity := sequence (s.toList.map (fun c => Checked.nat c.toNat))
def frame (s : String) : List Nat := s.length :: s.toList.map Char.toNat
def object (kind name owner ddl : String) : List Nat :=
  frame kind ++ frame name ++ frame owner ++ frame ddl
def scalarSql (name : String) (maximum : Nat) : String :=
  ", \"" ++ name ++ "\" INTEGER NOT NULL CHECK (typeof(\"" ++ name ++
    "\") = 'integer' AND \"" ++ name ++ "\" >= 0 AND \"" ++ name ++
    "\" <= " ++ toString maximum ++ ")"
def accountsSql (old : Bool) : String :=
  "CREATE TABLE \"Accounts\" (\"id\" INTEGER PRIMARY KEY CHECK (\"id\" >= 0)" ++
    scalarSql "owner_id" 1000000 ++ scalarSql "tenant_id" 1000000 ++
    scalarSql (if old then "balance" else "available") 1000000 ++
    scalarSql (if old then "expires_absolute" else "expires_at") 4102444800 ++
    scalarSql (if old then "hold_flag" else "legal_hold") 1 ++ ")"
def reservationsSql : String :=
  "CREATE TABLE \"Reservations\" (\"id\" INTEGER PRIMARY KEY CHECK (\"id\" >= 0)" ++
    scalarSql "owner_id" 1000000 ++ scalarSql "tenant_id" 1000000 ++
    scalarSql "account_id" 1000000 ++ scalarSql "units" 1000000 ++
    ", FOREIGN KEY (\"account_id\") REFERENCES \"Accounts\" (\"id\") ON UPDATE NO ACTION ON DELETE NO ACTION)"
def operationsSql : String :=
  "CREATE TABLE \"ral_internal_operations\" (\"key\" TEXT PRIMARY KEY CHECK (typeof(\"key\") = 'text' AND length(CAST(\"key\" AS BLOB)) BETWEEN 1 AND 128), \"table_name\" TEXT NOT NULL CHECK (typeof(\"table_name\") = 'text'), \"row_id\" INTEGER NOT NULL CHECK (typeof(\"row_id\") = 'integer' AND \"row_id\" >= 0), \"transition_name\" TEXT NOT NULL CHECK (typeof(\"transition_name\") = 'text'), \"params\" BLOB NOT NULL CHECK (typeof(\"params\") = 'blob'), \"output\" TEXT NOT NULL CHECK (typeof(\"output\") = 'text')) WITHOUT ROWID"
def migrationsSql : String :=
  "CREATE TABLE \"ral_internal_migrations\" (\"table_name\" TEXT PRIMARY KEY, \"signature\" TEXT NOT NULL, \"phase\" INTEGER NOT NULL CHECK (\"phase\" IN (0, 1)), \"cursor\" INTEGER NOT NULL) WITHOUT ROWID"
def backfillSql : String :=
  "CREATE TABLE \"ral_internal_backfill\" (\"table_name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL, \"old\" BLOB NOT NULL, \"new\" BLOB NOT NULL, PRIMARY KEY (\"table_name\", \"id\")) WITHOUT ROWID"
def tombstonesSql : String :=
  "CREATE TABLE \"ral_internal_retained_ids\" (\"table_name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL, PRIMARY KEY (\"table_name\", \"id\")) WITHOUT ROWID"
def capabilitiesSql : String :=
  "CREATE TABLE \"ral_internal_capabilities\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"role\" INTEGER NOT NULL, \"resource\" TEXT NOT NULL, \"row_id\" INTEGER NOT NULL, \"action\" TEXT NOT NULL, \"expires\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL, \"parent\" BLOB, \"issuer\" BLOB, \"revoked\" INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID"
def challengesSql : String :=
  "CREATE TABLE \"ral_internal_challenges\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"expires\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL) WITHOUT ROWID"
def credentialsSql : String :=
  "CREATE TABLE \"ral_internal_credentials\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"role\" INTEGER NOT NULL, \"expires\" INTEGER NOT NULL, \"revoked\" INTEGER NOT NULL DEFAULT 0) WITHOUT ROWID"
def revocationsSql : String :=
  "CREATE TABLE \"ral_internal_revocations\" (\"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL DEFAULT 0, \"disabled\" INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (\"subject\", \"tenant\")) WITHOUT ROWID"
def sessionsSql : String :=
  "CREATE TABLE \"ral_internal_sessions\" (\"digest\" BLOB PRIMARY KEY, \"subject\" INTEGER NOT NULL, \"tenant\" INTEGER NOT NULL, \"role\" INTEGER NOT NULL, \"expires\" INTEGER NOT NULL, \"epoch\" INTEGER NOT NULL, \"revoked\" INTEGER NOT NULL DEFAULT 0, \"issuer\" BLOB) WITHOUT ROWID"
def snapshotsSql : String :=
  "CREATE TABLE \"ral_internal_snapshots\" (\"token\" TEXT PRIMARY KEY, \"query\" TEXT NOT NULL, \"authority\" TEXT NOT NULL, \"generation\" TEXT, \"rows\" TEXT NOT NULL, \"expires_at\" INTEGER NOT NULL) WITHOUT ROWID"

/-- Full ordered schema objects, including nonunique indexes, migration metadata,
    all five mandatory protected-application security tables and relational snapshots.
    Like evolution.rs/check_objects, the separately validated optional HISTORY
    object is accounted for by the history adapter, not this object vector.
    Reservations' DDL is unchanged; its last-table cutover advances version 1→2. -/
def schema (oldAccounts : Bool) : Checked Identity := sequence (((
  object "table" "Accounts" "Accounts" (accountsSql oldAccounts) ++
  object "table" "Reservations" "Reservations" reservationsSql ++
  object "index" "ral_index_Accounts_0" "Accounts"
    ("CREATE INDEX \"ral_index_Accounts_0\" ON \"Accounts\" (\"" ++
      (if oldAccounts then "balance" else "available") ++ "\")") ++
  object "table" "ral_internal_backfill" "ral_internal_backfill" backfillSql ++
  object "table" "ral_internal_capabilities" "ral_internal_capabilities" capabilitiesSql ++
  object "table" "ral_internal_challenges" "ral_internal_challenges" challengesSql ++
  object "table" "ral_internal_credentials" "ral_internal_credentials" credentialsSql ++
  object "table" "ral_internal_migrations" "ral_internal_migrations" migrationsSql ++
  object "table" "ral_internal_operations" "ral_internal_operations" operationsSql ++
  object "table" "ral_internal_retained_ids" "ral_internal_retained_ids" tombstonesSql ++
  object "table" "ral_internal_revocations" "ral_internal_revocations" revocationsSql ++
  object "table" "ral_internal_sessions" "ral_internal_sessions" sessionsSql ++
  object "table" "ral_internal_snapshots" "ral_internal_snapshots" snapshotsSql ++
  object "index" "ral_unique_Accounts_0" "Accounts"
    ("CREATE UNIQUE INDEX \"ral_unique_Accounts_0\" ON \"Accounts\" (\"tenant_id\", \"" ++
      (if oldAccounts then "expires_absolute" else "expires_at") ++ "\")") ++
  object "index" "ral_unique_Reservations_0" "Reservations"
    "CREATE UNIQUE INDEX \"ral_unique_Reservations_0\" ON \"Reservations\" (\"owner_id\", \"account_id\")"
  )).map Checked.nat)

def declaration (which : Nat) : String :=
  if which = 0 then
    "Accounts;previous_version=1;version=2;owner=owner_id:Int[0,1000000];tenant=tenant_id:Int[0,1000000];read_role=1;write_role=1;map=owner_id:owner_id,tenant_id:tenant_id,balance:available:Int[0,1000000],expires_absolute:expires_at:Int[0,4102444800],hold_flag:legal_hold:Bool;unique=tenant_id,expires_absolute:expires_at;index=balance:available;keyed=take(q:Int[0,1000000]){require balance/available>=q;set balance/available=balance/available-q};retention=expires_at,legal_hold"
  else
    "Reservations;previous_version=1;version=2;owner=owner_id:Int[0,1000000];tenant=tenant_id:Int[0,1000000];read_role=1;write_role=1;map=owner_id:owner_id,tenant_id:tenant_id,account_id:account_id:Int[0,1000000],units:units:Int[0,1000000];unique=owner_id,account_id;foreign=account_id:Accounts.id;keyed=[]"
def signature (which : Nat) : Checked Identity :=
  sequence ((frame (declaration which) ++
    frame (if which = 0 then accountsSql true else reservationsSql) ++
    frame (if which = 0 then accountsSql false else reservationsSql)).map Checked.nat)

private theorem cursorCases (c : Checked Cursor) :
    c = Checked.left Checked.unit ∨ ∃ n, c = Checked.right n := by
  obtain ⟨raw, typed⟩ := c
  cases typed with
  | left h => cases h; exact .inl rfl
  | right h => exact .inr ⟨⟨_, h⟩, rfl⟩
def cursorEquality : Equality Cursor where
  compare := (cases (first (ref .zero))
    (cases (second (ref (.successor .zero))) (literal (boolean true)) (literal (boolean false)))
    (cases (second (ref (.successor .zero))) (literal (boolean false))
      (call BinaryNatural.equality.compare (pair (ref (.successor .zero)) (ref .zero))))).toFunction
  correct x y := by
    rcases cursorCases x with hx | ⟨a, hx⟩ <;>
      rcases cursorCases y with hy | ⟨b, hy⟩ <;> subst x <;> subst y
    · rfl
    · rfl
    · rfl
    · dsimp only [Cursor, Ty.option]
      simp only [toFunction_meaning, cases_value, first_value, second_value, ref_value,
        Environment.cons, Checked.parts_pair, Checked.branch_right, call_value, pair_value]
      rw [BinaryNatural.equality.correct]
      have h : (Checked.right a : Checked Cursor) = Checked.right b ↔ a = b := by
        constructor
        · intro same; simpa only [Checked.branch_right, Sum.inr.injEq] using congrArg Checked.branch same
        · intro same; cases same; rfl
      simp only [h]
def metadataEquality : Equality Metadata :=
  Check.pairEquality BinaryNatural.equality (Check.pairEquality (sequenceEquality natEquality)
    (Check.pairEquality BinaryNatural.equality cursorEquality))
def rowEquality : Equality Row :=
  Check.pairEquality natEquality (Check.pairEquality BinaryNatural.equality
    (Check.pairEquality Check.signedEquality (Check.pairEquality Check.signedEquality
      (Check.pairEquality Check.signedEquality (Check.pairEquality Check.signedEquality Check.signedEquality)))))

/-- Complete immutable key/result encoding is retained, never replaced by a
    hash or reconstructed under the new JSON field names. Its decoded parameter
    vector must be bound to the exact stored parameter bytes by the adapter. -/
abbrev SavedKey := Ty.product Identity (.product Identity (.product (.list Signed) Identity))
def argumentsCode : PureFunction (.list Signed) .boolean :=
  (cases (unroll (ref .zero)) (literal (boolean false))
    (cases (unroll (second (ref .zero)))
      (call (RetentionRecords.boundCode 1000000) (first (ref (.successor .zero))))
      (literal (boolean false)))).toFunction
theorem argumentsCode_spec (xs : List (Checked Signed)) :
    argumentsCode.meaning (sequence xs) = boolean (match xs with
      | [q] => RetentionRecords.bounded 1000000 q | _ => false) := by
  cases xs with
  | nil => rfl
  | cons q tail =>
    cases tail with
    | nil => exact RetentionRecords.boundCode_spec 1000000 q
    | cons _ _ => rfl
def argumentsCheck : Check (.list Signed) where
  model x := match sequenceValues x with
    | [q] => RetentionRecords.bounded 1000000 q | _ => false
  code := argumentsCode
  correct x := by
    have h := argumentsCode_spec (sequenceValues x)
    simpa only [sequence_sequenceValues] using h
def savedKeyCheck : Check SavedKey := allChecks [
  Check.equal (sequenceEquality natEquality) (fst _ _) (constant (text "Accounts")),
  Check.equal (sequenceEquality natEquality) ((snd _ _).compose (fst _ _)) (constant (text "take")),
  Check.pull ((snd _ _).compose ((snd _ _).compose (fst _ _))) argumentsCheck]

/-- Raw context: other metadata, complete ordered metadata catalog, other-table
    staging, complete other-table rows, complete immutable operation records.
    Bound context prepends CURRENT metadata from the same outer input. -/
abbrev RawContext := Ty.product Metadata (.product (.list Metadata)
  (.product (.list (EvolutionData.Stage Row Row)) (.product (.list Row) (.list SavedKey))))
abbrev Context := Ty.product Metadata RawContext
abbrev RawInput := EvolutionData.Input Row Row RawContext
abbrev BoundInput := EvolutionData.Input Row Row Context
abbrev Result := EvolutionData.Result Row Row Context
def own : PureFunction Context Metadata := fst _ _
def other : PureFunction Context Metadata := (snd _ _).compose (fst _ _)
def catalog : PureFunction Context (.list Metadata) := (snd _ _).compose ((snd _ _).compose (fst _ _))
def otherStages : PureFunction Context (.list (EvolutionData.Stage Row Row)) :=
  (snd _ _).compose ((snd _ _).compose ((snd _ _).compose (fst _ _)))
def otherRows : PureFunction Context (.list Row) :=
  (snd _ _).compose ((snd _ _).compose ((snd _ _).compose ((snd _ _).compose (fst _ _))))
def savedKeys : PureFunction Context (.list SavedKey) :=
  (snd _ _).compose ((snd _ _).compose ((snd _ _).compose ((snd _ _).compose (snd _ _))))
def initialMetadata (which : Nat) : Checked Metadata :=
  EvolutionData.makeMetadata (signature which) BinaryNatural.zero (.left .unit)
def metaSignature : PureFunction Metadata Identity := (snd _ _).compose (fst _ _)
def metaPhase : PureFunction Metadata Number := (snd _ _).compose ((snd _ _).compose (fst _ _))
def metadataPair (a b : PureFunction Context Metadata) : PureFunction Context (.list Metadata) :=
  (sequenceCons (call a (ref .zero))
    (sequenceCons (call b (ref .zero)) (literal (sequence [])))).toFunction
def emptyCheck (item : Ty) : Check (.list item) where
  model x := (sequenceValues x).isEmpty
  code := (cases (unroll (ref .zero)) (literal (boolean true)) (literal (boolean false))).toFunction
  correct x := by
    rw [← sequence_sequenceValues x]
    cases sequenceValues x <;> rfl
def catalogCheck (which : Nat) : Check Context := allChecks [
  Check.numberIs (own.compose (fst _ _)) 1,
  Check.equal (sequenceEquality metadataEquality) catalog
    (if which = 0 then metadataPair own other else metadataPair other own),
  (if which = 0 then
    Check.equal metadataEquality other (constant (initialMetadata 1))
  else allChecks [
    Check.numberIs (other.compose (fst _ _)) 1,
    Check.equal (sequenceEquality natEquality) (other.compose metaSignature) (constant (signature 0)),
    Check.numberIs (other.compose metaPhase) 1]),
  Check.pull otherStages (emptyCheck _),
  Check.pull otherRows (Check.every (table (if which = 0 then 1 else 0)))]
def keysCheck : Check Context := Check.pull savedKeys (Check.every savedKeyCheck)
def declaredRow (which : Nat) : Check Row := Check.both (table which) protectedRow
def constraintsCheck : Check (.product Context (.list (EvolutionData.Row Row))) :=
  Check.pull (fork ((fst _ _).compose otherRows) (snd _ _)) evolutionConstraint

def policy (which : Nat) : EvolutionData.Policy Row Row Context where
  signature := signature which
  initialSchema := schema (which == 0)
  activeSchema := schema (which == 0)
  cutoverSchema := schema false
  finishedSchema := schema false
  previousVersion := BinaryNatural.encode 1
  targetVersion := BinaryNatural.encode 2
  lastTable := which != 0
  oldEquality := rowEquality
  newEquality := rowEquality
  convert r := r
  mapper := PureFunction.identity _
  mapper_correct _ := rfl
  sourceOK := (declaredRow which).model
  sourceCheck := (declaredRow which).code
  source_correct := (declaredRow which).correct
  targetOK := (declaredRow which).model
  targetCheck := (declaredRow which).code
  target_correct := (declaredRow which).correct
  keysOK := keysCheck.model
  keysCheck := keysCheck.code
  keys_correct := keysCheck.correct
  catalogOK := (catalogCheck which).model
  catalogCheck := (catalogCheck which).code
  catalog_correct := (catalogCheck which).correct
  constraints ctx rows := constraintsCheck.model (.pair ctx (sequence rows))
  constraintCheck := constraintsCheck.code
  constraint_correct ctx rows := constraintsCheck.correct (.pair ctx (sequence rows))

def inputMetadata : PureFunction RawInput Metadata :=
  (first (second (second (ref .zero)))).toFunction
def inputContext : PureFunction RawInput RawContext :=
  (first (second (second (second (second (ref .zero)))))).toFunction
def inputRows : PureFunction RawInput
    (.product (.list (EvolutionData.Row Row)) (.list (EvolutionData.Stage Row Row))) :=
  (first (second (second (second (ref .zero))))).toFunction
def inputBox : PureFunction RawInput EvolutionData.Outbox :=
  (second (second (second (second (second (ref .zero)))))).toFunction
def bindContext : PureFunction RawInput BoundInput :=
  fork (fst _ _) (fork ((snd _ _).compose (fst _ _))
    (fork inputMetadata (fork inputRows (fork (fork inputMetadata inputContext) inputBox))))
theorem bound_metadata (x : Checked RawInput) :
    (EvolutionData.durable (bindContext.meaning x)).parts.1 = EvolutionData.metadata x := rfl
def boxAbsent : Check RawInput := Check.equal
  (Check.pairEquality BinaryNatural.equality (sequenceEquality (sequenceEquality natEquality)))
  inputBox (constant (.pair BinaryNatural.zero (sequence [])))
def engine (which : Nat) : PureFunction RawInput Result :=
  checkedChoose boxAbsent (bindContext.compose (DomainEvolution.client (policy which)))
    (constant (.left (.nat 10)))
theorem engine_spec (which : Nat) (x : Checked RawInput) :
    (engine which).meaning x =
      if boxAbsent.model x then EvolutionData.prepare (policy which) (bindContext.meaning x)
      else .left (.nat 10) := by
  simp only [engine, checkedChoose_spec, PureFunction.compose_meaning,
    DomainEvolution.client_spec, constant_spec]
def accountsClient : PureFunction RawInput Result := engine 0
def reservationsClient : PureFunction RawInput Result := engine 1

/-- A rejected engine proposal cannot publish any row, schema, catalog, key,
    staging or history mutation: the whole input world remains unchanged. -/
theorem engine_executes (which : Nat) (x : Checked RawInput) (world : World [] .unit) :
    evaluate ((engine which).steps x + extraSteps) ((engine which).cells x + extraCells)
      (engine which).code (Environment.empty.cons x) world =
      .success ((engine which).meaning x) world extraSteps extraCells :=
  ((engine which).correct x world).execute

end ProtectedEvolution

end Source
end Ral.DomainTableConstraint
