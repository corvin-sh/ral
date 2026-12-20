import Ral.DomainTableConstraint
import Ral.SourceTransaction

/- Complete-table validation is the fresh business continuation, not a check of
   intermediate swap rows. SourceTransaction's pure reject-only continuation is
   used to route current authority, generation, namespaces and historical replay
   without publishing anything. Only its shape-valid business rejection reaches
   the real proposal. The proposal and ordered validator execute once; the
   existing guardedFinish then performs the late outbox check and builds the
   whole packet. Constraint diagnostics are absent on authorization/history paths.
   SQL snapshot completeness, locking, canonical decoding, authenticated current
   facts, and durable atomic commit remain adapter premises. -/
namespace Ral.TableTransaction
open PureTerm Library SnapshotData TableConstraintData
open TransactionData (select select_spec optionValue optionValue_optional)
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local simp] Checked.parts_pair Checked.branch_left Checked.branch_right

abbrev Rows (row : Ty) := Ty.list row
abbrev Argument (row : Ty) := Ty.product (Rows row) SourceTransaction.Identity
abbrev Candidate (row : Ty) := Ty.product (Rows row) (Rows row)
abbrev Proposal (row : Ty) := PureFunction (Argument row) (.option (Candidate row))
/-- None: business validation was not reached (including its source guard).
    Some n: the actual complete-table validator returned n, including zero. -/
abbrev Result (row : Ty) := Ty.product (SourceTransaction.Result (Rows row)) (.option .nat)
abbrev Output (row : Ty) := Ty.product (SourceTransaction.State (Rows row)) (Result row)
abbrev Input (row : Ty) := SourceTransaction.Input (Rows row)

@[simp] private theorem checkedNat_zero (n : Nat) :
    (Checked.nat n = Checked.nat 0) ↔ n = 0 :=
  ⟨fun h => congrArg Checked.asNat h, fun h => congrArg Checked.nat h⟩

private def checkedChoose (p : Check a) (yes no : PureFunction a b) : PureFunction a b :=
  choose p.code yes no

private theorem checkedChoose_spec (p : Check a) (yes no : PureFunction a b) (x : Checked a) :
    (checkedChoose p yes no).meaning x = if p.model x then yes.meaning x else no.meaning x := by
  rw [checkedChoose, choose_spec, p.correct, DomainAuthority.truth_boolean]

def validationInput (a : Checked (Argument row)) (c : Checked (Candidate row)) :
    Checked (TableConstraintData.Input row) := .pair a.parts.1 c

def validateCandidate (s : Schema row) :
    PureFunction (.product (Argument row) (Candidate row)) (TableConstraintData.Output row) :=
  (pair (first (first (ref .zero))) (second (ref .zero))).toFunction.compose
    (DomainTableConstraint.client s)

theorem validateCandidate_spec (s : Schema row) (a : Checked (Argument row))
    (c : Checked (Candidate row)) :
    (validateCandidate s).meaning (.pair a c) = DomainTableConstraint.prepare s (validationInput a c) := by
  simp only [validateCandidate, PureFunction.compose_meaning, toFunction_meaning,
    pair_value, first_value, second_value, ref_value, Environment.cons,
    Checked.parts_pair, DomainTableConstraint.client_spec, validationInput]

def validatedOption : PureFunction (TableConstraintData.Output row) (.option (Rows row)) :=
  checkedChoose (Check.equal natEquality (snd _ _) (constant (.nat 0)))
    ((fst _ _).compose (right (ref .zero)).toFunction) (constant (.left .unit))

theorem validatedOption_spec (s : Schema row) (a : Checked (Argument row))
    (c : Checked (Candidate row)) :
    validatedOption.meaning (DomainTableConstraint.prepare s (validationInput a c)) =
      Library.optional (if DomainTableConstraint.error s (validationInput a c) = 0
        then some c.parts.1 else none) := by
  rw [validatedOption, checkedChoose_spec]
  simp only [Check.equal, DomainTableConstraint.prepare, snd_spec, constant_spec,
    Checked.parts_pair, checkedNat_zero, decide_eq_true_eq]
  by_cases h : DomainTableConstraint.error s (validationInput a c) = 0 <;>
    simp only [h, ↓reduceIte, PureFunction.compose_meaning, fst_spec, constant_spec,
      toFunction_meaning, right_value, ref_value, Environment.cons, Library.optional] <;> rfl

def business (s : Schema row) (proposal : Proposal row) : SourceTransaction.Business (Rows row) :=
  select proposal (constant (.left .unit)) ((validateCandidate s).compose validatedOption)

def businessModel (s : Schema row) (proposal : Proposal row) (a : Checked (Argument row)) :
    Option (Checked (Rows row)) :=
  match optionValue (proposal.meaning a) with
  | none => none
  | some c => if DomainTableConstraint.error s (validationInput a c) = 0 then some c.parts.1 else none

theorem business_spec (s : Schema row) (proposal : Proposal row) (a : Checked (Argument row)) :
    (business s proposal).meaning a = Library.optional (businessModel s proposal a) := by
  rw [business, select_spec]
  cases h : optionValue (proposal.meaning a) <;>
    simp only [businessModel, h, constant_spec, PureFunction.compose_meaning,
      validateCandidate_spec, validatedOption_spec, Library.optional]

def liftOutput : PureFunction (SourceTransaction.Output (Rows row)) (Output row) :=
  (pair (first (ref .zero)) (pair (second (ref .zero)) (literal (.left .unit)))).toFunction

def lift (o : Checked (SourceTransaction.Output (Rows row))) : Checked (Output row) :=
  .pair o.parts.1 (.pair o.parts.2 (.left .unit))

theorem liftOutput_spec (o : Checked (SourceTransaction.Output (Rows row))) :
    liftOutput.meaning o = lift o := rfl

def withDiagnostic : PureFunction (.product .nat (SourceTransaction.Output (Rows row))) (Output row) :=
  (pair (first (second (ref .zero)))
    (pair (second (second (ref .zero))) (right (first (ref .zero))))).toFunction

theorem withDiagnostic_spec (n : Checked .nat) (o : Checked (SourceTransaction.Output (Rows row))) :
    withDiagnostic.meaning (.pair n o) = .pair o.parts.1 (.pair o.parts.2 (.right n)) := rfl

def argument : PureFunction (Input row) (Argument row) :=
  (pair (SourceTransaction.stateT (first (ref .zero)))
    (SourceTransaction.identityT (second (ref .zero)))).toFunction

def argumentValue (x : Checked (Input row)) : Checked (Argument row) :=
  .pair (SourceTransaction.businessState x.parts.1) (SourceTransaction.identity x.parts.2)

theorem argument_spec (x : Checked (Input row)) : argument.meaning x = argumentValue x := rfl

theorem businessStep_spec (s : Schema row) (p : Proposal row) (x : Checked (Input row)) :
    SourceTransaction.businessStep (business s p) x = businessModel s p (argumentValue x) := by
  unfold SourceTransaction.businessStep
  rw [business_spec, optionValue_optional]
  rfl

/-- A single bound validator result feeds either whole-packet refusal or the
    existing outbox/receipt/audit finish. It is never run after late outbox. -/
def finishValidation (declaration : SourceTransaction.Declaration) :
    PureFunction (.product (Input row) (TableConstraintData.Output row)) (Output row) :=
  let errorCode := (snd _ _).compose (snd _ _)
  let deniedOutput := (fst _ _).compose (SourceTransaction.refusal SourceTransaction.rejected)
  let acceptedOutput := (fork (fst _ _) ((snd _ _).compose (fst _ _))).compose
    (SourceTransaction.guardedFinish declaration)
  (fork errorCode (checkedChoose (Check.equal natEquality errorCode (constant (.nat 0)))
    acceptedOutput deniedOutput)).compose withDiagnostic

theorem finishValidation_spec (d : SourceTransaction.Declaration) (x : Checked (Input row))
    (rows : Checked (Rows row)) (n : Nat) :
    (finishValidation d).meaning (.pair x (.pair rows (.nat n))) =
      let o := if n = 0 then (SourceTransaction.guardedFinish d).meaning (.pair x rows)
        else .pair x.parts.1 SourceTransaction.rejected
      .pair o.parts.1 (.pair o.parts.2 (.right (.nat n))) := by
  simp only [finishValidation, PureFunction.compose_meaning, fork_spec, checkedChoose_spec,
    Check.equal, snd_spec, fst_spec, constant_spec, Checked.parts_pair,
    checkedNat_zero, decide_eq_true_eq, SourceTransaction.refusal,
    toFunction_meaning, pair_value, first_value, ref_value, literal_value, Environment.cons,
    withDiagnostic_spec]

def fresh (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration) :
    PureFunction (Input row) (Output row) :=
  select (argument.compose proposal)
    ((SourceTransaction.refusal SourceTransaction.rejected).compose liftOutput)
    ((fork (fst _ _) ((fork ((fst _ _).compose argument) (snd _ _)).compose (validateCandidate s))).compose
      (finishValidation declaration))

def freshModel (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration)
    (x : Checked (Input row)) : Checked (Output row) :=
  match optionValue (proposal.meaning (argumentValue x)) with
  | none => lift (.pair x.parts.1 SourceTransaction.rejected)
  | some c =>
    let n := DomainTableConstraint.error s (validationInput (argumentValue x) c)
    let output : Checked (SourceTransaction.Output (Rows row)) := if n = 0 then
      match SourceTransaction.lookupOptional (SourceTransaction.outbox x.parts.1)
        (SourceTransaction.outboxId x.parts.2) with
      | none => .pair (SourceTransaction.commit declaration x.parts.1 x.parts.2 c.parts.1)
          (SourceTransaction.fresh c.parts.1)
      | some _ => .pair x.parts.1 SourceTransaction.eventConflict
    else .pair x.parts.1 SourceTransaction.rejected
    .pair output.parts.1 (.pair output.parts.2 (.right (.nat n)))

theorem fresh_spec (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration)
    (x : Checked (Input row)) : (fresh s proposal declaration).meaning x = freshModel s proposal declaration x := by
  rw [fresh, select_spec]
  simp only [PureFunction.compose_meaning, argument_spec]
  cases found : optionValue (proposal.meaning (argumentValue x)) with
  | none => simp only [freshModel, found, PureFunction.compose_meaning, SourceTransaction.refusal,
      toFunction_meaning, pair_value, first_value, literal_value, ref_value, Environment.cons, liftOutput_spec]
  | some c =>
    simp only [freshModel, found, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
      Checked.parts_pair, argument_spec, validateCandidate_spec, DomainTableConstraint.prepare,
      finishValidation_spec]
    by_cases h : DomainTableConstraint.error s (validationInput (argumentValue x) c) = 0 <;>
      simp only [h, ↓reduceIte, Checked.parts_pair, SourceTransaction.guardedFinish_spec] <;>
      simp only [validationInput, Checked.parts_pair] <;>
      cases SourceTransaction.lookupOptional (SourceTransaction.outbox x.parts.1)
        (SourceTransaction.outboxId x.parts.2) <;> rfl

/-- Classifies a constructor, not a caller-supplied business-reached flag. -/
def isRejected : PureFunction (SourceTransaction.Result state) .boolean :=
  (cases (ref .zero)
    (cases (ref .zero) (literal (boolean false))
      (cases (ref .zero)
        (cases (ref .zero) (literal (boolean false)) (literal (boolean true)))
        (literal (boolean false)))) (literal (boolean false))).toFunction

def rejectedResult (r : Checked (SourceTransaction.Result state)) : Bool :=
  match r.branch with
  | .inr _ => false
  | .inl r => match r.branch with
    | .inl _ => false
    | .inr r => match r.branch with
      | .inr _ => false
      | .inl r => match r.branch with | .inl _ => false | .inr _ => true

theorem isRejected_spec (r : Checked (SourceTransaction.Result state)) :
    isRejected.meaning r = boolean (rejectedResult r) := by
  rcases Domain.FiniteHistoryCore.sum_cases r with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases Domain.FiniteHistoryCore.sum_cases r with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rfl
    · rcases Domain.FiniteHistoryCore.sum_cases r with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rcases Domain.FiniteHistoryCore.sum_cases r with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> rfl
      · rfl
  · rfl

/-- Reject-only continuation is a routing sentinel, not the real business code.
    Shape-valid rejected is precisely the path past all current/history checks. -/
def probe (declaration : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) :
    PureFunction (Input row) (SourceTransaction.Output (Rows row)) :=
  SourceTransaction.client declaration policy (constant (.left .unit))

private def routeUsing (guard : Check (.product a b)) (selected : PureFunction a result)
    (fallback : PureFunction b result) : PureFunction (.product a b) result :=
  checkedChoose guard ((fst _ _).compose selected) ((snd _ _).compose fallback)

private theorem routeUsing_model (guard : Check (.product a b)) (selected : PureFunction a result)
    (fallback : PureFunction b result) (selectedModel : Checked a → Checked result)
    (fallbackModel : Checked b → Checked result)
    (selectedCorrect : ∀ x, selected.meaning x = selectedModel x)
    (fallbackCorrect : ∀ x, fallback.meaning x = fallbackModel x)
    (x : Checked a) (y : Checked b) :
    (routeUsing guard selected fallback).meaning (.pair x y) =
      if guard.model (.pair x y) then selectedModel x else fallbackModel y := by
  simp only [routeUsing, checkedChoose_spec, PureFunction.compose_meaning, fst_spec,
    snd_spec, Checked.parts_pair, selectedCorrect, fallbackCorrect]

private def routeGuard (d : SourceTransaction.Declaration) :
    Check (.product (Input row) (SourceTransaction.Output (Rows row))) where
  model v := SourceTransaction.shapeValid d v.parts.1 && rejectedResult v.parts.2.parts.2
  code := conjunction ((fst _ _).compose (SourceTransaction.shape d))
    ((snd _ _).compose ((snd _ _).compose isRejected))
  correct v := by
    simp only [conjunction_spec, PureFunction.compose_meaning, fst_spec, snd_spec,
      SourceTransaction.shape_spec, isRejected_spec, DomainAuthority.truth_boolean]

def route (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration) :
    PureFunction (.product (Input row) (SourceTransaction.Output (Rows row))) (Output row) :=
  routeUsing (routeGuard declaration) (fresh s proposal declaration) liftOutput

def implementation (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) : PureFunction (Input row) (Output row) :=
  (fork (PureFunction.identity _) (probe declaration policy)).compose (route s proposal declaration)

def routeModel (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration)
    (x : Checked (Input row)) (o : Checked (SourceTransaction.Output (Rows row))) : Checked (Output row) :=
  if SourceTransaction.shapeValid declaration x && rejectedResult o.parts.2 then
    freshModel s proposal declaration x else lift o

theorem route_spec (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (x : Checked (Input row)) (o : Checked (SourceTransaction.Output (Rows row))) :
    (route s p d).meaning (.pair x o) = routeModel s p d x o :=
  routeUsing_model (routeGuard d) (fresh s p d) liftOutput (freshModel s p d) lift
    (fresh_spec s p d) liftOutput_spec x o

def model (s : Schema row) (proposal : Proposal row) (declaration : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) (x : Checked (Input row)) : Checked (Output row) :=
  routeModel s proposal declaration x
    (SourceTransaction.model declaration policy (constant (.left .unit)) x)

theorem implementation_spec (s : Schema row) (proposal : Proposal row)
    (declaration : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) (x : Checked (Input row)) :
    (implementation s proposal declaration policy).meaning x = model s proposal declaration policy x := by
  rw [implementation, PureFunction.compose_meaning, fork_spec, identity_spec, route_spec]
  simp only [probe, SourceTransaction.client_spec, model]

def definition (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) :
    Module.Definition (PureFunction (Input row) (Output row)) :=
  ⟨⟨"table.transaction.complete-packet", 1⟩, implementation s p d policy⟩
def specification (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) :
    Module.Specification (PureFunction (Input row) (Output row)) :=
  ⟨⟨"table.transaction.complete-packet", 1⟩, fun f => ∀ x, f.meaning x = model s p d policy x⟩
theorem certificate (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) :
    Module.Certificate True (specification s p d policy) (definition s p d policy) :=
  ⟨fun _ => implementation_spec s p d policy⟩
def client (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) :=
  (Module.importDefinition (definition s p d policy) (specification s p d policy)
    (certificate s p d policy) True.intro).val

theorem client_spec (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) (x : Checked (Input row)) :
    (client s p d policy).meaning x = model s p d policy x :=
  Module.import_sound (definition s p d policy) (specification s p d policy)
    (certificate s p d policy) True.intro x

/-- Erasing the additional diagnostic recovers the original source transaction
    ABI, including all historical receipts and late event-conflict behavior. -/
def erase (o : Checked (Output row)) : Checked (SourceTransaction.Output (Rows row)) :=
  .pair o.parts.1 o.parts.2.parts.1

theorem erase_fresh (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration) (x : Checked (Input row)) :
    erase (freshModel s p d x) = SourceTransaction.businessModel d (business s p) x := by
  rw [SourceTransaction.businessModel, businessStep_spec]
  unfold freshModel businessModel
  cases found : optionValue (p.meaning (argumentValue x)) with
  | none => rfl
  | some c =>
    by_cases good : DomainTableConstraint.error s (validationInput (argumentValue x) c) = 0
    · simp only [good, ↓reduceIte]
      cases SourceTransaction.lookupOptional (SourceTransaction.outbox x.parts.1)
        (SourceTransaction.outboxId x.parts.2) <;> rfl
    · simp only [good, ↓reduceIte, erase, Checked.parts_pair]

theorem route_history (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (register mismatch : Bool) (x : Checked (Input row)) (receipt : Checked (SourceTransaction.Receipt (Rows row))) :
    routeModel s p d x (SourceTransaction.historical register x receipt mismatch) =
      lift (SourceTransaction.historical register x receipt mismatch) := by
  unfold SourceTransaction.historical
  split
  · simp [routeModel, SourceTransaction.replay, rejectedResult]
  · cases mismatch <;>
      simp [routeModel, SourceTransaction.eventConflict, SourceTransaction.conflict, rejectedResult]

private theorem probeFresh_spec (d : SourceTransaction.Declaration) (x : Checked (Input row)) :
    SourceTransaction.freshModel d (constant (.left .unit)) x =
      .pair x.parts.1 SourceTransaction.rejected := rfl

theorem erase_route_fresh (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (x : Checked (Input row)) (valid : SourceTransaction.shapeValid d x = true) :
    erase (routeModel s p d x (SourceTransaction.freshModel d (constant (.left .unit)) x)) =
      SourceTransaction.freshModel d (business s p) x := by
  rw [probeFresh_spec]
  simp only [routeModel, valid, SourceTransaction.rejected, rejectedResult, Checked.parts_pair,
    Checked.branch_left, Checked.branch_right, Bool.true_and, ↓reduceIte]
  exact erase_fresh s p d x

theorem erase_model (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) (x : Checked (Input row)) :
    erase (model s p d policy x) = SourceTransaction.model d policy (business s p) x := by
  by_cases valid : SourceTransaction.shapeValid d x = true
  · by_cases allowed : SourceTransaction.authorized x = true
    · by_cases current : SourceTransaction.currentGeneration x = true
      · simp only [model, SourceTransaction.model, valid, allowed, current, ↓reduceIte]
        cases policy <;> simp only [SourceTransaction.coreModel, SourceTransaction.dispatchModel,
          SourceTransaction.namespaceModel, SourceTransaction.table, SourceTransaction.tableKey]
        all_goals
          cases keyed : SourceTransaction.lookupOptional (SourceTransaction.keyed x.parts.1)
            (SourceTransaction.key x.parts.2)
        all_goals
          cases inbox : SourceTransaction.lookupOptional (SourceTransaction.inbox x.parts.1)
            (SourceTransaction.event x.parts.2)
        all_goals
          cases ordinary : SourceTransaction.lookupOptional (SourceTransaction.ordinary x.parts.1)
            (SourceTransaction.key x.parts.2)
        all_goals
          simp only [keyed, inbox, ordinary, route_history] <;>
          first
          | exact erase_route_fresh s p d x valid
          | simpa only [erase, lift, Checked.parts_pair, pair_eta]
          | simp [routeModel, valid, SourceTransaction.conflict, rejectedResult, erase, lift, pair_eta]
      · simp [model, SourceTransaction.model, valid, allowed, current, routeModel,
          SourceTransaction.stale, rejectedResult, erase, lift, pair_eta]
    · simp [model, SourceTransaction.model, valid, allowed, routeModel,
        SourceTransaction.denied, rejectedResult, erase, lift, pair_eta]
  · simp [model, SourceTransaction.model, valid, routeModel, erase, lift, pair_eta]

theorem composition (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) (x : Checked (Input row)) :
    erase ((client s p d policy).meaning x) = SourceTransaction.model d policy (business s p) x := by
  rw [client_spec, erase_model]

/-- The entire old packet survives every actual computed constraint refusal:
    ordinary keys, business rows, keyed receipts, inbox, outbox and audits. -/
theorem constraint_refusal (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (x : Checked (Input row)) (c : Checked (Candidate row))
    (proposed : optionValue (p.meaning (argumentValue x)) = some c)
    (bad : DomainTableConstraint.error s (validationInput (argumentValue x) c) ≠ 0) :
    freshModel s p d x = .pair x.parts.1 (.pair SourceTransaction.rejected
      (.right (.nat (DomainTableConstraint.error s (validationInput (argumentValue x) c))))) := by
  simp only [freshModel, proposed, bad, ↓reduceIte, Checked.parts_pair]

theorem validated_constraints (s : Schema row) (a : Checked (Argument row)) (c : Checked (Candidate row))
    (accepted : DomainTableConstraint.error s (validationInput a c) = 0) :
    s.physical.unique.model c.parts.2 = true ∧ s.physical.unique.model c.parts.1 = true ∧
      (DomainTableConstraint.uniqueCheck s).model c.parts.1 = true ∧
      (DomainTableConstraint.foreignCheck s).model c.parts.1 = true := by
  have participants := DomainTableConstraint.acceptance_participants s (validationInput a c) accepted
  have constraints := DomainTableConstraint.acceptance_constraints s (validationInput a c) accepted
  simpa only [validationInput, Checked.parts_pair] using And.intro participants constraints

def businessReached (d : SourceTransaction.Declaration) (policy : DomainTransaction.Policy)
    (x : Checked (Input row)) : Bool :=
  SourceTransaction.shapeValid d x &&
    rejectedResult (SourceTransaction.model d policy (constant (.left .unit)) x).parts.2

theorem no_diagnostic_before_business (s : Schema row) (p : Proposal row)
    (d : SourceTransaction.Declaration) (policy : DomainTransaction.Policy) (x : Checked (Input row))
    (notReached : businessReached d policy x = false) :
    ((client s p d policy).meaning x).parts.2.parts.2 = .left .unit := by
  rw [client_spec]
  unfold businessReached at notReached
  simp only [model, routeModel, notReached, Bool.false_eq_true,
    ↓reduceIte, lift, Checked.parts_pair]

theorem client_constraint_refusal (s : Schema row) (p : Proposal row) (d : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) (x : Checked (Input row)) (c : Checked (Candidate row))
    (reached : businessReached d policy x = true)
    (proposed : optionValue (p.meaning (argumentValue x)) = some c)
    (bad : DomainTableConstraint.error s (validationInput (argumentValue x) c) ≠ 0) :
    (client s p d policy).meaning x = .pair x.parts.1 (.pair SourceTransaction.rejected
      (.right (.nat (DomainTableConstraint.error s (validationInput (argumentValue x) c))))) := by
  rw [client_spec]
  unfold businessReached at reached
  simp only [model, routeModel, reached, ↓reduceIte]
  exact constraint_refusal s p d x c proposed bad

theorem validated_rows (s : Schema row) (a : Checked (Argument row)) (c : Checked (Candidate row))
    (accepted : DomainTableConstraint.error s (validationInput a c) = 0) :
    ∀ r ∈ sequenceValues c.parts.1,
      DomainTableConstraint.rowErrorModel s a.parts.1 r = 0 ∧ s.rowValid.model r = true :=
  DomainTableConstraint.acceptance_rows s _ accepted

theorem validated_immutable (s : Schema row) (a : Checked (Argument row)) (c : Checked (Candidate row))
    (accepted : DomainTableConstraint.error s (validationInput a c) = 0)
    (next previous : Checked row) (newMember : next ∈ sequenceValues c.parts.1)
    (oldMember : previous ∈ sequenceValues a.parts.1)
    (same : s.physical.project.meaning next = s.physical.project.meaning previous) :
    s.ownerPreserved.model (.pair next previous) = true ∧ s.tenantPreserved.model (.pair next previous) = true :=
  DomainTableConstraint.acceptance_immutable s _ accepted next previous newMember oldMember same

/-- Static effect-check evidence is computed from the actual code by the runner,
    never supplied as a request flag. Publication uses one packed store slot. -/
def publication (f : PureFunction (Input row) (Output row))
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile f.code) = true) :
    Term [SourceTransaction.State (Rows row), SourceTransaction.Request] eventTy [] (Result row) :=
  AtomicPreparation.code f silent

theorem publication_executes (f : PureFunction (Input row) (Output row))
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile f.code) = true)
    (world : World [SourceTransaction.State (Rows row), SourceTransaction.Request] eventTy) (steps cells : Nat) :
    evaluate (f.steps (AtomicPreparation.input world) + 19 + steps)
      (f.cells (AtomicPreparation.input world) + 14 + cells) (publication f silent) Environment.empty world =
      .success (f.meaning (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world (f.meaning (AtomicPreparation.input world)).parts.1) steps cells :=
  AtomicPreparation.executes f silent world steps cells

theorem publication_before_put (f : PureFunction (Input row) (Output row))
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile f.code) = true)
    (world : World [SourceTransaction.State (Rows row), SourceTransaction.Request] eventTy) :
    evaluate (f.steps (AtomicPreparation.input world) + 14)
      (f.cells (AtomicPreparation.input world) + 14) (publication f silent) Environment.empty world =
      .resource .steps world 0 4 :=
  AtomicPreparation.before_put_exhaustion f silent world

theorem publication_after_put (f : PureFunction (Input row) (Output row))
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile f.code) = true)
    (world : World [SourceTransaction.State (Rows row), SourceTransaction.Request] eventTy) :
    evaluate (f.steps (AtomicPreparation.input world) + 15)
      (f.cells (AtomicPreparation.input world) + 14) (publication f silent) Environment.empty world =
      .resource .steps (AtomicPreparation.commit world (f.meaning (AtomicPreparation.input world)).parts.1) 0 2 :=
  AtomicPreparation.after_put_exhaustion f silent world

theorem publication_credit_refusal (f : PureFunction (Input row) (Output row))
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile f.code) = true)
    (world : World [SourceTransaction.State (Rows row), SourceTransaction.Request] eventTy) :
    evaluate (f.steps (AtomicPreparation.input world) + 19)
      (f.cells (AtomicPreparation.input world) + 11) (publication f silent) Environment.empty world =
      .resource .cells world 4 1 :=
  AtomicPreparation.publication_credit_refusal f silent world

namespace Source
open DomainTableConstraint.Source
abbrev Row := DomainTableConstraint.Source.Row
abbrev A := Argument Row

def sourceId (rightSide : Bool) : PureFunction A BinaryNatural.type :=
  (snd _ _).compose ((snd _ _).compose ((fst _ _).compose (if rightSide then snd _ _ else fst _ _)))

theorem sourceId_spec (side : Bool) (a : Checked A) :
    (sourceId side).meaning a = if side then a.parts.2.parts.2.parts.1.parts.2
      else a.parts.2.parts.2.parts.1.parts.1 := by
  cases side <;> rfl

def matchesSource (rightSide : Bool) : Check (.product A Row) :=
  Check.both (Check.pull (snd _ _) (table 0))
    (Check.equal BinaryNatural.equality ((snd _ _).compose id) ((fst _ _).compose (sourceId rightSide)))

def matchingRows (rightSide : Bool) : PureFunction A (Rows Row) :=
  (fork (PureFunction.identity _) (fst _ _)).compose (RetentionData.filterWith (matchesSource rightSide).code)

theorem matchingRows_spec (side : Bool) (a : Checked A) :
    (matchingRows side).meaning a = sequence ((sequenceValues a.parts.1).filter
      (fun r => (matchesSource side).model (.pair a r))) := by
  simp only [matchingRows, PureFunction.compose_meaning, fork_spec, identity_spec, fst_spec]
  exact RetentionData.filterWith_spec (matchesSource side).code
    (fun c r => (matchesSource side).model (.pair c r))
    (fun c r => (matchesSource side).correct (.pair c r)) (.pair a a.parts.1)

def single : PureFunction (Rows Row) (.option Row) :=
  (cases (unroll (ref .zero)) (literal (.left .unit))
    (cases (unroll (second (ref .zero))) (right (first (ref (.successor .zero))))
      (literal (.left .unit)))).toFunction

theorem single_spec (rows : List (Checked Row)) :
    single.meaning (sequence rows) = Library.optional
      (match rows with | [r] => some r | _ => none) := by
  cases rows with
  | nil => rfl
  | cons r rows =>
    cases rows with
    | nil => rfl
    | cons _ _ => rfl

def remaining : PureFunction A (Rows Row) :=
  (fork (PureFunction.identity _) (fst _ _)).compose
    (RetentionData.filterWith (Check.neg (Check.either (matchesSource false) (matchesSource true))).code)

def load : PureFunction A (.option SwapInput) :=
  select ((matchingRows false).compose single) (constant (.left .unit))
    (select ((fst _ _).compose ((matchingRows true).compose single)) (constant (.left .unit))
      ((pair (second (first (ref .zero)))
        (pair (second (ref .zero)) (call remaining (first (first (ref .zero)))))).toFunction.compose
          (right (ref .zero)).toFunction))

/-- Existence is bound to the actual complete packet rows even on replay.
    Current credential/policy/ancestry facts are still authenticated adapters. -/
def bindInput : PureFunction (Input Row) (Input Row) :=
  let x : PureTerm [Input Row] (Input Row) := ref .zero
  let r := second x
  let facts := first r
  let one (side : Bool) := call Library.equal (pair
    (call (length Row) (call (matchingRows side) (call argument x))) (literal (.nat 1)))
  (pair (first x) (pair (pair (DomainAuthority.both (first facts)
    (DomainAuthority.both (one false) (one true))) (second facts)) (second r))).toFunction

theorem bindInput_preserves_packet (x : Checked (Input Row)) :
    (bindInput.meaning x).parts.1 = x.parts.1 := rfl

theorem bindInput_preserves_identity (x : Checked (Input Row)) :
    SourceTransaction.identity (bindInput.meaning x).parts.2 = SourceTransaction.identity x.parts.2 := rfl

inductive Operation where | plainSwap | advance
  deriving DecidableEq

def magnitude : PureFunction RetentionData.Signed BinaryNatural.type :=
  (cases (ref .zero) (ref .zero) (ref .zero)).toFunction

def advanceProposal : PureFunction SwapInput (TableConstraintData.Input Row) :=
  fork originalSwap (fork
    (twoRows ((fork leftRow (rightRow.compose (field 0))).compose setFirst)
      ((fork rightRow (rightRow.compose ((field 0).compose
        (magnitude.compose (BinaryNatural.successorClient.val.compose nonnegativeId))))).compose setFirst) otherRows)
    (twoRows leftRow rightRow (constant (sequence []))))

def proposal (op : Operation) : Proposal Row :=
  let body := match op with | .plainSwap => plainProposal | .advance => advanceProposal
  let guard := match op with
    | .plainSwap => plainGuard
    | .advance => Check.both plainGuard (Check.pull (rightRow.compose (field 0)) (Check.bounded 2))
  select load (constant (.left .unit))
    ((snd _ _).compose (choose guard.code
      (body.compose ((snd _ _).compose (right (ref .zero)).toFunction)) (constant (.left .unit))))

def client (op : Operation) : PureFunction (Input Row) (Output Row) :=
  bindInput.compose (TableTransaction.client swapSchema (proposal op) .keyedObserved .inboxFirst)

theorem client_spec (op : Operation) (x : Checked (Input Row)) :
    (client op).meaning x = TableTransaction.model swapSchema (proposal op) .keyedObserved .inboxFirst
      (bindInput.meaning x) := by
  simp only [client, PureFunction.compose_meaning, TableTransaction.client_spec]

end Source
end Ral.TableTransaction
