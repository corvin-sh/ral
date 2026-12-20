import Ral.DomainRelationalSnapshot

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalPublication

open PureTerm Library SnapshotData DomainRelationalData

/-- Only a page with a continuation offset needs a durable snapshot slot. -/
def persistent (item : Ty) : PureFunction (.product (Snapshot item Totals) (Page item Totals)) .boolean :=
  (cases (second (second (second (second (ref .zero)))))
    (literal (boolean false)) (literal (boolean true))).toFunction

private def branchPresent : Sum α β → Bool
  | .inl _ => false
  | .inr _ => true

def persistentModel (accepted : Checked (.product (Snapshot item Totals) (Page item Totals))) : Bool :=
  branchPresent accepted.parts.2.parts.2.parts.2.parts.2.branch

private theorem boolean_cases_value (value : PureTerm context (.sum a b)) (env : Environment context) :
    ((cases value (literal (boolean false)) (literal (boolean true))).run env).value =
      boolean (branchPresent (value.run env).value.branch) := by
  rw [cases_value]
  cases choice : (value.run env).value.branch <;> simp only [branchPresent, literal_value]

theorem persistent_spec (accepted : Checked (.product (Snapshot item Totals) (Page item Totals))) :
    (persistent item).meaning accepted = boolean (persistentModel accepted) := by
  rw [persistent, toFunction_meaning, boolean_cases_value]
  simp only [second_value, ref_value, Environment.cons, persistentModel] <;> rfl

private def someCode (item : Ty) : PureFunction item (.option item) := (right (ref .zero)).toFunction
private theorem someCode_spec (value : Checked item) : (someCode item).meaning value = .right value := rfl

/-- The store updater is an actual P0 operation, normally a certified ordered-map
    insertion supplied by the storage client. Its store-specific insertion law
    is not guessed here. A failed/ephemeral result NEVER invokes that operation. -/
def acceptedPacket (needed : PureFunction accepted .boolean)
    (publish : PureFunction (.product state accepted) state) :
    PureFunction (.product state accepted) (.product state (.option accepted)) :=
  choose ((snd _ _).compose needed)
    (fork publish ((snd _ _).compose (someCode accepted)))
    (fork (fst _ _) ((snd _ _).compose (someCode accepted)))

theorem acceptedPacket_spec (needed : PureFunction accepted .boolean)
    (publish : PureFunction (.product state accepted) state) (old : Checked state) (value : Checked accepted) :
    (acceptedPacket needed publish).meaning (.pair old value) =
      .pair (if DomainAuthority.truth (needed.meaning value) then publish.meaning (.pair old value) else old)
        (.right value) := by
  simp only [acceptedPacket, choose_spec, PureFunction.compose_meaning, snd_spec,
    Checked.parts_pair, fork_spec, fst_spec, someCode_spec]
  split <;> rfl

def prepareUsing (function : PureFunction request (.option accepted))
    (needed : PureFunction accepted .boolean) (publish : PureFunction (.product state accepted) state) :
    PureFunction (.product state request) (.product state (.option accepted)) :=
  (cases (call function (second (ref .zero)))
    (pair (first (ref (.successor .zero))) (left (literal .unit)))
    (call (acceptedPacket needed publish) (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

def prepareModel (function : PureFunction request (.option accepted))
    (needed : PureFunction accepted .boolean) (publish : PureFunction (.product state accepted) state)
    (old : Checked state) (request : Checked request) : Checked (.product state (.option accepted)) :=
  match (function.meaning request).branch with
  | .inl _ => .pair old (.left .unit)
  | .inr value => .pair
      (if DomainAuthority.truth (needed.meaning value) then publish.meaning (.pair old value) else old)
      (.right value)

theorem prepareUsing_spec (function : PureFunction request (.option accepted))
    (needed : PureFunction accepted .boolean) (publish : PureFunction (.product state accepted) state)
    (old : Checked state) (request : Checked request) :
    (prepareUsing function needed publish).meaning (.pair old request) = prepareModel function needed publish old request := by
  simp only [prepareUsing, prepareModel, Ty.option, toFunction_meaning, cases_value, call_value,
    pair_value, first_value, second_value, ref_value, Environment.cons, Checked.parts_pair]
  cases (function.meaning request).branch <;>
    simp only [left_value, literal_value, acceptedPacket_spec] <;> rfl

theorem prepare_denied (function : PureFunction request (.option accepted))
    (needed : PureFunction accepted .boolean) (publish : PureFunction (.product state accepted) state)
    (old : Checked state) (request : Checked request) (denied : function.meaning request = .left .unit) :
    (prepareUsing function needed publish).meaning (.pair old request) = .pair old (.left .unit) := by
  rw [prepareUsing_spec]
  simp only [prepareModel, denied, Checked.branch_left]

def create (p : Plan row item)
    (publish : PureFunction (.product state (.product (Snapshot item Totals) (Page item Totals))) state) :=
  prepareUsing (DomainRelationalSnapshot.client p).create (persistent item) publish

/-- Continuation never changes the packed store, even when it returns another
    page/cursor. Current evidence authorizes disclosure, not rematerialization. -/
def continueSnapshot (item : Ty) (state : Ty) :
    PureFunction (.product state (ContinueInput item Totals)) (.product state (Result item Totals)) :=
  fork (fst _ _) ((snd _ _).compose (DomainRelationalSnapshot.continueSnapshot item))

theorem continueSnapshot_spec (old : Checked state) (input : Checked (ContinueInput item Totals)) :
    (continueSnapshot item state).meaning (.pair old input) =
      .pair old (DomainSnapshot.continueModel production input) := by
  simp only [continueSnapshot, fork_spec, fst_spec, PureFunction.compose_meaning, snd_spec,
    Checked.parts_pair, DomainRelationalSnapshot.continue_spec]

/-- AtomicPreparation is a sequential local complete-packet put. It may execute
    an idempotent put of the old packet on denial; this is NOT a claim that no
    physical put occurs, nor a DB/external-system rollback theorem. -/
theorem commit_identity (world : World [state, request] event) :
    AtomicPreparation.commit world (world.memory .zero) = world := by
  cases world with
  | mk memory events =>
    change World.mk (Environment.update memory .zero (memory .zero)) events = World.mk memory events
    apply congrArg (fun (store : Environment [state, request]) => World.mk store events)
    funext type index
    cases index with
    | zero => rfl
    | successor index =>
      cases index with
      | zero => rfl
      | successor index => nomatch index

/-- The actual existing atomic publication code preserves the complete packed
    state, request slot, and event sequence on a domain denial. No unrelated
    component of the caller's state can be lost by rebuilding a smaller record. -/
theorem publication_denied (function : PureFunction request (.option accepted))
    (needed : PureFunction accepted .boolean) (publish : PureFunction (.product state accepted) state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (prepareUsing function needed publish).code) = true)
    (world : World [state, request] event)
    (denied : function.meaning (world.memory (.successor .zero)) = .left .unit)
    (extraSteps extraCells : Nat) :
    evaluate ((prepareUsing function needed publish).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((prepareUsing function needed publish).cells (AtomicPreparation.input world) + 14 + extraCells)
      (AtomicPreparation.code (prepareUsing function needed publish) silent) Environment.empty world =
      .success (.left .unit) world extraSteps extraCells := by
  have execution := AtomicPreparation.executes (prepareUsing function needed publish) silent world extraSteps extraCells
  have packet := prepare_denied function needed publish (world.memory .zero)
    (world.memory (.successor .zero)) denied
  change (prepareUsing function needed publish).meaning (AtomicPreparation.input world) =
    .pair (world.memory .zero) (.left .unit) at packet
  simpa only [packet, Checked.parts_pair, commit_identity] using execution

/-- The native purity gate is computed by Native.Effects; callers cannot replace
    it with a trusted flag. Budget failures around the actual put use the
    unchanged AtomicPreparation before/after/publication-credit laws. -/
def publication (function : PureFunction request (.option accepted))
    (needed : PureFunction accepted .boolean) (publish : PureFunction (.product state accepted) state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (prepareUsing function needed publish).code) = true) : Term [state, request] event [] (.option accepted) :=
  AtomicPreparation.code (prepareUsing function needed publish) silent

end Ral.DomainRelationalPublication
