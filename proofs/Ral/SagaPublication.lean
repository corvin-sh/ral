import Ral.DomainSaga
import Ral.AtomicPreparation

namespace Ral.SagaPublication
open PureTerm Library

/-- An internal audit record binds the current requester to old/new saga state.
No secret credential is stored. This new module audits its prepared transitions;
it does not assert that every existing production route has this audit policy. -/
abbrev Audit := Ty.product DomainAuthority.Identity
  (.product DomainSaga.SnapshotTy DomainSaga.SnapshotTy)
abbrev State := Ty.product DomainSaga.SnapshotTy
  (.product (.list DomainSaga.CommandTy) (.list Audit))
abbrev Request := Ty.product DomainAuthority.Facts DomainSaga.ClaimTy
abbrev Input := Ty.product State Request
abbrev Output := Ty.product State DomainSaga.Result
abbrev FinishInput := Ty.product State (.product DomainAuthority.Identity DomainSaga.Result)
abbrev Implementation := DomainSaga.Operation → PureFunction Input Output
abbrev SagaProvider := Module.Linked (PureFunction DomainAuthority.Facts .boolean)
  DomainSaga.Kernel DomainSaga.Implementation

/-- Lists are reverse publication order, just like the P0 world's event log. -/
def consValue (head : Checked item) (tail : Checked (.list item)) : Checked (.list item) :=
  .roll (.right (.pair head tail))

def appendCommand (old : Checked (.list DomainSaga.CommandTy))
    (command : Option DomainSaga.Command) : Checked (.list DomainSaga.CommandTy) :=
  match command with
  | none => old
  | some value => consValue (DomainSaga.encodeCommand value) old

def principal (facts : Checked DomainAuthority.Facts) : Checked DomainAuthority.Identity :=
  facts.parts.2.parts.1.parts.1.parts.1

/-- Rejection and denial leave all three internal components unchanged.
Prepared state, optional compensation command and mandatory audit are one value. -/
def preparedValue (old : Checked State) (who : Checked DomainAuthority.Identity)
    (outcome : DomainSaga.Outcome) : Checked Output :=
  match outcome with
  | .prepared next command =>
    .pair (.pair (DomainSaga.encode next)
      (.pair (appendCommand old.parts.2.parts.1 command)
        (consValue (.pair who (.pair old.parts.1 (DomainSaga.encode next))) old.parts.2.parts.2)))
      (DomainSaga.encodeOutcome outcome)
  | _ => .pair old (DomainSaga.encodeOutcome outcome)

def model (op : DomainSaga.Operation) (x : Checked Input) : Checked Output :=
  preparedValue x.parts.1 (principal x.parts.2.parts.1)
    (DomainSaga.transition op x.parts.2.parts.1 (DomainSaga.decode x.parts.1.parts.1)
      (DomainSaga.decodeClaim x.parts.2.parts.2))

def finish : PureFunction FinishInput Output :=
  (cases (second (second (ref .zero)))
    (pair (first (ref (.successor .zero))) (left (ref .zero)))
    (cases (ref .zero)
      (pair (first (ref (.successor (.successor .zero)))) (right (left (ref .zero))))
      (bind
        (cases (second (ref .zero))
          (first (second (first (ref (.successor (.successor (.successor .zero)))))))
          (sequenceCons (ref .zero)
            (first (second (first (ref (.successor (.successor (.successor .zero)))))))))
        (pair
          (pair (first (ref (.successor .zero)))
            (pair (ref .zero)
              (sequenceCons
                (pair (first (second (ref (.successor (.successor (.successor .zero))))))
                  (pair (first (first (ref (.successor (.successor (.successor .zero))))))
                    (first (ref (.successor .zero)))))
                (second (second (first (ref (.successor (.successor (.successor .zero))))))))))
          (right (right (ref (.successor .zero)))))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem finish_spec (old : Checked State) (who : Checked DomainAuthority.Identity)
    (outcome : DomainSaga.Outcome) :
    finish.meaning (.pair old (.pair who (DomainSaga.encodeOutcome outcome))) =
      preparedValue old who outcome := by
  cases outcome with
  | denied => rfl
  | rejected reason unchanged => rfl
  | prepared next command => cases command <;> rfl

def combine (saga : SagaProvider) (publish : PureFunction FinishInput Output) : Implementation :=
  fun op =>
    let invoke : PureTerm [Input] DomainSaga.Result :=
      call (saga.implementation op)
        (pair (first (second (ref .zero)))
          (pair (first (first (ref .zero))) (second (second (ref .zero)))))
    let argument : PureTerm [DomainSaga.Result, Input] FinishInput :=
      let original : PureTerm [DomainSaga.Result, Input] Input := ref (.successor .zero)
      let facts := first (second original)
      pair (first original) (pair (first (first (first (second facts)))) (ref .zero))
    (bind invoke (call publish argument)).toFunction

def finishDefinition : Module.Definition (PureFunction FinishInput Output) :=
  ⟨⟨"domain.saga.packed-successor", 1⟩, finish⟩
def finishSpecification : Module.Specification (PureFunction FinishInput Output) :=
  ⟨finishDefinition.identity, fun f => ∀ old who outcome,
    f.meaning (.pair old (.pair who (DomainSaga.encodeOutcome outcome))) = preparedValue old who outcome⟩
theorem finishCertificate : Module.Certificate True finishSpecification finishDefinition :=
  ⟨fun _ => finish_spec⟩

def specification : Module.Specification Implementation :=
  ⟨⟨"domain.saga.atomic-publication", 1⟩, fun functions => ∀ op x, (functions op).meaning x = model op x⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem combine_spec (saga : SagaProvider) (publish : PureFunction FinishInput Output)
    (sagaLaw : (Module.linkedSpecification DomainSaga.specification).law saga)
    (publishLaw : finishSpecification.law publish) : specification.law (combine saga publish) := by
  intro op x
  simp only [combine, toFunction_meaning, bind_value, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons]
  erw [sagaLaw]
  erw [publishLaw]
  rfl

def definition := Module.link specification.identity combine DomainSaga.definition finishDefinition

theorem certificate : Module.Certificate ((True ∧ True ∧ True) ∧ True ∧ True)
    (Module.linkedSpecification specification) definition :=
  Module.Certificate.compose DomainSaga.certificate finishCertificate specification.identity
    combine specification (fun _ _ => True) (fun left right hl hr _ => combine_spec left right hl hr)

def client : Implementation :=
  (Module.importDefinition definition (Module.linkedSpecification specification) certificate
    ⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩).val.implementation

theorem client_spec (op : DomainSaga.Operation) (x : Checked Input) :
    (client op).meaning x = model op x :=
  Module.import_sound definition (Module.linkedSpecification specification) certificate
    ⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩ op x

set_option maxRecDepth 20000 in
theorem silent (op : DomainSaga.Operation) :
    Native.Effects.codeAllowed PureWorld.permissions (Native.compile (client op).code) = true := by
  cases op <;> rfl

def code (op : DomainSaga.Operation) : Term [State, Request] event [] DomainSaga.Result :=
  AtomicPreparation.code (client op) (silent op)

theorem executes (op : DomainSaga.Operation) (world : World [State, Request] event)
    (extraSteps extraCells : Nat) :
    evaluate ((client op).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((client op).cells (AtomicPreparation.input world) + 14 + extraCells)
      (code op) Environment.empty world =
      .success (model op (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world (model op (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells := by
  rw [← client_spec]
  exact AtomicPreparation.executes (client op) (silent op) world extraSteps extraCells

theorem denial_unchanged (op : DomainSaga.Operation) (x : Checked Input)
    (denied : DomainAuthority.permitted x.parts.2.parts.1 = false) :
    (client op).meaning x = .pair x.parts.1 (.left .unit) := by
  rw [client_spec]
  simp only [model, DomainSaga.current_authority_denial op _ _ _ denied, preparedValue,
    DomainSaga.encodeOutcome]

theorem rejected_unchanged (old : Checked State) (who : Checked DomainAuthority.Identity)
    (reason : Nat) (snapshot : DomainSaga.Snapshot) :
    (preparedValue old who (.rejected reason snapshot)).parts.1 = old := rfl

theorem prepared_components (old : Checked State) (who : Checked DomainAuthority.Identity)
    (next : DomainSaga.Snapshot) (command : Option DomainSaga.Command) :
    (preparedValue old who (.prepared next command)).parts.1 =
      .pair (DomainSaga.encode next) (.pair (appendCommand old.parts.2.parts.1 command)
        (consValue (.pair who (.pair old.parts.1 (DomainSaga.encode next))) old.parts.2.parts.2)) := rfl

/-- External database/transport correctness is not supplied by this local theorem.
In particular, after-put resource failure preserves the published state, command
and audit together; there is no compensation of an already dispatched effect. -/
theorem after_put_exhaustion (op : DomainSaga.Operation) (world : World [State, Request] event) :
    evaluate ((client op).steps (AtomicPreparation.input world) + 15)
      ((client op).cells (AtomicPreparation.input world) + 14) (code op) Environment.empty world =
      .resource .steps
        (AtomicPreparation.commit world ((client op).meaning (AtomicPreparation.input world)).parts.1) 0 2 :=
  AtomicPreparation.after_put_exhaustion (client op) (silent op) world

end Ral.SagaPublication
