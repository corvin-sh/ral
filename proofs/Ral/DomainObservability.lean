import Ral.ObservabilityData

namespace Ral.DomainObservability
open Library PolicyConstruction PolicyConstruction.Calculation ProtocolData ObservabilityData

def parseClient : PureFunction Bytes (.option Trace) :=
  calculationClient "observability.traceparent.parse-v00" parse
def encodeClient : PureFunction Trace (.option Bytes) :=
  calculationClient "observability.traceparent.encode-v00" encode
def childClient : PureFunction (.product Trace Bytes) (.option Trace) :=
  calculationClient "observability.traceparent.child" child
def submitClient : PureFunction Submission Submitted :=
  calculationClient "observability.collector.bounded128" submit
def eventClient (d : Declaration) : PureFunction (.option Trace) Event :=
  calculationClient "observability.public-event" (publicEvent d)
def proposalClient (d : Declaration) : PureFunction Preparation Submitted :=
  calculationClient "observability.prepare-submit" (prepareAndSubmit d)

def inboundDefinition : Module.Definition (PureFunction Headers (.option Trace)) :=
  ⟨⟨"observability.headers.exact-singleton", 1⟩, inbound⟩
def inboundSpecification : Module.Specification (PureFunction Headers (.option Trace)) :=
  ⟨inboundDefinition.identity, fun f => ∀ xs, f.meaning (sequence xs) = inboundModel xs⟩
theorem inboundCertificate : Module.Certificate True inboundSpecification inboundDefinition :=
  ⟨fun _ => inbound_spec⟩
def inboundClient : PureFunction Headers (.option Trace) :=
  (Module.importDefinition inboundDefinition inboundSpecification inboundCertificate True.intro).val

theorem optionalChoice_model (guard : Calculation context .boolean) (value : Calculation context a)
    (env : Environment context) :
    (choose guard (someValue value) (constant (.left .unit))).model env =
      if DomainAuthority.truth (guard.model env) then .right (value.model env) else .left .unit := rfl

theorem parse_spec (x : Checked Bytes) :
    parseClient.meaning x = if DomainAuthority.truth (traceSyntax.model (Environment.empty.cons x))
      then .right (traceFields.model (Environment.empty.cons x)) else .left .unit := by
  calc
    parseClient.meaning x = parse.model (Environment.empty.cons x) :=
      calculationClient_spec "observability.traceparent.parse-v00" parse x
    _ = _ := optionalChoice_model traceSyntax traceFields (Environment.empty.cons x)

theorem encode_spec (x : Checked Trace) :
    encodeClient.meaning x = encode.model (Environment.empty.cons x) :=
  calculationClient_spec "observability.traceparent.encode-v00" encode x

theorem rejected_syntax (x : Checked Bytes)
    (invalid : DomainAuthority.truth (traceSyntax.model (Environment.empty.cons x)) = false) :
    parseClient.meaning x = .left .unit := by rw [parse_spec, invalid]; rfl

theorem selected_present (guard : Bool) (value output : Checked a)
    (accepted : (if guard then (Checked.right value : Checked (.sum .unit a))
      else Checked.left Checked.unit) = Checked.right output) :
    guard = true ∧ output = value := by
  cases guard with
  | false =>
    have impossible := congrArg Checked.branch accepted
    cases impossible
  | true =>
    have same := congrArg Checked.branch accepted
    change (Sum.inr value : Sum (Checked .unit) (Checked a)) = Sum.inr output at same
    exact ⟨rfl, (Sum.inr.inj same).symm⟩

/-- A success retains the entire locally checked syntax predicate. No adapter
    supplies this fact, and duplicate filtering cannot manufacture it. -/
theorem parsed_syntax (x : Checked Bytes) (value : Checked Trace)
    (accepted : parseClient.meaning x = .right value) :
    DomainAuthority.truth (traceSyntax.model (Environment.empty.cons x)) = true :=
  (selected_present
    (DomainAuthority.truth (traceSyntax.model (Environment.empty.cons x)))
    (traceFields.model (Environment.empty.cons x)) value ((parse_spec x).symm.trans accepted)).1

theorem fixed_length (x : Checked Bytes)
    (valid : DomainAuthority.truth (traceSyntax.model (Environment.empty.cons x)) = true) :
    (sequenceValues x).length = 55 := by
  have first := valid
  simp only [traceSyntax, conjunction, same, size, binary, inputVar,
    constant, Environment.cons, DomainAuthority.truth_boolean] at first
  simp only [Bool.and_eq_true] at first
  exact BinaryNatural.encode_injective (of_decide_eq_true first.1)

theorem parsed_fixed_length (x : Checked Bytes) (value : Checked Trace)
    (accepted : parseClient.meaning x = .right value) :
    (sequenceValues x).length = 55 :=
  fixed_length x (parsed_syntax x value accepted)

theorem duplicate_headers (x y : Checked (.option Bytes)) (xs : List (Checked (.option Bytes))) :
    inboundClient.meaning (sequence (x :: y :: xs)) = .left .unit :=
  Module.import_sound _ _ inboundCertificate True.intro _

theorem invalid_header : inboundClient.meaning (sequence [.left .unit]) = .left .unit :=
  Module.import_sound _ _ inboundCertificate True.intro _

theorem missing_header : inboundClient.meaning (sequence []) = .left .unit :=
  Module.import_sound _ _ inboundCertificate True.intro _

/-- Freshness is not inferred from nonzero: an RNG could repeat a valid span.
    The premise must be discharged by the external randomness policy. -/
def FreshSpan (parent : Checked Trace) (candidate : Checked Bytes) : Prop :=
  (canonical (inputVar (a := Bytes) .zero)).model (Environment.empty.cons candidate) ≠
    (canonical (inputVar (a := Bytes) .zero)).model (Environment.empty.cons parent.parts.2.parts.1)

theorem child_spec (x : Checked (.product Trace Bytes)) :
    childClient.meaning x = child.model (Environment.empty.cons x) :=
  calculationClient_spec "observability.traceparent.child" child x

theorem child_shape (parent : Checked Trace) (candidate : Checked Bytes)
    (next : Checked Trace) (accepted : childClient.meaning (.pair parent candidate) = .right next) :
    next = .pair parent.parts.1
      (.pair ((canonical (inputVar (a := Bytes) .zero)).model
        (Environment.empty.cons candidate)) parent.parts.2.parts.2) := by
  have selected := (child_spec (.pair parent candidate)).symm.trans accepted
  change (if _ then Checked.right (.pair parent.parts.1
    (.pair ((canonical (inputVar (a := Bytes) .zero)).model
      (Environment.empty.cons candidate)) parent.parts.2.parts.2)) else .left .unit) = _ at selected
  exact (selected_present _ _ _ selected).2

/-- Every accepted child preserves the exact trace identity and flags. -/
theorem child_preserves_identity (parent : Checked Trace) (candidate : Checked Bytes)
    (next : Checked Trace) (accepted : childClient.meaning (.pair parent candidate) = .right next) :
    next.parts.1 = parent.parts.1 ∧ next.parts.2.parts.2 = parent.parts.2.parts.2 := by
  rw [child_shape parent candidate next accepted]
  exact ⟨rfl, rfl⟩

theorem child_fresh_under_rng_premise (parent : Checked Trace) (candidate : Checked Bytes)
    (next : Checked Trace) (accepted : childClient.meaning (.pair parent candidate) = .right next)
    (fresh : FreshSpan parent candidate) :
    next.parts.2.parts.1 ≠ (canonical (inputVar (a := Bytes) .zero)).model
      (Environment.empty.cons parent.parts.2.parts.1) := by
  rw [child_shape parent candidate next accepted]
  exact fresh

/-- The erased secret input is never projected by the generated event code.
    This quantifies over arbitrary P0 types, including future secret encodings. -/
def eventIgnoring (d : Declaration) (privateTy : Ty) :
    PureFunction (.product (.option Trace) privateTy) Event :=
  (PureTerm.call (eventClient d) (PureTerm.first (PureTerm.ref .zero))).toFunction

theorem public_field_noninterference (d : Declaration) (trace : Checked (.option Trace))
    (first second : Checked privateTy) :
    (eventIgnoring d privateTy).meaning (.pair trace first) =
      (eventIgnoring d privateTy).meaning (.pair trace second) := by
  simp only [eventIgnoring, PureTerm.toFunction_meaning, PureTerm.call_value,
    PureTerm.first_value, PureTerm.ref_value, Environment.cons, Checked.parts_pair]

theorem source_fixed_names (d : Declaration) (trace : Checked (.option Trace)) :
    ((eventClient d).meaning trace).parts.1 = bytes d.table ∧
      ((eventClient d).meaning trace).parts.2.parts.1 = bytes d.operation := by
  have correct := calculationClient_spec "observability.public-event" (publicEvent d) trace
  change (eventClient d).meaning trace = _ at correct
  rw [correct]
  exact ⟨rfl, rfl⟩

def submitModel (x : Checked Submission) : Checked Submitted :=
  let old := x.parts.1
  let enabled := DomainAuthority.truth x.parts.2.parts.1
  let connected := DomainAuthority.truth x.parts.2.parts.2.parts.1
  let fault := DomainAuthority.truth x.parts.2.parts.2.parts.2.parts.1
  let event := x.parts.2.parts.2.parts.2.parts.2
  if enabled then
    if connected then
      if (sequenceValues old).length ≤ 127 then
        if fault then .pair old (.nat 4)
        else .pair (sequence (event :: sequenceValues old)) (.nat 1)
      else .pair old (.nat 2)
    else .pair old (.nat 3)
  else .pair old (.nat 0)

theorem submit_model_spec (x : Checked Submission) :
    submit.model (Environment.empty.cons x) = submitModel x := by
  simp only [submit, submitModel, choose, tuple, fst, snd, inputVar, natural,
    constant, le, size, binary, Environment.cons, DomainAuthority.truth_boolean,
    BinaryNatural.value_encode, decide_eq_true_eq]

theorem submit_spec (x : Checked Submission) : submitClient.meaning x = submitModel x :=
  (calculationClient_spec "observability.collector.bounded128" submit x).trans (submit_model_spec x)

theorem submit_function_spec (x : Checked Submission) :
    submit.function.meaning x = submitModel x :=
  (submit.function_spec x).trans (submit_model_spec x)

/-- Compose the specification while the function and argument are abstract;
    do not normalize a concrete program's meaning to compare a prepared input. -/
theorem invoke_client_spec (name : String) (function : PureFunction middle output)
    (model : Checked middle → Checked output) (correct : ∀ y, function.meaning y = model y)
    (argument : Calculation [input] middle) (x : Checked input) :
    (calculationClient name (invoke function argument)).meaning x =
      model (argument.model (Environment.empty.cons x)) := by
  have imported := calculationClient_spec name (invoke function argument) x
  exact imported.trans (correct (argument.model (Environment.empty.cons x)))

theorem proposal_spec (d : Declaration) (x : Checked Preparation) :
    (proposalClient d).meaning x =
      submitModel ((prepareSubmission d).model (Environment.empty.cons x)) := by
  unfold proposalClient prepareAndSubmit
  exact invoke_client_spec "observability.prepare-submit" submit.function submitModel
    submit_function_spec (prepareSubmission d) x

theorem capacity_preserved (x : Checked Submission)
    (bounded : (sequenceValues x.parts.1).length ≤ 128) :
    (sequenceValues (submitClient.meaning x).parts.1).length ≤ 128 := by
  rw [submit_spec]
  by_cases enabled : DomainAuthority.truth x.parts.2.parts.1 = true <;>
    by_cases connected : DomainAuthority.truth x.parts.2.parts.2.parts.1 = true <;>
    by_cases fault : DomainAuthority.truth x.parts.2.parts.2.parts.2.parts.1 = true <;>
    by_cases room : (sequenceValues x.parts.1).length ≤ 127 <;>
    simp only [submitModel, enabled, connected, fault, room, Bool.false_eq_true, ↓reduceIte,
      Checked.parts_pair, sequenceValues_sequence, List.length_cons] <;> omega

theorem full_drops (x : Checked Submission)
    (full : 128 ≤ (sequenceValues x.parts.1).length) :
    (submitClient.meaning x).parts.1 = x.parts.1 := by
  rw [submit_spec]
  unfold submitModel
  have noRoom : ¬ (sequenceValues x.parts.1).length ≤ 127 := by omega
  simp only [noRoom, ↓reduceIte]
  split <;> (try split) <;> rfl

/-- The efficient newest-first representation implements FIFO append under its
    explicit abstraction, rather than claiming the physical list is FIFO. -/
theorem enqueue_fifo_order (x : Checked Submission)
    (enabled : DomainAuthority.truth x.parts.2.parts.1 = true)
    (connected : DomainAuthority.truth x.parts.2.parts.2.parts.1 = true)
    (prepared : DomainAuthority.truth x.parts.2.parts.2.parts.2.parts.1 = false)
    (room : (sequenceValues x.parts.1).length ≤ 127) :
    fifoView (submitClient.meaning x).parts.1 =
      fifoView x.parts.1 ++ [x.parts.2.parts.2.parts.2.parts.2] := by
  rw [submit_spec]
  simp only [submitModel, enabled, connected, prepared, room, ↓reduceIte,
    Bool.false_eq_true, Checked.parts_pair, fifoView, sequenceValues_sequence, List.reverse_cons]

/-- Preparation and submission are real P0 code in an independent machine.
    Host orchestration must invoke that machine separately after retaining the
    business outcome, with separately supplied credits. This is not a single
    P0 program receiving free credits. Even exhaustion has a recorded outcome;
    business credits, response and published world are never lent to telemetry. -/
def telemetry (d : Declaration) (steps cells : Nat) (input : Checked Preparation) :=
  evaluate steps cells (proposalClient d).code (Environment.empty.cons input)
    (⟨Environment.empty, []⟩ : World [] .unit)

def afterBusiness (d : Declaration) (business : Outcome store event result) (steps cells : Nat)
    (input : Checked Preparation) := (business, telemetry d steps cells input)

theorem business_independence (d : Declaration) (business : Outcome store event result)
    (first second : Checked Preparation) (s₁ c₁ s₂ c₂ : Nat) :
    (afterBusiness d business s₁ c₁ first).1 = (afterBusiness d business s₂ c₂ second).1 := rfl

theorem telemetry_exact (d : Declaration) (input : Checked Preparation) :
    telemetry d ((proposalClient d).steps input) ((proposalClient d).cells input) input =
      .success ((proposalClient d).meaning input) ⟨Environment.empty, []⟩ 0 0 := by
  simpa only [telemetry, Nat.add_zero] using
    (proposalClient d).executes input ⟨Environment.empty, []⟩ (extraSteps := 0) (extraCells := 0)

/-- Concrete SourceTransaction publication is completed before the optional
    execution. This preserves the full packed state, receipts and durable audit,
    not merely an HTTP code or an audit counter. -/
theorem transaction_composition (d : Declaration) (declaration : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy)
    (world : World [SourceTransaction.State TransactionData.Balances, SourceTransaction.Request] event)
    (extraSteps extraCells telemetrySteps telemetryCells : Nat) (input : Checked Preparation) :
    (afterBusiness d
      (evaluate ((SourceTransaction.client declaration policy SourceTransaction.transfer).steps
          (AtomicPreparation.input world) + 19 + extraSteps)
        ((SourceTransaction.client declaration policy SourceTransaction.transfer).cells
          (AtomicPreparation.input world) + 14 + extraCells)
        (SourceTransaction.publication declaration policy) Environment.empty world)
      telemetrySteps telemetryCells input).1 =
    .success ((SourceTransaction.client declaration policy SourceTransaction.transfer).meaning
        (AtomicPreparation.input world)).parts.2
      (AtomicPreparation.commit world
        ((SourceTransaction.client declaration policy SourceTransaction.transfer).meaning
          (AtomicPreparation.input world)).parts.1) extraSteps extraCells :=
  SourceTransaction.executes declaration policy world extraSteps extraCells

/-- These host facts are separate assumptions, never axioms used by the local
    algorithm: try_send does not wait for capacity, worker I/O is isolated,
    scheduling and allocations may still delay execution, and RNG may fail. -/
structure AdapterPremises (ExactHeaders SourceDeclarations FreshRandomness
    FIFOQueueEncoding SeparateMachineInvocation
    TrySendNoCapacityWait WorkerIsolation DurableAuditAtomicity : Prop) : Prop where
  headers : ExactHeaders
  declarations : SourceDeclarations
  randomness : FreshRandomness
  queueEncoding : FIFOQueueEncoding
  invocation : SeparateMachineInvocation
  submission : TrySendNoCapacityWait
  worker : WorkerIsolation
  audit : DurableAuditAtomicity

end Ral.DomainObservability
