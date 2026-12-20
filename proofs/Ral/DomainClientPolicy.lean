import Ral.ClientPolicyData

namespace Ral.DomainClientPolicy

open Library PolicyConstruction PolicyConstruction.Calculation ClientPolicyData

set_option backward.isDefEq.respectTransparency.types false

private theorem nat_eta (value : Checked .nat) : Checked.nat value.asNat = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

private theorem nat_if (condition : Prop) [Decidable condition] (a b : Nat) :
    (if condition then Checked.nat a else Checked.nat b) =
      Checked.nat (if condition then a else b) := by
  split <;> rfl

private def sentinelBody (context : List Ty) :
    PureTerm (.nat :: (.list .unit) :: context) (.list .unit) :=
  Library.sequenceCons (PureTerm.literal Checked.unit) (PureTerm.ref (.successor .zero))

private theorem sentinel_loop (env : Environment context) (count index size : Nat) :
    (PureTerm.natLoopRun (sentinelBody context) env count index
      (Library.sequence (List.replicate size Checked.unit))).value =
      Library.sequence (List.replicate (size + count) Checked.unit) := by
  induction count generalizing index size with
  | zero => simp only [PureTerm.natLoopRun, Nat.add_zero]
  | succ count ih =>
    change (PureTerm.natLoopRun (sentinelBody context) env count (index + 1)
      (Library.sequence (List.replicate (size + 1) Checked.unit))).value = _
    rw [ih]
    congr 2 <;> omega

/-- Build the sentinel in P0 rather than serializing a magnitude-sized literal. -/
private def sentinel : PureFunction .nat (.list .unit) :=
  (PureTerm.natFold (PureTerm.ref .zero) (PureTerm.literal (Library.sequence []))
    (sentinelBody [.nat])).toFunction

private theorem sentinel_spec (n : Nat) :
    sentinel.meaning (.nat n) = Library.sequence (List.replicate n Checked.unit) := by
  change (PureTerm.natLoopRun (sentinelBody [.nat])
    (Environment.empty.cons (.nat n)) n 0 (Library.sequence (List.replicate 0 Checked.unit))).value = _
  simpa only [Nat.zero_add] using sentinel_loop (Environment.empty.cons (.nat n)) n 0 0

/-- A fixed sentinel spine turns a bounded Nat test into one tail operation per
    input successor. Unlike `lessEqual`, this never nests predecessor folds.
    The input is neither capped nor remapped, including above-bound inputs. -/
private def boundedNatCode (maximum : Nat) : PureFunction .nat .boolean :=
  (PureTerm.cases (PureTerm.call (Library.head .unit)
    (PureTerm.call (Library.drop .unit)
      (PureTerm.pair (PureTerm.ref .zero)
        (PureTerm.call sentinel (PureTerm.literal (.nat (maximum + 1)))))))
    (PureTerm.literal (boolean false)) (PureTerm.literal (boolean true))).toFunction

private theorem boundedNatCode_spec (maximum n : Nat) :
    (boundedNatCode maximum).meaning (.nat n) = boolean (decide (n ≤ maximum)) := by
  simp only [boundedNatCode, PureTerm.toFunction_meaning, PureTerm.cases_value,
    PureTerm.call_value, PureTerm.pair_value, PureTerm.ref_value, PureTerm.literal_value,
    Environment.cons, sentinel_spec, Library.drop_spec, Library.head_spec, List.drop_replicate]
  cases remaining : maximum + 1 - n with
  | zero =>
    have invalid : ¬ n ≤ maximum := by omega
    simp [Library.optional, remaining, invalid, Checked.branch_left]
  | succ k =>
    have valid : n ≤ maximum := by omega
    simp [Library.optional, remaining, valid, List.replicate_succ, Checked.branch_right]

private def boundedNat (maximum : Nat) (x : Calculation context .nat) :
    Calculation context .boolean :=
  ⟨PureTerm.call (boundedNatCode maximum) x.term,
    fun env => boolean (decide ((x.model env).asNat ≤ maximum)), by
    intro env
    rw [PureTerm.call_value, x.agrees, ← nat_eta (x.model env), boundedNatCode_spec]
    simp only [Checked.asNat_nat]
    rfl⟩

/-- Absolute deadline, never a new relative budget on retry. -/
def childDeadline (parent now timeout : Nat) : Nat :=
  if parent ≤ now + timeout then parent else now + timeout

def deadlineCalculation : Calculation [Timing] .nat :=
  let t := inputVar (a := Timing) .zero
  -- Share the local absolute deadline between its comparison and result arm.
  letValue (plus t.snd.fst t.snd.snd.fst)
    (minimum (inputVar (a := Timing) (.successor .zero)).fst (inputVar .zero))

def deadline : PureFunction Timing .nat := deadlineCalculation.function

theorem deadline_spec (t : Checked Timing) :
    deadline.meaning t = .nat (childDeadline t.parts.1.asNat
      t.parts.2.parts.1.asNat t.parts.2.parts.2.parts.1.asNat) := by
  unfold deadline
  rw [deadlineCalculation.function_spec]
  simp only [deadlineCalculation, letValue, childDeadline, minimum, choose, atMost, plus,
    inputVar, fst, snd, Environment.cons, Checked.asNat_nat,
    DomainAuthority.truth_boolean, decide_eq_true_eq]
  by_cases h : t.parts.1.asNat ≤ t.parts.2.parts.1.asNat + t.parts.2.parts.2.parts.1.asNat
  · simp only [h, ↓reduceIte, nat_eta]
  · simp only [h, ↓reduceIte]

theorem child_deadline_not_extended (parent now timeout : Nat) :
    childDeadline parent now timeout ≤ parent := by
  unfold childDeadline
  split <;> omega

theorem child_deadline_local_bound (parent now timeout : Nat) :
    childDeadline parent now timeout ≤ now + timeout := by
  unfold childDeadline
  split <;> omega

/-- With a positive timeout, the local deadline cannot expire before `now + 1`.
    Dispatch therefore need not construct or compare `now + timeout` at all. -/
private theorem timing_gate (parent now timeout : Nat) (cancelled : Bool) :
    (decide (1 ≤ timeout) &&
      (decide (timeout ≤ 30000) && ((!cancelled) && decide (now + 1 ≤ parent)))) =
    (decide (1 ≤ timeout) &&
      (decide (timeout ≤ 30000) &&
        ((!cancelled) && decide (now + 1 ≤ childDeadline parent now timeout)))) := by
  by_cases positive : 1 ≤ timeout
  · have bound : (now + 1 ≤ childDeadline parent now timeout) ↔ now + 1 ≤ parent := by
      unfold childDeadline
      split <;> omega
    simp only [bound]
  · simp only [positive, decide_false, Bool.false_and]

/-- 0 denies, 1 admits dispatch, 2 waits (NOT dispatched). Admission counts are
    sampled facts; an adapter must reserve/recheck them atomically. -/
def dispatchCalculation : Calculation [Request] .nat :=
  let input := inputVar (a := Request) .zero
  let route := input.snd.fst
  let timing := input.snd.snd.fst
  let admission := input.snd.snd.snd
  let method := route.snd.snd.fst
  let fixed := conjunction (equalNat route.fst.fst route.fst.snd)
    (conjunction (equalNat route.snd.fst.fst route.snd.fst.snd)
      (conjunction (equalNat method route.snd.snd.snd)
        (disjunction (equalNat method (natural 0)) (equalNat method (natural 2)))))
  let timely := conjunction (atMost (natural 1) timing.snd.snd.fst)
    (conjunction (boundedNat 30000 timing.snd.snd.fst)
      (conjunction (negation timing.snd.snd.snd)
        (atMost (plus timing.snd.fst (natural 1)) timing.fst)))
  let allowed := conjunction (currentAuthority input.fst)
    (conjunction fixed (conjunction timely (negation admission.snd.snd)))
  choose allowed
    (choose (atMost (plus admission.fst (natural 1)) (natural 8)) (natural 1)
      (choose (conjunction (equalNat admission.fst (natural 8))
        (atMost (plus admission.snd.fst (natural 1)) (natural 16)))
        (natural 2) (natural 0))) (natural 0)

def dispatch : PureFunction Request .nat := dispatchCalculation.function

def routePermitted (route : Checked Route) : Bool :=
  (route.parts.1.parts.1.asNat == route.parts.1.parts.2.asNat) &&
    ((route.parts.2.parts.1.parts.1.asNat == route.parts.2.parts.1.parts.2.asNat) &&
      ((route.parts.2.parts.2.parts.1.asNat == route.parts.2.parts.2.parts.2.asNat) &&
        ((route.parts.2.parts.2.parts.1.asNat == 0) ||
          (route.parts.2.parts.2.parts.1.asNat == 2))))

def timingPermitted (timing : Checked Timing) : Bool :=
  decide (1 ≤ timing.parts.2.parts.2.parts.1.asNat) &&
    (decide (timing.parts.2.parts.2.parts.1.asNat ≤ 30000) &&
      ((!DomainAuthority.truth timing.parts.2.parts.2.parts.2) &&
        decide (timing.parts.2.parts.1.asNat + 1 ≤
          childDeadline timing.parts.1.asNat timing.parts.2.parts.1.asNat
            timing.parts.2.parts.2.parts.1.asNat)))

/-- Independent arithmetic decision, with no external-success predicate. -/
def dispatchDecision (input : Checked Request) : Checked .nat :=
  let admission := input.parts.2.parts.2.parts.2
  .nat (if DomainAuthority.permitted input.parts.1 &&
      (routePermitted input.parts.2.parts.1 &&
        (timingPermitted input.parts.2.parts.2.parts.1 &&
          !DomainAuthority.truth admission.parts.2.parts.2)) then
    if admission.parts.1.asNat + 1 ≤ 8 then 1
    else if (admission.parts.1.asNat == 8) &&
      decide (admission.parts.2.parts.1.asNat + 1 ≤ 16) then 2 else 0
    else 0)

theorem dispatch_spec (input : Checked Request) :
    dispatch.meaning input = dispatchDecision input := by
  unfold dispatch
  rw [dispatchCalculation.function_spec]
  simp only [dispatchCalculation, dispatchDecision, routePermitted, timingPermitted,
    choose, conjunction, disjunction, negation, currentAuthority,
    equalNat, atMost, boundedNat, plus, natural, constant, flag, inputVar, fst, snd,
    Environment.cons, Checked.asNat_nat, DomainAuthority.truth_boolean,
    decide_eq_true_eq, ← timing_gate, nat_if] <;> rfl

theorem authorization_denial (input : Checked Request)
    (denied : DomainAuthority.permitted input.parts.1 = false) :
    dispatch.meaning input = .nat 0 := by
  rw [dispatch_spec]
  simp [dispatchDecision, denied]

theorem fixed_origin_denial (input : Checked Request)
    (mismatch : input.parts.2.parts.1.parts.1.parts.1.asNat ≠
      input.parts.2.parts.1.parts.1.parts.2.asNat) :
    dispatch.meaning input = .nat 0 := by
  rw [dispatch_spec]
  simp [dispatchDecision, routePermitted, mismatch]

theorem fixed_path_denial (input : Checked Request)
    (mismatch : input.parts.2.parts.1.parts.2.parts.1.parts.1.asNat ≠
      input.parts.2.parts.1.parts.2.parts.1.parts.2.asNat) :
    dispatch.meaning input = .nat 0 := by
  rw [dispatch_spec]
  simp [dispatchDecision, routePermitted, mismatch]

theorem fixed_method_denial (input : Checked Request)
    (mismatch : input.parts.2.parts.1.parts.2.parts.2.parts.1.asNat ≠
      input.parts.2.parts.1.parts.2.parts.2.parts.2.asNat) :
    dispatch.meaning input = .nat 0 := by
  rw [dispatch_spec]
  simp [dispatchDecision, routePermitted, mismatch]

theorem closed_circuit_denial (input : Checked Request)
    (closed : DomainAuthority.truth input.parts.2.parts.2.parts.2.parts.2.parts.2 = true) :
    dispatch.meaning input = .nat 0 := by
  rw [dispatch_spec]
  simp [dispatchDecision, closed]

/-- Source clients have exactly two GET attempts and one POST attempt. HEAD is
    a separate readiness/generic-adapter method; its supplied budget may be one. -/
def sourceAttempts (method : Nat) : Nat := if method == 0 then 2 else 1

def attemptsCalculation : Calculation [.nat] .nat :=
  choose (equalNat (inputVar .zero) (natural 0)) (natural 2) (natural 1)
def attempts : PureFunction .nat .nat := attemptsCalculation.function

theorem attempts_spec (method : Checked .nat) :
    attempts.meaning method = .nat (sourceAttempts method.asNat) := by
  unfold attempts
  rw [attemptsCalculation.function_spec]
  simp only [attemptsCalculation, sourceAttempts, choose, equalNat, inputVar, natural,
    constant, Environment.cons, Checked.asNat_nat, DomainAuthority.truth_boolean, nat_if]

theorem get_two_attempts : attempts.meaning (.nat 0) = .nat 2 := rfl
theorem post_one_attempt : attempts.meaning (.nat 2) = .nat 1 := rfl

/-- Unknown is the only retryable observation, and only GET/HEAD are repeatable.
    Budget is total dispatch count, not remaining retries. -/
def retryDecision (method maximum used event : Nat) : Bool :=
  ((method == 0) || (method == 1)) && ((event == 2) && decide (used + 1 ≤ maximum))

def retryCalculation : Calculation [Retry] .boolean :=
  let r := inputVar (a := Retry) .zero
  conjunction (disjunction (equalNat r.fst (natural 0)) (equalNat r.fst (natural 1)))
    (conjunction (equalNat r.snd.snd.snd (natural 2))
      (atMost (plus r.snd.snd.fst (natural 1)) r.snd.fst))

def retry : PureFunction Retry .boolean := retryCalculation.function

theorem retry_spec (r : Checked Retry) :
    retry.meaning r = boolean (retryDecision r.parts.1.asNat r.parts.2.parts.1.asNat
      r.parts.2.parts.2.parts.1.asNat r.parts.2.parts.2.parts.2.asNat) := by
  unfold retry
  rw [retryCalculation.function_spec]
  simp only [retryCalculation, conjunction, disjunction, choose, equalNat, atMost,
    plus, natural, constant, flag, inputVar, fst, snd, Environment.cons,
    Checked.parts_pair, Checked.asNat_nat, DomainAuthority.truth_boolean, retryDecision]

theorem post_never_retried (maximum used event : Nat) :
    retryDecision 2 maximum used event = false := rfl

theorem retry_only_unknown (method maximum used event : Nat)
    (allowed : retryDecision method maximum used event = true) : event = 2 := by
  simp only [retryDecision, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at allowed
  exact allowed.2.1

theorem exhausted_not_retried (method maximum used event : Nat) (spent : maximum ≤ used) :
    retryDecision method maximum used event = false := by
  have h : ¬ used + 1 ≤ maximum := by omega
  simp [retryDecision, h]

theorem unknown_get_retry : retryDecision 0 2 1 2 = true := rfl
theorem unknown_head_retry : retryDecision 1 2 1 2 = true := rfl
theorem second_get_exhausted : retryDecision 0 2 2 2 = false := rfl

/-- The bit records possible remote effect, not proof of success. It can never
    be cleared by cancellation, deadline, invalid bytes, status, or any event. -/
def possibleEffect (previous : Bool) (event : Nat) : Bool := (event == 0) || previous

def lifecyclePhase (previous : Bool) (method maximum used event : Nat) : Nat :=
  if event == 0 then 1
  else if previous then
    if event == 1 then 2
    else if retryDecision method maximum used event then 3 else 4
  else 0

def transitionCalculation : Calculation [Transition] State :=
  let input := inputVar (a := Transition) .zero
  let old := input.fst.snd
  let r := input.snd
  let event := r.snd.snd.snd
  let isDispatch := equalNat event (natural 0)
  let canRetry := conjunction
    (disjunction (equalNat r.fst (natural 0)) (equalNat r.fst (natural 1)))
    (conjunction (equalNat event (natural 2))
      (atMost (plus r.snd.snd.fst (natural 1)) r.snd.fst))
  tuple (choose isDispatch (natural 1)
    (choose old (choose (equalNat event (natural 1)) (natural 2)
      (choose canRetry (natural 3) (natural 4))) (natural 0)))
    (disjunction isDispatch old)

def transition : PureFunction Transition State := transitionCalculation.function

def transitionDecision (input : Checked Transition) : Checked State :=
  let r := input.parts.2
  let old := DomainAuthority.truth input.parts.1.parts.2
  .pair (.nat (lifecyclePhase old r.parts.1.asNat r.parts.2.parts.1.asNat
    r.parts.2.parts.2.parts.1.asNat r.parts.2.parts.2.parts.2.asNat))
    (boolean (possibleEffect old r.parts.2.parts.2.parts.2.asNat))

theorem transition_spec (input : Checked Transition) :
    transition.meaning input = transitionDecision input := by
  unfold transition
  rw [transitionCalculation.function_spec]
  simp only [transitionCalculation, transitionDecision, lifecyclePhase, possibleEffect,
    retryDecision, tuple, choose, disjunction, conjunction, equalNat, atMost, plus,
    natural, constant, flag, inputVar, fst, snd, Environment.cons, Checked.parts_pair,
    Checked.asNat_nat, DomainAuthority.truth_boolean, nat_if] <;> rfl

theorem possible_effect_persistent (event : Nat) : possibleEffect true event = true := by
  simp [possibleEffect]

theorem transition_possible_effect_persistent (input : Checked Transition)
    (possible : DomainAuthority.truth input.parts.1.parts.2 = true) :
    DomainAuthority.truth (transition.meaning input).parts.2 = true := by
  rw [transition_spec]
  simp [transitionDecision, Checked.parts_pair, DomainAuthority.truth_boolean,
    possibleEffect, possible] <;> rfl

theorem no_retry_after_other_outcome (method maximum used event : Nat) (other : event ≠ 2) :
    retryDecision method maximum used event = false := by
  simp [retryDecision, other]

theorem saturated_queue_denial (input : Checked Request)
    (full : input.parts.2.parts.2.parts.2.parts.1.asNat = 8)
    (waiters : 16 ≤ input.parts.2.parts.2.parts.2.parts.2.parts.1.asNat) :
    dispatch.meaning input = .nat 0 := by
  have cannotWait : ¬ input.parts.2.parts.2.parts.2.parts.2.parts.1.asNat + 1 ≤ 16 := by omega
  rw [dispatch_spec]
  simp [dispatchDecision, full, cannotWait]

theorem dispatched_unknown : lifecyclePhase false 0 2 1 0 = 1 := rfl
theorem no_dispatch_no_effect (event : Nat) (notDispatch : event ≠ 0) :
    possibleEffect false event = false := by simp [possibleEffect, notDispatch]
theorem response_received : lifecyclePhase true 0 2 1 1 = 2 := rfl
theorem unknown_retry_permitted : lifecyclePhase true 0 2 1 2 = 3 := rfl
theorem unknown_post_exhausted : lifecyclePhase true 2 1 1 2 = 4 := rfl
theorem cancellation_not_no_effect : possibleEffect true 3 = true := rfl
theorem deadline_not_no_effect : possibleEffect true 4 = true := rfl
theorem invalid_response_not_no_effect : possibleEffect true 5 = true := rfl
theorem remote_status_not_no_effect : possibleEffect true 6 = true := rfl

/-- Authorization is checked before a dispatch decision. Revocation after that
    decision does not cancel an already dispatched remote operation. Blocking
    syscall interruption, TLS, DNS pinning, schema checking and exact correlation
    preservation remain native premises. Credits here are not wall-clock time. -/
def definition : Module.Definition (PureFunction Transition State) :=
  ⟨⟨"domain.client.lifecycle", 1⟩, transition⟩
def specification : Module.Specification (PureFunction Transition State) :=
  ⟨definition.identity, fun implementation =>
    ∀ input, implementation.meaning input = transitionDecision input⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => transition_spec⟩
def client : PureFunction Transition State :=
  (Module.importDefinition definition specification certificate True.intro).val

theorem client_spec (input : Checked Transition) :
    client.meaning input = transitionDecision input :=
  Module.import_sound definition specification certificate True.intro input

theorem client_executes (input : Checked Transition) (world : World [] .unit) :
    evaluate (client.steps input + extraSteps) (client.cells input + extraCells)
      client.code (Environment.empty.cons input) world =
      .success (transitionDecision input) world extraSteps extraCells := by
  rw [← client_spec input]
  exact client.executes input world

def dispatchDefinition : Module.Definition (PureFunction Request .nat) :=
  ⟨⟨"domain.client.dispatch", 1⟩, dispatch⟩
def dispatchSpecification : Module.Specification (PureFunction Request .nat) :=
  ⟨dispatchDefinition.identity, fun implementation =>
    ∀ input, implementation.meaning input = dispatchDecision input⟩
theorem dispatchCertificate : Module.Certificate True dispatchSpecification dispatchDefinition :=
  ⟨fun _ => dispatch_spec⟩
def dispatchClient : PureFunction Request .nat :=
  (Module.importDefinition dispatchDefinition dispatchSpecification dispatchCertificate True.intro).val

theorem dispatchClient_spec (input : Checked Request) :
    dispatchClient.meaning input = dispatchDecision input :=
  Module.import_sound dispatchDefinition dispatchSpecification dispatchCertificate True.intro input

end Ral.DomainClientPolicy
