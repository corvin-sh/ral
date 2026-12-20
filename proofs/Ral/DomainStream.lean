import Ral.LibraryArithmetic
import Ral.Module

namespace Ral.DomainStream

open PureTerm

/-- Logical byte accounting, not fixed-cost or fixed-width production arithmetic.
    Status tags are checked by every operation; arbitrary other Nat tags fail closed.
    0 acquired, 1 open, 2 source EOF, 3 completed, 4 cancelled, 5 failed,
    6 outcome unknown, 7 explicitly closed, 8 WriteZero. Tags 3..8 consume ownership. -/
structure Snapshot where
  read : Nat
  pending : Nat
  accepted : Nat
  status : Nat
  deriving DecidableEq, Repr

def stateTy : Ty := .product .nat (.product .nat (.product .nat .nat))
def inputTy : Ty := .product stateTy .nat
/-- Rejections retain the entire accounting snapshot. -/
def resultTy : Ty := .sum (.product .nat stateTy) stateTy

def encode (s : Snapshot) : Checked stateTy :=
  .pair (.nat s.read) (.pair (.nat s.pending) (.pair (.nat s.accepted) (.nat s.status)))

def decode (s : Checked stateTy) : Snapshot :=
  ⟨s.parts.1.asNat, s.parts.2.parts.1.asNat,
    s.parts.2.parts.2.parts.1.asNat, s.parts.2.parts.2.parts.2.asNat⟩

@[simp] theorem decode_encode (s : Snapshot) : decode (encode s) = s := by
  cases s; rfl

inductive Outcome where
  | rejected (reason : Nat) (unchanged : Snapshot)
  | advanced (next : Snapshot)
  deriving DecidableEq, Repr

def encodeOutcome : Outcome → Checked resultTy
  | .rejected reason s => .left (.pair (.nat reason) (encode s))
  | .advanced s => .right (encode s)

/-- Exact rejection codes: not-acquired, not-open, pending-input, not-writable,
    no-pending-output, over-acceptance, not-EOF, not-drained, not-live.
    WriteZero is a terminal failure, not a rejection or successful completion. -/
def notAcquired := 0
def notOpen := 1
def pendingInput := 2
def notWritable := 3
def noPending := 4
def overAcceptance := 5
def notEOF := 6
def notDrained := 7
def notLive := 8

inductive Operation where
  | «open» | read | accept | flushSuccess | flushFailure | cancel
  | sourceFailure | sinkFailure | sinkUnknown | transportClosed | close
  deriving DecidableEq, Repr

def active (s : Snapshot) : Prop := s.status = 1 ∨ s.status = 2
instance (s : Snapshot) : Decidable (active s) := inferInstanceAs (Decidable (_ ∨ _))

def live (s : Snapshot) : Prop := s.status = 0 ∨ active s
instance (s : Snapshot) : Decidable (live s) := inferInstanceAs (Decidable (_ ∨ _))

def terminal (s : Snapshot) : Prop := 3 ≤ s.status

def conserved (s : Snapshot) : Prop := s.read = s.pending + s.accepted

def acquired : Snapshot := ⟨0, 0, 0, 0⟩

def terminate (s : Snapshot) (status : Nat) : Outcome :=
  if active s then .advanced { s with status := status } else .rejected notLive s

/-- Observations are supplied by the adapter, not performed by this pure machine.
    In particular `flushSuccess` means an observed successful flush, not just EOF. -/
def transition (op : Operation) (s : Snapshot) (n : Nat) : Outcome :=
  match op with
  | .open => if s.status = 0 then .advanced { s with status := 1 }
      else .rejected notAcquired s
  | .read => if s.status = 1 then
      if s.pending = 0 then
        if n = 0 then .advanced { s with status := 2 }
        else .advanced { s with read := s.read + n, pending := s.pending + n }
      else .rejected pendingInput s
    else .rejected notOpen s
  | .accept => if active s then
      if s.pending = 0 then .rejected noPending s
      else if n = 0 then .advanced { s with status := 8 }
      else if n ≤ s.pending then
        .advanced { s with pending := s.pending - n, accepted := s.accepted + n }
      else .rejected overAcceptance s
    else .rejected notWritable s
  | .flushSuccess => if s.status = 2 then
      if s.pending = 0 then .advanced { s with status := 3 }
      else .rejected notDrained s
    else .rejected notEOF s
  | .flushFailure => if s.status = 2 then
      if s.pending = 0 then .advanced { s with status := 5 }
      else .rejected notDrained s
    else .rejected notEOF s
  | .cancel => terminate s 4
  | .sourceFailure => terminate s 5
  | .sinkFailure => terminate s 5
  | .sinkUnknown => terminate s 6
  | .transportClosed => terminate s 6
  | .close => if live s then .advanced { s with status := 7 }
      else .rejected notLive s

/- The following combinators construct ordinary P0 terms. Their semantic lemmas
   are universal over Checked inputs, including inconsistent counters/unknown tags. -/
private def constant (v : Checked b) : PureFunction a b := (literal v).toFunction
private def fork (f : PureFunction a b) (g : PureFunction a c) : PureFunction a (.product b c) :=
  (pair (call f (ref .zero)) (call g (ref .zero))).toFunction
private def choose (test : PureFunction a .boolean) (yes no : PureFunction a b) : PureFunction a b :=
  (cases (call test (ref .zero))
    (call yes (ref (.successor .zero)))
    (call no (ref (.successor .zero)))).toFunction

@[simp] private theorem constant_spec (v : Checked b) (x : Checked a) :
    (constant v).meaning x = v := rfl
@[simp] private theorem fork_spec (f : PureFunction a b) (g : PureFunction a c) (x : Checked a) :
    (fork f g).meaning x = .pair (f.meaning x) (g.meaning x) := rfl
set_option backward.isDefEq.respectTransparency.types false in
private theorem choose_spec (test : PureFunction a .boolean) (yes no : PureFunction a b)
    (x : Checked a) (p : Prop) [Decidable p]
    (h : test.meaning x = Library.boolean (decide p)) :
    (choose test yes no).meaning x = if p then yes.meaning x else no.meaning x := by
  simp only [choose, toFunction_meaning, cases_value]
  simp only [call_value, ref_value, Environment.cons]
  rw [h]
  by_cases hp : p <;> simp [hp, Library.boolean, Checked.branch_left, Checked.branch_right]

private def readCount : PureFunction inputTy .nat := (first (first (ref .zero))).toFunction
private def pendingCount : PureFunction inputTy .nat := (first (second (first (ref .zero)))).toFunction
private def acceptedCount : PureFunction inputTy .nat := (first (second (second (first (ref .zero))))).toFunction
private def statusCode : PureFunction inputTy .nat := (second (second (second (first (ref .zero))))).toFunction
private def amount : PureFunction inputTy .nat := (second (ref .zero)).toFunction
private def number (n : Nat) : PureFunction inputTy .nat := constant (.nat n)
private def eqNumber (f : PureFunction inputTy .nat) (n : Nat) : PureFunction inputTy .boolean :=
  (fork f (number n)).compose Library.equal
private def leNumber (f g : PureFunction inputTy .nat) : PureFunction inputTy .boolean :=
  (fork f g).compose Library.lessEqual
private def sumNumber (f g : PureFunction inputTy .nat) : PureFunction inputTy .nat :=
  (fork f g).compose Library.add
private def subNumber (f g : PureFunction inputTy .nat) : PureFunction inputTy .nat :=
  (fork f g).compose Library.subtract
private def state (r p a s : PureFunction inputTy .nat) : PureFunction inputTy stateTy :=
  fork r (fork p (fork a s))
private def unchanged := state readCount pendingCount acceptedCount statusCode
private def setStatus (status : Nat) := state readCount pendingCount acceptedCount (number status)
private def advance (f : PureFunction inputTy stateTy) : PureFunction inputTy resultTy :=
  (right (call f (ref .zero))).toFunction
private def reject (reason : Nat) : PureFunction inputTy resultTy :=
  (left (pair (literal (.nat reason)) (call unchanged (ref .zero)))).toFunction
private def whenStatus (status : Nat) (yes no : PureFunction inputTy resultTy) :=
  choose (eqNumber statusCode status) yes no
private def whenActive (yes no : PureFunction inputTy resultTy) :=
  whenStatus 1 yes (whenStatus 2 yes no)
private def terminateCode (status : Nat) :=
  whenActive (advance (setStatus status)) (reject notLive)
private def flushCode (status : Nat) :=
  whenStatus 2
    (choose (eqNumber pendingCount 0) (advance (setStatus status)) (reject notDrained))
    (reject notEOF)

/-- Executable, certified P0 operations; no host operation or alternate evaluator. -/
def implementation : Operation → PureFunction inputTy resultTy
  | .open => whenStatus 0 (advance (setStatus 1)) (reject notAcquired)
  | .read => whenStatus 1
      (choose (eqNumber pendingCount 0)
        (choose (eqNumber amount 0) (advance (setStatus 2))
          (advance (state (sumNumber readCount amount) (sumNumber pendingCount amount)
            acceptedCount statusCode)))
        (reject pendingInput))
      (reject notOpen)
  | .accept => whenActive
      (choose (eqNumber pendingCount 0) (reject noPending)
        (choose (eqNumber amount 0) (advance (setStatus 8))
          (choose (leNumber amount pendingCount)
            (advance (state readCount (subNumber pendingCount amount)
              (sumNumber acceptedCount amount) statusCode))
            (reject overAcceptance))))
      (reject notWritable)
  | .flushSuccess => flushCode 3
  | .flushFailure => flushCode 5
  | .cancel => terminateCode 4
  | .sourceFailure => terminateCode 5
  | .sinkFailure => terminateCode 5
  | .sinkUnknown => terminateCode 6
  | .transportClosed => terminateCode 6
  | .close => whenStatus 0 (advance (setStatus 7))
      (whenActive (advance (setStatus 7)) (reject notLive))

private theorem nat_eta (x : Checked .nat) : Checked.nat x.asNat = x := by
  obtain ⟨v, h⟩ := x; cases h; rfl

@[simp] private theorem readCount_spec (x : Checked inputTy) :
    readCount.meaning x = .nat (decode x.parts.1).read := (nat_eta _).symm
@[simp] private theorem pendingCount_spec (x : Checked inputTy) :
    pendingCount.meaning x = .nat (decode x.parts.1).pending := (nat_eta _).symm
@[simp] private theorem acceptedCount_spec (x : Checked inputTy) :
    acceptedCount.meaning x = .nat (decode x.parts.1).accepted := (nat_eta _).symm
@[simp] private theorem statusCode_spec (x : Checked inputTy) :
    statusCode.meaning x = .nat (decode x.parts.1).status := (nat_eta _).symm
@[simp] private theorem amount_spec (x : Checked inputTy) :
    amount.meaning x = .nat x.parts.2.asNat := (nat_eta _).symm

private theorem eqNumber_spec (f : PureFunction inputTy .nat) (n : Nat) (x : Checked inputTy) :
    (eqNumber f n).meaning x = Library.boolean (decide ((f.meaning x).asNat = n)) := by
  simp only [eqNumber, PureFunction.compose_meaning, fork_spec, number, constant_spec]
  have compare : ((f.meaning x).asNat == n) = decide ((f.meaning x).asNat = n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
  simpa only [nat_eta, compare] using Library.equal_spec (f.meaning x).asNat n

@[simp] private theorem choose_eq (f : PureFunction inputTy .nat) (n : Nat)
    (yes no : PureFunction inputTy b) (x : Checked inputTy) :
    (choose (eqNumber f n) yes no).meaning x =
      if (f.meaning x).asNat = n then yes.meaning x else no.meaning x :=
  choose_spec _ _ _ _ _ (eqNumber_spec _ _ _)

@[simp] private theorem choose_le (f g : PureFunction inputTy .nat)
    (yes no : PureFunction inputTy b) (x : Checked inputTy) :
    (choose (leNumber f g) yes no).meaning x =
      if (f.meaning x).asNat ≤ (g.meaning x).asNat then yes.meaning x else no.meaning x := by
  apply choose_spec
  simp only [leNumber, PureFunction.compose_meaning, fork_spec]
  simpa only [nat_eta] using Library.lessEqual_spec (f.meaning x).asNat (g.meaning x).asNat

@[simp] private theorem sumNumber_spec (f g : PureFunction inputTy .nat) (x : Checked inputTy) :
    (sumNumber f g).meaning x = .nat ((f.meaning x).asNat + (g.meaning x).asNat) := by
  simp only [sumNumber, PureFunction.compose_meaning, fork_spec]
  simpa only [nat_eta] using Library.add_spec (f.meaning x).asNat (g.meaning x).asNat
@[simp] private theorem subNumber_spec (f g : PureFunction inputTy .nat) (x : Checked inputTy) :
    (subNumber f g).meaning x = .nat ((f.meaning x).asNat - (g.meaning x).asNat) := by
  simp only [subNumber, PureFunction.compose_meaning, fork_spec]
  simpa only [nat_eta] using Library.subtract_spec (f.meaning x).asNat (g.meaning x).asNat

@[simp] private theorem advance_spec (f : PureFunction inputTy stateTy) (x : Checked inputTy) :
    (advance f).meaning x = Checked.right (f.meaning x) := rfl
@[simp] private theorem reject_spec (reason : Nat) (x : Checked inputTy) :
    (reject reason).meaning x = encodeOutcome (.rejected reason (decode x.parts.1)) := by
  change Checked.left (Checked.pair (.nat reason) (unchanged.meaning x)) = _
  simp only [unchanged, state, fork_spec, readCount_spec, pendingCount_spec,
    acceptedCount_spec, statusCode_spec, encodeOutcome, encode]

private theorem whenActive_spec (yes no : PureFunction inputTy resultTy) (x : Checked inputTy) :
    (whenActive yes no).meaning x =
      if active (decode x.parts.1) then yes.meaning x else no.meaning x := by
  simp only [whenActive, whenStatus, choose_eq, statusCode_spec, Checked.asNat_nat]
  by_cases h1 : (decode x.parts.1).status = 1 <;>
    by_cases h2 : (decode x.parts.1).status = 2 <;>
    simp [active, h1, h2]

private theorem encodeOutcome_if (p : Prop) [Decidable p] (yes no : Outcome) :
    encodeOutcome (if p then yes else no) =
      if p then encodeOutcome yes else encodeOutcome no := by
  by_cases h : p <;> simp [h]

set_option backward.isDefEq.respectTransparency.types false in
/-- Universal specification on arbitrary checked inputs; conservation is not
    assumed here. Invalid lifecycle tags are rejected rather than trusted. -/
theorem implementation_spec (op : Operation) (x : Checked inputTy) :
    (implementation op).meaning x =
      encodeOutcome (transition op (decode x.parts.1) x.parts.2.asNat) := by
  cases op <;>
    dsimp only [transition, terminate] <;>
    simp only [implementation, terminateCode, flushCode, whenActive_spec,
      whenStatus, choose_eq, choose_le, advance_spec, reject_spec,
      setStatus, state, fork_spec, number, constant_spec,
      sumNumber_spec, subNumber_spec, readCount_spec, pendingCount_spec,
      acceptedCount_spec, statusCode_spec, amount_spec, Checked.asNat_nat]
  -- Distribute encoding while its head is still present; only then unfold it.
  all_goals simp only [encodeOutcome_if]
  all_goals simp only [encodeOutcome, encode]
  all_goals try rfl
  -- Close uses the disjunction of acquired and active states.
  all_goals
    by_cases h0 : (decode x.parts.1).status = 0 <;>
      by_cases ha : active (decode x.parts.1) <;>
      simp [live, h0, ha]

/-- Actual CEK execution at the function's exact, input-dependent budgets. -/
theorem executes (op : Operation) (x : Checked inputTy) (world : World [] .unit) :
    evaluate ((implementation op).steps x + extraSteps)
      ((implementation op).cells x + extraCells)
      (implementation op).code (Environment.empty.cons x) world =
      .success (encodeOutcome (transition op (decode x.parts.1) x.parts.2.asNat))
        world extraSteps extraCells := by
  rw [← implementation_spec]
  exact (implementation op).executes x world

/-- Every outcome, including a rejected decision, retains a concrete snapshot. -/
def Outcome.snapshot : Outcome → Snapshot
  | .rejected _ s => s
  | .advanced s => s

theorem conservation (op : Operation) (s : Snapshot) (n : Nat) (h : conserved s) :
    conserved (transition op s n).snapshot := by
  cases op <;> dsimp only [transition, terminate]
  -- Four branch levels cover the acceptance guard and its three decisions.
  -- Process all newly created goals at each level, retaining the branch facts.
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals simp_all [Outcome.snapshot, conserved]
  all_goals omega

theorem acquired_conserved : conserved acquired := rfl

/-- The conservation law is attached to the actual object-code result, not
    merely to the host transition model. -/
theorem implementation_conservation (op : Operation) (x : Checked inputTy)
    (h : conserved (decode x.parts.1)) :
    ∃ result, (implementation op).meaning x = encodeOutcome result ∧
      conserved result.snapshot :=
  ⟨transition op (decode x.parts.1) x.parts.2.asNat,
    implementation_spec op x, conservation op _ _ h⟩

theorem read_appends (s : Snapshot) (n : Nat) (opened : s.status = 1)
    (drained : s.pending = 0) (positive : n ≠ 0) :
    transition .read s n = .advanced { s with read := s.read + n, pending := s.pending + n } := by
  simp [transition, opened, drained, positive]

theorem partial_acceptance (s : Snapshot) (n : Nat) (opened : active s)
    (pending : s.pending ≠ 0) (positive : n ≠ 0) (bound : n ≤ s.pending) :
    transition .accept s n =
      .advanced { s with pending := s.pending - n, accepted := s.accepted + n } := by
  simp [transition, opened, pending, positive, bound]

theorem read_pending_rejected (s : Snapshot) (n : Nat) (opened : s.status = 1)
    (pending : s.pending ≠ 0) : transition .read s n = .rejected pendingInput s := by
  simp [transition, opened, pending]

theorem over_acceptance_rejected (s : Snapshot) (n : Nat) (opened : active s)
    (pending : s.pending ≠ 0) (excess : s.pending < n) :
    transition .accept s n = .rejected overAcceptance s := by
  have positive : n ≠ 0 := by omega
  simp [transition, opened, pending, positive, Nat.not_le.mpr excess]

theorem write_zero_is_failure (s : Snapshot) (opened : active s) (pending : s.pending ≠ 0) :
    transition .accept s 0 = .advanced { s with status := 8 } := by
  simp [transition, opened, pending]

theorem completion_iff (s t : Snapshot) (n : Nat) :
    transition .flushSuccess s n = .advanced t ↔
      s.status = 2 ∧ s.pending = 0 ∧ t = { s with status := 3 } := by
  simp only [transition]
  split <;> simp_all
  split <;> simp_all [eq_comm]

theorem eof_is_not_completion (s : Snapshot) (opened : s.status = 1) (drained : s.pending = 0) :
    transition .read s 0 = .advanced { s with status := 2 } := by
  simp [transition, opened, drained]

theorem sink_failure_preserves_counts (s : Snapshot) (n : Nat) (opened : active s) :
    transition .sinkFailure s n = .advanced { s with status := 5 } := by
  simp [transition, terminate, opened]

theorem sink_uncertainty_preserves_counts (s : Snapshot) (n : Nat) (opened : active s) :
    transition .sinkUnknown s n = .advanced { s with status := 6 } := by
  simp [transition, terminate, opened]

/-- The production channel erases producer errors on this path. Observed channel
    close is therefore UNKNOWN, even if all previously observed bytes drained. -/
theorem transport_close_is_unknown (s : Snapshot) (n : Nat) (opened : active s) :
    transition .transportClosed s n = .advanced { s with status := 6 } := by
  simp [transition, terminate, opened]

theorem cancellation_distinct_failure (s : Snapshot) (n : Nat) (opened : active s) :
    transition .cancel s n ≠ transition .sinkFailure s n := by
  simp [transition, terminate, opened]

/-- No decision may reuse consumed ownership: this includes repeated close,
    repeated finish, reads/writes after cancellation/failure, and unknown tags. -/
theorem terminal_no_further_use (op : Operation) (s : Snapshot) (n : Nat) (h : terminal s) :
    ∃ reason, transition op s n = .rejected reason s := by
  have h0 : s.status ≠ 0 := by unfold terminal at h; omega
  have h1 : s.status ≠ 1 := by unfold terminal at h; omega
  have h2 : s.status ≠ 2 := by unfold terminal at h; omega
  cases op <;> simp [transition, terminate, active, live, h0, h1, h2]

theorem close_consumes (s : Snapshot) (n : Nat) (h : live s) :
    transition .close s n = .advanced { s with status := 7 } := by
  simp [transition, h]

theorem double_close_rejected (s : Snapshot) (n : Nat) :
    transition .close { s with status := 7 } n = .rejected notLive { s with status := 7 } := by
  simp [transition, live, active]

/-- These are separate external propositions. The pure certificate below does
    not establish any of them. No syscall-interruption, fairness, concurrency,
    eventual-completion, remote acknowledgement or crash-durability theorem is
    claimed. Failure/cancellation can follow an external effect already made. -/
structure AdapterPremises where
  sourceReadMatchesBytes : Prop
  sinkAcceptanceMatchesReportedPrefix : Prop
  flushObservationMatchesOSResult : Prop
  byteDelivery : Prop
  durableStorage : Prop
  producerErrorsForwarded : Prop
  blockedCallsEventuallyReturn : Prop

abbrev Implementation := Operation → PureFunction inputTy resultTy

def definition : Module.Definition Implementation := ⟨⟨"stream-resource-transitions", 1⟩, implementation⟩
def specification : Module.Specification Implementation :=
  ⟨⟨"stream-resource-exact", 1⟩, fun functions => ∀ op x,
    (functions op).meaning x = encodeOutcome (transition op (decode x.parts.1) x.parts.2.asNat)⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => implementation_spec⟩

def client := Module.importDefinition definition specification certificate True.intro

theorem client_spec (op : Operation) (x : Checked inputTy) :
    (client.val op).meaning x =
      encodeOutcome (transition op (decode x.parts.1) x.parts.2.asNat) :=
  client.property.2 op x

theorem client_conservation (op : Operation) (x : Checked inputTy)
    (h : conserved (decode x.parts.1)) :
    ∃ result, (client.val op).meaning x = encodeOutcome result ∧
      conserved result.snapshot :=
  ⟨transition op (decode x.parts.1) x.parts.2.asNat,
    client_spec op x, conservation op _ _ h⟩

end Ral.DomainStream
