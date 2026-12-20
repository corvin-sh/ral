import Lean.Elab.Tactic.Omega

/-!
Core Lean only: no external packages, custom axioms, or admitted obligations.
This is a sequential, atomic durable-state model, NOT a proof of SQLite, Rust,
the parser, canonical scalar encoding, code generation, or their refinement.
A request identity contains the complete target (table, row, transition) and
all decoded arguments. Implementations must supply exact equality for it.

The ledger is global to the database and never deletes entries. User steps are
pure deterministic partial functions; they have no external effects. An atomic
operation observes one durable state and publishes its entire successor only
at commit. Concurrent implementations must serialize that observation and
publication (e.g. BEGIN IMMEDIATE before lookup); this model does not claim that
unsynchronized read/modify/write is atomic. Outside writers, history deletion,
and restoring old backups are excluded. No termination/liveness claim is made.
-/

namespace Keyed

structure Request (Target Arguments : Type) where
  target : Target
  arguments : Arguments
  deriving DecidableEq, Repr

structure Entry (Identity Result : Type) where
  request : Identity
  result : Result

structure Durable (Key Identity State Result : Type) where
  state : State
  ledger : Key → Option (Entry Identity Result)

inductive Outcome (Result : Type) where
  | fresh (result : Result)
  | replay (result : Result)
  | conflict
  | rejected
  deriving DecidableEq, Repr

variable {Key Identity State Result : Type}
variable [DecidableEq Key] [DecidableEq Identity]

-- The historical result need not equal any later version of the mutable state.
def commit (before : Durable Key Identity State Result) (key : Key)
    (request : Identity) (next : State) (result : Result) :
    Durable Key Identity State Result :=
  { state := next
    ledger := fun candidate =>
      if candidate = key then some ⟨request, result⟩ else before.ledger candidate }

def applyAtomic (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    Durable Key Identity State Result × Outcome Result :=
  match before.ledger key with
  | some old =>
    if old.request = request then (before, .replay old.result)
    else (before, .conflict)
  | none =>
    match step before.state request with
    | none => (before, .rejected)
    | some (next, result) => (commit before key request next result, .fresh result)

theorem fresh_application
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (next : State) (result : Result)
    (absent : before.ledger key = none)
    (accepted : step before.state request = some (next, result)) :
    applyAtomic step before key request =
      (commit before key request next result, .fresh result) ∧
    (commit before key request next result).ledger key = some ⟨request, result⟩ ∧
    (commit before key request next result).state = next := by
  simp [applyAtomic, absent, accepted, commit]

theorem identical_replay
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (result : Result) (recorded : before.ledger key = some ⟨request, result⟩) :
    applyAtomic step before key request = (before, .replay result) := by
  simp [applyAtomic, recorded]

theorem differing_identity_conflicts
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (old : Entry Identity Result) (recorded : before.ledger key = some old)
    (different : old.request ≠ request) :
    applyAtomic step before key request = (before, .conflict) := by
  simp [applyAtomic, recorded, different]

theorem rejected_unchanged
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (absent : before.ledger key = none)
    (rejected : step before.state request = none) :
    applyAtomic step before key request = (before, .rejected) := by
  simp [applyAtomic, absent, rejected]

-- Ledger presence is permanent even across successful operations on other keys.
theorem atomic_preserves_record
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (observed : Key) (entry : Entry Identity Result)
    (present : before.ledger observed = some entry) :
    (applyAtomic step before key request).1.ledger observed = some entry := by
  cases lookup : before.ledger key with
  | some old =>
    by_cases same : old.request = request
    · simpa [applyAtomic, lookup, same] using present
    · simpa [applyAtomic, lookup, same] using present
  | none =>
    cases accepted : step before.state request with
    | none => simpa [applyAtomic, lookup, accepted] using present
    | some pair =>
      rcases pair with ⟨next, result⟩
      by_cases same : observed = key
      · subst observed
        rw [lookup] at present
        cases present
      · simpa [applyAtomic, lookup, accepted, commit, same] using present

-- A key starts with one unit of fresh-commit credit, consumed by insertion.
def credit (durable : Durable Key Identity State Result) (key : Key) : Nat :=
  match durable.ledger key with
  | none => 1
  | some _ => 0

def freshFor (observed key : Key) (outcome : Outcome Result) : Nat :=
  match outcome with
  | .fresh _ => if observed = key then 1 else 0
  | _ => 0

theorem atomic_budget
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (observed : Key) :
    freshFor observed key (applyAtomic step before key request).2 +
      credit (applyAtomic step before key request).1 observed ≤ credit before observed := by
  cases lookup : before.ledger key with
  | some old =>
    by_cases same : old.request = request
    · simp [applyAtomic, lookup, same, freshFor]
    · simp [applyAtomic, lookup, same, freshFor]
  | none =>
    cases accepted : step before.state request with
    | none => simp [applyAtomic, lookup, accepted, freshFor]
    | some pair =>
      rcases pair with ⟨next, result⟩
      by_cases same : observed = key
      · subst observed
        simp [applyAtomic, lookup, accepted, freshFor, credit, commit]
      · simp [applyAtomic, lookup, accepted, freshFor, credit, commit, same]

-- Every event must be the actual deterministic applyAtomic result, rather than
-- an unconstrained or postulated "good" transition. This includes all outcomes.
inductive Trace (step : State → Identity → Option (State × Result)) :
    Durable Key Identity State Result → Durable Key Identity State Result →
      List (Key × Outcome Result) → Prop where
  | nil (durable) : Trace step durable durable []
  | cons {before after final : Durable Key Identity State Result}
      {key : Key} {request : Identity} {outcome : Outcome Result}
      {events : List (Key × Outcome Result)}
      (applied : applyAtomic step before key request = (after, outcome))
      (tail : Trace step after final events) :
      Trace step before final ((key, outcome) :: events)
  -- Ordinary transitions may change application state but never the ledger.
  -- Allowing any next state here is stronger than restricting their guards.
  | ordinary {before final : Durable Key Identity State Result}
      (next : State) {events : List (Key × Outcome Result)}
      (tail : Trace step { before with state := next } final events) :
      Trace step before final events

def committedCount (observed : Key) : List (Key × Outcome Result) → Nat
  | [] => 0
  | (key, outcome) :: rest => freshFor observed key outcome + committedCount observed rest

theorem trace_budget
    (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result}
    {events : List (Key × Outcome Result)}
    (trace : Trace step initial final events) (observed : Key) :
    committedCount observed events + credit final observed ≤ credit initial observed := by
  induction trace with
  | nil durable => simp [committedCount]
  | @cons before after final key request outcome events applied tail ih =>
    have budget := atomic_budget step before key request observed
    rw [applied] at budget
    simp only [Prod.fst, Prod.snd] at budget
    simp only [committedCount]
    omega
  | @ordinary before final next events tail ih =>
    simpa only [credit] using ih

theorem at_most_one_committed_fresh_per_key
    (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result}
    {events : List (Key × Outcome Result)}
    (trace : Trace step initial final events) (observed : Key) :
    committedCount observed events ≤ 1 := by
  have budget := trace_budget step trace observed
  have available : credit initial observed ≤ 1 := by
    cases lookup : initial.ledger observed <;> simp [credit, lookup]
  omega

theorem trace_preserves_history
    (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result}
    {events : List (Key × Outcome Result)}
    (trace : Trace step initial final events) (observed : Key)
    (entry : Entry Identity Result) :
    initial.ledger observed = some entry → final.ledger observed = some entry := by
  induction trace with
  | nil durable => exact fun present => present
  | @cons before after final key request outcome events applied tail ih =>
    intro present
    have preserved := atomic_preserves_record step before key request observed entry present
    rw [applied] at preserved
    exact ih preserved
  | @ordinary before final next events tail ih => exact ih

theorem replay_after_arbitrary_interleaving
    (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result}
    {events : List (Key × Outcome Result)}
    (trace : Trace step initial final events) (key : Key) (request : Identity)
    (historical : Result) (recorded : initial.ledger key = some ⟨request, historical⟩) :
    applyAtomic step final key request = (final, .replay historical) := by
  exact identical_replay step final key request historical
    (trace_preserves_history step trace key ⟨request, historical⟩ recorded)

theorem replay_after_ordinary_state_change
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (next : State)
    (key : Key) (request : Identity) (historical : Result)
    (recorded : before.ledger key = some ⟨request, historical⟩) :
    applyAtomic step { before with state := next } key request =
      ({ before with state := next }, .replay historical) := by
  exact identical_replay step { before with state := next } key request historical recorded

inductive Delivery where
  | normal
  | abortBeforeCommit
  | loseResponseAfterCommit

-- No intermediate SQL state is observable. An aborted transaction publishes
-- nothing; loss of the response does not roll back an already committed state.
def observe (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    Delivery → Durable Key Identity State Result × Option (Outcome Result)
  | .normal =>
    let applied := applyAtomic step before key request
    (applied.1, some applied.2)
  | .abortBeforeCommit => (before, none)
  | .loseResponseAfterCommit => ((applyAtomic step before key request).1, none)

theorem abort_before_commit_unchanged
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    observe step before key request .abortBeforeCommit = (before, none) := rfl

theorem lost_response_retry_is_replay
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (next : State) (result : Result) (absent : before.ledger key = none)
    (accepted : step before.state request = some (next, result)) :
    let durable := (observe step before key request .loseResponseAfterCommit).1
    durable.ledger key = some ⟨request, result⟩ ∧
    applyAtomic step durable key request = (durable, .replay result) := by
  simp only [observe, applyAtomic, absent, accepted]
  constructor
  · simp [commit]
  · apply identical_replay
    simp [commit]

-- Counter instance: the target explicitly includes table, row and transition;
-- the decoded signed delta is part of identity. Integers here are mathematical
-- integers; a bounded machine implementation must reject overflow separately.
abbrev CounterTarget := String × Nat × String
abbrev CounterRequest := Request CounterTarget Int

def counterStep (state : Int) (request : CounterRequest) : Option (Int × Int) :=
  some (state + request.arguments, state + request.arguments)

def emptyCounter (state : Int) : Durable String CounterRequest Int Int :=
  ⟨state, fun _ => none⟩

theorem counter_fresh_delta
    (before : Durable String CounterRequest Int Int) (key : String)
    (request : CounterRequest) (absent : before.ledger key = none) :
    (applyAtomic counterStep before key request).1.state = before.state + request.arguments ∧
    (applyAtomic counterStep before key request).2 = .fresh (before.state + request.arguments) := by
  simp [applyAtomic, absent, counterStep, commit]

def counterExample : CounterRequest := ⟨("counters", 1, "apply"), 7⟩

#eval (applyAtomic counterStep (emptyCounter 10) "example-key" counterExample).2
#eval let first := applyAtomic counterStep (emptyCounter 10) "example-key" counterExample
      (applyAtomic counterStep first.1 "example-key" counterExample).2
#eval let first := applyAtomic counterStep (emptyCounter 10) "example-key" counterExample
      (applyAtomic counterStep first.1 "example-key" { counterExample with arguments := 8 }).2

-- Negative witness for an intentionally NON-atomic protocol: publishing the
-- effect and crashing before recording the receipt leaves a key reusable.
-- This operation is not an applyAtomic execution and violates its assumptions.
def splitEffectWithoutReceipt
    (before : Durable String CounterRequest Int Int) (request : CounterRequest) :
    Durable String CounterRequest Int Int :=
  { before with state := before.state + request.arguments }

theorem split_effect_receipt_double_applies :
    let crashed := splitEffectWithoutReceipt (emptyCounter 10) counterExample
    crashed.state = 17 ∧
    crashed.ledger "example-key" = none ∧
    (applyAtomic counterStep crashed "example-key" counterExample).1.state = 24 ∧
    (applyAtomic counterStep crashed "example-key" counterExample).2 = .fresh 24 := by
  decide

#print axioms fresh_application
#print axioms identical_replay
#print axioms differing_identity_conflicts
#print axioms rejected_unchanged
#print axioms atomic_preserves_record
#print axioms atomic_budget
#print axioms trace_budget
#print axioms at_most_one_committed_fresh_per_key
#print axioms trace_preserves_history
#print axioms replay_after_arbitrary_interleaving
#print axioms replay_after_ordinary_state_change
#print axioms abort_before_commit_unchanged
#print axioms lost_response_retry_is_replay
#print axioms counter_fresh_delta
#print axioms split_effect_receipt_double_applies

end Keyed
