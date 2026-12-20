import Std

/-!
Abstract composition model ONLY. A committed effect and its audit append
are one constructor; an aborted effect and historical replay preserve both.
The native SQLite transaction, parser, verifier, lowering, identity provenance,
collector and durable storage are NOT proved to refine these constructors.
In particular, a DB administrator is outside the model's allowed operations.
-/
namespace Observability

structure Store (State Audit : Type) where
  state : State
  audit : List Audit

inductive Outcome (Result : Type) where
  | committed : Result → Outcome Result
  | aborted : Outcome Result
  | replay : Result → Outcome Result

variable {State Audit Result : Type}

-- The optional collector can fail independently. Crucially it has no branch
-- that can turn a committed effect into an aborted effect or vice versa.
def execute (step : State → Option (State × Audit × Result))
    (before : Store State Audit) (_collectorAvailable : Bool) :
    Store State Audit × Outcome Result :=
  match step before.state with
  | none => (before, .aborted)
  | some (next, entry, result) =>
      ({ state := next, audit := before.audit ++ [entry] }, .committed result)

def historical (before : Store State Audit) (result : Result) :
    Store State Audit × Outcome Result :=
  (before, .replay result)

theorem optional_collector_cannot_change_business_outcome
    (step : State → Option (State × Audit × Result))
    (before : Store State Audit) :
    execute step before true = execute step before false := by
  rfl

theorem rejected_effect_has_no_audit
    (step : State → Option (State × Audit × Result))
    (before : Store State Audit) (collector : Bool)
    (rejected : step before.state = none) :
    execute step before collector = (before, .aborted) := by
  simp [execute, rejected]

theorem fresh_effect_and_audit_commit_together
    (step : State → Option (State × Audit × Result))
    (before : Store State Audit) (collector : Bool)
    (next : State) (entry : Audit) (result : Result)
    (fresh : step before.state = some (next, entry, result)) :
    execute step before collector =
      ({ state := next, audit := before.audit ++ [entry] }, .committed result) := by
  simp [execute, fresh]

theorem replay_does_not_append_effect_audit
    (before : Store State Audit) (historicalResult : Result) :
    (historical before historicalResult).1 = before ∧
    (historical before historicalResult).2 = .replay historicalResult := by
  constructor <;> rfl

end Observability
