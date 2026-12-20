import Keyed

/-!
Composition of the abstract atomic keyed protocol with authorization for an
existing owned row. The caller supplies the authenticated subject; its origin
and the Rust/SQLite/compiler implementation are not proved here. `serve` checks
current-row ownership before even invoking `Keyed.applyAtomic`, including its
ledger replay branch. `stableOwner` is an explicit transition premise, NOT an
assumed property of generated callbacks. Missing-row and create semantics are
outside this existing-row model. This is not a native refinement proof.
-/

namespace OwnedKeyed

structure Row (Owner Value : Type) where
  owner : Owner
  value : Value

inductive Operation (Key Identity : Type) where
  | read
  | keyed (key : Key) (request : Identity)

inductive Response (Owner Value Result : Type) where
  | forbidden
  | row (value : Row Owner Value)
  | keyed (outcome : Keyed.Outcome Result)

variable {Key Identity Owner Value Result : Type}
variable [DecidableEq Key] [DecidableEq Identity] [DecidableEq Owner]

abbrev Store (Key Identity Owner Value Result : Type) :=
  Keyed.Durable Key Identity (Row Owner Value) Result

-- Only these constructors expose a current row or a historical/fresh result.
def Response.exposedRow : Response Owner Value Result → Option (Row Owner Value)
  | .row payload => some payload
  | _ => none

def Response.exposedResult : Response Owner Value Result → Option Result
  | .keyed (.fresh result) => some result
  | .keyed (.replay result) => some result
  | _ => none

-- Auth is deliberately outside the ledger dispatcher: moving it into the
-- fresh-transition callback would leave the replay branch unprotected.
def serve (step : Row Owner Value → Identity → Option (Row Owner Value × Result))
    (before : Store Key Identity Owner Value Result) (subject : Owner)
    (operation : Operation Key Identity) :
    Store Key Identity Owner Value Result × Response Owner Value Result :=
  if subject = before.state.owner then
    match operation with
    | .read => (before, .row before.state)
    | .keyed key request =>
      let applied := Keyed.applyAtomic step before key request
      (applied.1, .keyed applied.2)
  else (before, .forbidden)

theorem unauthorized_no_row_no_result_no_change
    (step : Row Owner Value → Identity → Option (Row Owner Value × Result))
    (before : Store Key Identity Owner Value Result) (subject : Owner)
    (operation : Operation Key Identity)
    (unauthorized : subject ≠ before.state.owner) :
    (serve step before subject operation).1 = before ∧
    (serve step before subject operation).2.exposedRow = none ∧
    (serve step before subject operation).2.exposedResult = none := by
  simp [serve, unauthorized, Response.exposedRow, Response.exposedResult]

theorem unauthorized_ledger_unchanged
    (step : Row Owner Value → Identity → Option (Row Owner Value × Result))
    (before : Store Key Identity Owner Value Result) (subject : Owner)
    (operation : Operation Key Identity) (observed : Key)
    (unauthorized : subject ≠ before.state.owner) :
    (serve step before subject operation).1.ledger observed = before.ledger observed := by
  simp [serve, unauthorized]

theorem authorized_replay_keeps_current_state_and_historical_result
    (step : Row Owner Value → Identity → Option (Row Owner Value × Result))
    (before : Store Key Identity Owner Value Result) (subject : Owner)
    (key : Key) (request : Identity) (historical : Result)
    (authorized : subject = before.state.owner)
    (recorded : before.ledger key = some ⟨request, historical⟩) :
    serve step before subject (.keyed key request) =
      (before, .keyed (.replay historical)) := by
  simp [serve, authorized, Keyed.identical_replay step before key request historical recorded]

-- Immutability is conditional on every accepted business transition preserving
-- the owner; ledger replay and rejected/conflicting requests cannot alter it.
def StableOwner
    (step : Row Owner Value → Identity → Option (Row Owner Value × Result)) : Prop :=
  ∀ (row : Row Owner Value) (request : Identity) (next : Row Owner Value)
    (result : Result), step row request = some (next, result) → next.owner = row.owner

theorem atomic_preserves_owner
    (step : Row Owner Value → Identity → Option (Row Owner Value × Result))
    (stable : StableOwner step)
    (before : Store Key Identity Owner Value Result) (key : Key) (request : Identity) :
    (Keyed.applyAtomic step before key request).1.state.owner = before.state.owner := by
  cases lookup : before.ledger key with
  | some old =>
    by_cases same : old.request = request
    · simp [Keyed.applyAtomic, lookup, same]
    · simp [Keyed.applyAtomic, lookup, same]
  | none =>
    cases accepted : step before.state request with
    | none => simp [Keyed.applyAtomic, lookup, accepted]
    | some pair =>
      rcases pair with ⟨next, result⟩
      simpa [Keyed.applyAtomic, lookup, accepted, Keyed.commit] using
        (stable before.state request next result accepted)

theorem serve_preserves_owner
    (step : Row Owner Value → Identity → Option (Row Owner Value × Result))
    (stable : StableOwner step)
    (before : Store Key Identity Owner Value Result) (subject : Owner)
    (operation : Operation Key Identity) :
    (serve step before subject operation).1.state.owner = before.state.owner := by
  by_cases authorized : subject = before.state.owner
  · cases operation with
    | read => simp [serve, authorized]
    | keyed key request =>
      simpa [serve, authorized] using atomic_preserves_owner step stable before key request
  · simp [serve, authorized]

-- Concrete negative witness: replay-first dispatch exposes result 99 to owner
-- 2 even though the current row belongs to owner 1. No state change occurs,
-- so a no-mutation check ALONE would miss this authorization defect.
def witnessRequest : Keyed.Request String Int := ⟨"reserve", 7⟩

def witness : Store String (Keyed.Request String Int) Nat Nat Nat :=
  { state := ⟨1, 0⟩
    ledger := fun key => if key = "used-key" then some ⟨witnessRequest, 99⟩ else none }

def witnessStep (row : Row Nat Nat) (_ : Keyed.Request String Int) :
    Option (Row Nat Nat × Nat) := some (row, 0)

theorem replay_before_authorization_leaks_historical_result :
    Keyed.applyAtomic witnessStep witness "used-key" witnessRequest =
      (witness, .replay 99) ∧
    serve witnessStep witness 2 (.keyed "used-key" witnessRequest) =
      (witness, .forbidden) := by
  constructor
  · apply Keyed.identical_replay
    simp [witness]
  · simp [serve, witness]

#print axioms unauthorized_no_row_no_result_no_change
#print axioms unauthorized_ledger_unchanged
#print axioms authorized_replay_keeps_current_state_and_historical_result
#print axioms atomic_preserves_owner
#print axioms serve_preserves_owner
#print axioms replay_before_authorization_leaks_historical_result

end OwnedKeyed
