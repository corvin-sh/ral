import Keyed

/-!
Machine-checkable executable semantics for the actual keyed-counter RAL source
fragment: checked i64 expression evaluation, lazy guards, a simultaneous row
assignment, creation, ordinary disable, keyed replay/conflict and loss of a
post-commit response. `Keyed.Trace` is instantiated with `sourceStep`, NOT
with an arbitrary mathematical counter adder. It remains an abstract atomic
store: runtime callback, Rust evaluation, SQL transaction/transport and the
validator's canonical template are NOT proved to refine these definitions.
-/
namespace RalSemantics

structure Row where
  value : Int
  enabled : Bool
  deriving DecidableEq, Repr

inductive Scalar where
  | integer (value : Int)
  | boolean (value : Bool)
  deriving DecidableEq, Repr

inductive Var where | value | enabled | delta

inductive Expr where
  | literal (n : Int)
  | variable (v : Var)
  | add (a b : Expr)
  | sub (a b : Expr)
  | le (a b : Expr)
  | and (a b : Expr)

private def i64 (x : Int) : Option Int :=
  if -(2 ^ 63) ≤ x ∧ x ≤ 2 ^ 63 - 1 then some x else none

-- Failure is an explicit `none`, not a wrapped arithmetic result. `and` is
-- evaluated left to right and never evaluates the RHS when the LHS is false.
def eval : Expr → Row → Int → Option Scalar
  | .literal n, _, _ => (.integer <$> i64 n)
  | .variable .value, row, _ => some (.integer row.value)
  | .variable .enabled, row, _ => some (.boolean row.enabled)
  | .variable .delta, _, delta => some (.integer delta)
  | .add a b, row, delta => do
      let .integer x ← eval a row delta | none
      let .integer y ← eval b row delta | none
      .integer <$> i64 (x + y)
  | .sub a b, row, delta => do
      let .integer x ← eval a row delta | none
      let .integer y ← eval b row delta | none
      .integer <$> i64 (x - y)
  | .le a b, row, delta => do
      let .integer x ← eval a row delta | none
      let .integer y ← eval b row delta | none
      some (.boolean (x ≤ y))
  | .and a b, row, delta => do
      let .boolean x ← eval a row delta | none
      if x then
        let .boolean y ← eval b row delta | none
        some (.boolean y)
      else some (.boolean false)

def valid (row : Row) : Bool :=
  decide (0 ≤ row.value ∧ row.value ≤ 1000000)

def enabledGuard : Expr := .variable .enabled
def roomGuard : Expr :=
  .le (.variable .delta) (.sub (.literal 1000000) (.variable .value))
def addValue : Expr := .add (.variable .value) (.variable .delta)

def evaluateGuards (row : Row) (delta : Int) : Option Unit := do
  let .boolean true ← eval enabledGuard row delta | none
  let .boolean true ← eval roomGuard row delta | none
  some ()

-- The new value is computed from the old row; enabled is preserved. The
-- declared input range, old/new row ranges and intermediate i64 bounds are
-- checked here; the SMT verifier must discharge the corresponding source VCs.
def add (row : Row) (delta : Int) : Option Row := do
  if !valid row || !(decide (0 ≤ delta ∧ delta ≤ 1000000)) then none else
    evaluateGuards row delta
    let .integer next ← eval addValue row delta | none
    let updated := { row with value := next }
    if valid updated then some updated else none

abbrev State := Nat → Option Row
abbrev Request := Keyed.Request (String × Nat × String) (List Int)
abbrev Store := Keyed.Durable String Request State Row

-- One physical row creation; duplicate IDs and invalid rows have no effect.
def create (state : State) (id : Nat) (row : Row) : Option State :=
  if (state id).isSome || !valid row then none
  else some (fun candidate => if candidate = id then some row else state candidate)

-- Ordinary transition; it never touches the ledger. The old-row invariant
-- remains required, even though this particular action changes only enabled.
def disable (state : State) (id : Nat) : Option State := do
  let row ← state id
  if !valid row then none
  else some (fun candidate => if candidate = id then some { row with enabled := false } else state candidate)

-- Exactly the keyed-counter.ral operation, not an unconstrained `step`.
def sourceStep (state : State) (request : Request) : Option (State × Row) := do
  let (table, id, transition) := request.target
  if table != "Counter" || transition != "add" then none else
    let [delta] := request.arguments | none
    let row ← state id
    let updated ← add row delta
    some ((fun candidate => if candidate = id then some updated else state candidate), updated)

def keyed (store : Store) (key : String) (request : Request) :
    Store × Keyed.Outcome Row :=
  Keyed.applyAtomic sourceStep store key request

-- `create` and `ordinary` are specific RAL state transitions. Only the keyed
-- constructor increments the fresh-event count, and only at atomic commit.
inductive SourceTrace : Store → Store → List (String × Keyed.Outcome Row) → Prop where
  | empty (store : Store) : SourceTrace store store []
  | created {before final : Store} {next : State} {id : Nat} {row : Row}
      {events : List (String × Keyed.Outcome Row)}
      (applied : create before.state id row = some next)
      (tail : SourceTrace { before with state := next } final events) :
      SourceTrace before final events
  | ordinary {before final : Store} {next : State} {id : Nat}
      {events : List (String × Keyed.Outcome Row)}
      (applied : disable before.state id = some next)
      (tail : SourceTrace { before with state := next } final events) :
      SourceTrace before final events
  | keyed {before after final : Store} {key : String} {request : Request}
      {outcome : Keyed.Outcome Row} {events : List (String × Keyed.Outcome Row)}
      (applied : keyed before key request = (after, outcome))
      (tail : SourceTrace after final events) :
      SourceTrace before final ((key, outcome) :: events)

-- This is a genuine trace connection: every admitted event is produced by
-- sourceStep and inherits the existing at-most-once/history theorems.
theorem sourceTrace_is_keyed_trace {initial final : Store}
    {events : List (String × Keyed.Outcome Row)}
    (trace : SourceTrace initial final events) :
    Keyed.Trace sourceStep initial final events := by
  induction trace with
  | empty store => exact Keyed.Trace.nil store
  | created _ tail ih => exact Keyed.Trace.ordinary _ ih
  | ordinary _ tail ih => exact Keyed.Trace.ordinary _ ih
  | keyed applied tail ih => exact Keyed.Trace.cons (by simpa only [keyed] using applied) ih

theorem at_most_one_source_fresh {initial final : Store}
    {events : List (String × Keyed.Outcome Row)}
    (trace : SourceTrace initial final events) (key : String) :
    Keyed.committedCount key events ≤ 1 :=
  Keyed.at_most_one_committed_fresh_per_key sourceStep (sourceTrace_is_keyed_trace trace) key

theorem historical_source_replay {initial final : Store}
    {events : List (String × Keyed.Outcome Row)}
    (trace : SourceTrace initial final events) (key : String)
    (request : Request) (result : Row)
    (recorded : initial.ledger key = some ⟨request, result⟩) :
    keyed final key request = (final, .replay result) := by
  exact Keyed.replay_after_arbitrary_interleaving sourceStep
    (sourceTrace_is_keyed_trace trace) key request result recorded

theorem lost_source_response_replays (before : Store) (key : String)
    (request : Request) (next : State) (result : Row)
    (absent : before.ledger key = none)
    (accepted : sourceStep before.state request = some (next, result)) :
    let committed := (Keyed.observe sourceStep before key request .loseResponseAfterCommit).1
    committed.ledger key = some ⟨request, result⟩ ∧
    keyed committed key request = (committed, .replay result) := by
  exact Keyed.lost_response_retry_is_replay sourceStep before key request next result absent accepted

#print axioms sourceTrace_is_keyed_trace
#print axioms at_most_one_source_fresh
#print axioms historical_source_replay
#print axioms lost_source_response_replays

end RalSemantics
