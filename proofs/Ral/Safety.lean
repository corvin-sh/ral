import Ral.Machine
import Ral.Binding

namespace Ral

structure Configuration (store : List Ty) (event result : Ty) where
  control : Control store event result
  world : World store event

/- A configuration is stuck only if it has neither a normal/error terminal
   observation nor an operational successor. Resource refusal is separate. -/
def Stuck (state : Configuration store event result) : Prop :=
  (¬ ∃ value world, step state.control state.world = .success value world) ∧
  (¬ ∃ code world, step state.control state.world = .failure code world) ∧
  (¬ ∃ next world cost, step state.control state.world = .next next world cost)

theorem progress (state : Configuration store event result) :
    (∃ value world, step state.control state.world = .success value world) ∨
    (∃ code world, step state.control state.world = .failure code world) ∨
    (∃ next world cost, step state.control state.world = .next next world cost) := by
  cases step state.control state.world with
  | success value world => exact Or.inl ⟨value, world, rfl⟩
  | failure code world => exact Or.inr (Or.inl ⟨code, world, rfl⟩)
  | next control world cost => exact Or.inr (Or.inr ⟨control, world, cost, rfl⟩)

theorem no_stuck (state : Configuration store event result) : ¬ Stuck state := by
  intro ⟨notSuccess, notFailure, notNext⟩
  rcases progress state with h | h | h
  · exact notSuccess h
  · exact notFailure h
  · exact notNext h

/- These invariants concern raw observations, not just the indices of a type. -/
def World.WellFormed (world : World store event) : Prop :=
  (∀ type (address : Var store type), checkValue (world.memory address).val type = true) ∧
  (∀ item ∈ world.eventsRev, checkValue item.val event = true)

theorem world_wellFormed (world : World store event) : world.WellFormed := by
  constructor
  · intro type address
    exact checkValue_complete (world.memory address).property
  · intro item _
    exact checkValue_complete item.property

theorem step_preserves_world (state : Configuration store event result)
    (next : Control store event result) (world : World store event) (cost : Nat)
    (_transition : step state.control state.world = .next next world cost) : world.WellFormed :=
  world_wellFormed world

def Outcome.budget : Outcome store event result → Nat × Nat
  | .success _ _ steps cells => (steps, cells)
  | .failure _ _ steps cells => (steps, cells)
  | .resource _ _ steps cells => (steps, cells)

def Outcome.world : Outcome store event result → World store event
  | .success _ world _ _ => world
  | .failure _ world _ _ => world
  | .resource _ world _ _ => world

theorem execute_preserves_world (steps cells : Nat) (control : Control store event result) (world : World store event) :
    (execute steps cells control world).world.WellFormed := world_wellFormed _

/- Exact entry point: rejection cannot return an executable outcome. Successful
   admission passes its very returned term to this machine, without reparse or
   a second transformation whose relation to the source would be assumed. -/
structure AdmittedExecution (store : List Ty) (event : Ty) (source : Raw) where
  admitted : CheckedSource store event [] source
  outcome : Outcome store event admitted.fst

def runRaw (store : List Ty) (event : Ty) (source : Raw) (steps cells : Nat) (world : World store event) :
    Except CheckError (AdmittedExecution store event source) := do
  let admitted ← check store event [] source
  pure ⟨admitted, evaluate steps cells admitted.snd.val Environment.empty world⟩

theorem runRaw_source_exact (execution : AdmittedExecution store event source) :
    execution.admitted.snd.val.erase = source := execution.admitted.snd.property

theorem runRaw_executes_checked (execution : AdmittedExecution store event source)
    (h : runRaw store event source steps cells world = .ok execution) :
    execution.outcome = evaluate steps cells execution.admitted.snd.val Environment.empty world := by
  unfold runRaw at h
  cases hc : check store event [] source with
  | error reason =>
    rw [hc] at h
    cases h
  | ok admitted =>
    simp [hc] at h
    cases h
    rfl

theorem admission_cannot_alias (left : CheckedSource store event context source)
    (right : CheckedSource store event context other)
    (same : left.snd.val.erase = right.snd.val.erase) : source = other := by
  rw [left.snd.property, right.snd.property] at same
  exact same

/- Unbudgeted prefixes specify possible divergence independently of finite
   resource exhaustion. No algorithm purports to decide this predicate. -/
def advance : Nat → Configuration store event result → Option (Configuration store event result)
  | 0, state => some state
  | n + 1, state =>
    match step state.control state.world with
    | .next next world _ => advance n ⟨next, world⟩
    | .success .. | .failure .. => none

def Diverges (state : Configuration store event result) : Prop :=
  ∀ n, (advance n state).isSome = true

theorem literal_not_divergent (value : Checked result) (world : World store event) :
    ¬ Diverges ⟨.evaluate (.literal value) Environment.empty .done, world⟩ := by
  intro h
  have contradiction := h 2
  simp [advance, step] at contradiction

theorem literal_zero_budget (value : Checked result) (world : World store event) (cells : Nat) :
    evaluate 0 cells (.literal value) Environment.empty world = .resource .steps world 0 cells := rfl

theorem literal_sufficient_budget (value : Checked result) (world : World store event) :
    evaluate 1 value.val.cells (.literal value) Environment.empty world = .success value world 0 0 := by
  simp [evaluate, execute, step]

theorem literal_cell_refusal (value : Checked result) (world : World store event)
    (cells : Nat) (insufficient : cells < value.val.cells) :
    evaluate 1 cells (.literal value) Environment.empty world = .resource .cells world 0 cells := by
  simp [evaluate, execute, step, Nat.not_le.mpr insufficient]

end Ral
