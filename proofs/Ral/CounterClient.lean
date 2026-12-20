import Ral.CounterImplementations
import Ral.Interaction

namespace Ral.Counter.Client

/-- The client does not unfold increment or either representation. -/
theorem initialized_count (dependency : Module.Definition Implementation)
    (certificate : Module.Certificate True specification dependency) :
    dependency.implementation.view ((instantiate dependency certificate).function.meaning dependency.implementation.zero) = 2 := by
  rw [(instantiate dependency certificate).count]
  have zero := (certificate.proves True.intro).zero
  change dependency.implementation.view dependency.implementation.zero = 0 at zero
  rw [zero]

theorem scalar_client : scalarDefinition.implementation.view
    (scalarTwice.function.meaning scalarDefinition.implementation.zero) = 2 :=
  initialized_count scalarDefinition scalarCertificate

theorem pair_client : pairDefinition.implementation.view
    (pairTwice.function.meaning pairDefinition.implementation.zero) = 2 :=
  initialized_count pairDefinition pairCertificate

inductive Observation where
  | success (value : Value) (events : List Value) (steps cells : Nat)
  | failure (code : Nat)
  | resource (kind : Resource) (events : List Value)
  deriving Repr, DecidableEq

def observe : Outcome [] .unit result → Observation
  | .success value world steps cells => .success value.val (world.eventsRev.reverse.map Subtype.val) steps cells
  | .failure code _ _ _ => .failure code
  | .resource kind world _ _ => .resource kind (world.eventsRev.reverse.map Subtype.val)

def initial : World [] .unit := ⟨Environment.empty, [Checked.unit]⟩

theorem worlds_distinct : initial ≠ (⟨Environment.empty, []⟩ : World [] .unit) := by
  intro same
  have lengths := congrArg (fun world => world.eventsRev.length) same
  cases lengths

def run (function : PureFunction input output) (value : Checked input) (steps cells : Nat) : Observation :=
  observe (evaluate steps cells function.code (Environment.cons value Environment.empty) initial)

def runExact (function : PureFunction input output) (value : Checked input) : Observation :=
  run function value (function.steps value) (function.cells value)

theorem exact_runtime (function : PureFunction input output) (value : Checked input) :
    runExact function value = .success (function.meaning value).val [.unit] 0 0 := by
  have execution := function.executes value initial (extraSteps := 0) (extraCells := 0)
  simpa [runExact, run, observe, initial, Checked.unit] using congrArg observe execution

def scenarios : List (String × Observation × Observation) := [
  ("scalar-zero", runExact scalarTwice.function (.nat 0), .success (.nat 2) [.unit] 0 0),
  ("scalar-positive", runExact scalarTwice.function (.nat 19), .success (.nat 21) [.unit] 0 0),
  ("scalar-big-nat", runExact scalarTwice.function (.nat (2^128)), .success (.nat (2^128+2)) [.unit] 0 0),
  ("pair-zero", runExact pairTwice.function (.pair (.nat 0) (.nat 0)), .success (.pair (.nat 2) (.nat 0)) [.unit] 0 0),
  ("pair-positive", runExact pairTwice.function (.pair (.nat 2) (.nat 5)), .success (.pair (.nat 4) (.nat 5)) [.unit] 0 0),
  ("pair-second-component", runExact pairTwice.function (.pair (.nat 0) (.nat 10)), .success (.pair (.nat 2) (.nat 10)) [.unit] 0 0),
  ("scalar-step-boundary", run scalarTwice.function (.nat 0) 13 10, .resource .steps [.unit]),
  ("scalar-cell-boundary", run scalarTwice.function (.nat 0) 14 9, .resource .cells [.unit]),
  ("pair-step-boundary", run pairTwice.function (.pair (.nat 2) (.nat 5)) 29 20, .resource .steps [.unit]),
  ("pair-cell-boundary", run pairTwice.function (.pair (.nat 2) (.nat 5)) 30 19, .resource .cells [.unit]),
  ("surplus-budget", run scalarTwice.function (.nat 19) 19 17, .success (.nat 21) [.unit] 5 7),
  ("compatible-pipeline", runExact (Interaction.pipeline 10).implementation.implementation Checked.unit, .success (.nat 11) [.unit] 0 0),
  ("unadmitted-composition-counterexample", runExact (Interaction.pipeline 0).implementation.implementation Checked.unit, .success (.nat 1) [.unit] 0 0)
]

end Ral.Counter.Client

def main : IO Unit := do
  for (name, actual, expected) in Ral.Counter.Client.scenarios do
    if actual != expected then throw (IO.userError s!"{name}: actual={repr actual}, expected={repr expected}")
    IO.println s!"{name}: {repr actual}"
