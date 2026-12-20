import Ral.Module

namespace Ral.Constructive

/-- A completed construction retains the caller's task and the actual implementation.
    Unproved premises cannot be hidden in a completed solution. -/
structure Solution {input output : Ty}
    (task : Module.Specification (PureFunction input output)) where
  definition : Module.Definition (PureFunction input output)
  certificate : Module.Certificate True task definition

/-- Manual and generated modules use the same certified import. -/
def Solution.function {task : Module.Specification (PureFunction input output)}
    (solution : Solution task) : PureFunction input output :=
  (Module.importDefinition solution.definition task solution.certificate True.intro).val

theorem Solution.exact {task : Module.Specification (PureFunction input output)}
    (solution : Solution task) : solution.function = solution.definition.implementation := rfl

theorem Solution.solves {task : Module.Specification (PureFunction input output)}
    (solution : Solution task) : task.law solution.function :=
  Module.import_sound solution.definition task solution.certificate True.intro

theorem Solution.executes {task : Module.Specification (PureFunction input output)}
    (solution : Solution task) (value : Checked input) (world : World [] .unit) :
    evaluate (solution.function.steps value + extraSteps)
      (solution.function.cells value + extraCells) solution.function.code
      (Environment.empty.cons value) world =
      .success (solution.function.meaning value) world extraSteps extraCells :=
  solution.function.executes value world

end Ral.Constructive
