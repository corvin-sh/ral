import Ral.ConstructiveSort
import Ral.ConstructivePipelineExamples
import Ral.LibraryRunner

namespace Ral.Constructive.Cli
open Lean

/-- These are executable acceptance clients, not a whitelist in module admission. -/
def select (name : String) : Except String LibraryCli.Program :=
  match name with
  | "sort-first-ascending" => LibraryCli.prepare Sorting.Examples.ascendingFirst.function
  | "sort-second-descending" => LibraryCli.prepare Sorting.Examples.descendingSecond.function
  | "sort-first-manual" => LibraryCli.prepare Sorting.Examples.manualFirst.function
  | "pipeline-plus-two" => LibraryCli.prepare Pipeline.Examples.arithmeticSolution.function
  | "pipeline-buffer" => LibraryCli.prepare Pipeline.Examples.bufferSolution.function
  | _ => .error "unknown constructive acceptance client"

end Ral.Constructive.Cli

/-- Construction, reference execution and native emission share the same imported module. -/
def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] =>
        pure (do Ral.LibraryCli.emit (← Ral.Constructive.Cli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.Constructive.Cli.select name) input)
      | ["--batch", name, worldPath, budgetsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.Constructive.Cli.select name) input (← Lean.Json.parse budgetsText))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.Constructive.Cli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
