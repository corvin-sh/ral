import Ral.RetentionRecords
import Ral.LibraryRunner

namespace Ral.RetentionCli
open LibraryCli

/-- Selectors are only a standalone CLI: each public client is callable directly
    through ordinary PureTerm.call without any compiler-name recognition. -/
def select (name : String) : Except String Program :=
  match name with
  | "prepare" => LibraryCli.prepare RetentionRecords.client
  | "absent" => LibraryCli.prepare RetentionRecords.absentClient
  | "validate" => LibraryCli.prepare RetentionRecords.validate
  | "checkedNatural" => LibraryCli.prepare DomainRetention.checkedNatural
  | "admitRow" => LibraryCli.prepare (DomainRetention.admitRow RetentionRecords.Payload)
  | "resolve" => LibraryCli.prepare DomainRetention.resolve
  | _ => .error "unknown retention acceptance client"

end Ral.RetentionCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.RetentionCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.RetentionCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.RetentionCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.RetentionCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
