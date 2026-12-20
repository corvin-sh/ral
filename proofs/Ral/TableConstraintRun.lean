import Ral.DomainTableConstraint
import Ral.LibraryRunner

namespace Ral.TableConstraintCli
open LibraryCli DomainTableConstraint

def select (name : String) : Except String Program :=
  match name with
  | "swap" => LibraryCli.prepare Source.swapClient
  | "protected" => LibraryCli.prepare Source.protectedClient
  | "inventory" => LibraryCli.prepare Source.inventoryClient
  | "migration" => LibraryCli.prepare Source.migrationClient
  | "retention" => LibraryCli.prepare Source.retentionClient
  | "checked_retention" => LibraryCli.prepare Source.checkedRetentionClient
  | "plain_swap" => LibraryCli.prepare Source.plainSwapClient
  | "sequential" => LibraryCli.prepare Source.sequentialTwo
  | "evolve_accounts" => LibraryCli.prepare Source.ProtectedEvolution.accountsClient
  | "evolve_reservations" => LibraryCli.prepare Source.ProtectedEvolution.reservationsClient
  | _ => .error "unknown table constraint client"

end Ral.TableConstraintCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.TableConstraintCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.TableConstraintCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.TableConstraintCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.TableConstraintCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
