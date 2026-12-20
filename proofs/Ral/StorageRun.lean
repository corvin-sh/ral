import Ral.DomainStorage
import Ral.LibraryRunner

namespace Ral.StorageCli
open LibraryCli

/-- These are the imported, certified P0 clients, not the transition oracle. -/
def select (name : String) : Except String Program :=
  match name with
  | "begin" => prepare (DomainStorage.client .begin)
  | "part" => prepare (DomainStorage.client .part)
  | "finish" => prepare (DomainStorage.client .finish)
  | "abort" => prepare (DomainStorage.client .abort)
  | "delete" => prepare (DomainStorage.client .delete)
  | "recover" => prepare (DomainStorage.client .recover)
  | "read" => prepare (DomainStorage.client .read)
  | "replacePrepare" => prepare (DomainStorage.client .replacePrepare)
  | "replaceResolve" => prepare (DomainStorage.client .replaceResolve)
  | _ => .error "unknown storage acceptance client"

end Ral.StorageCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.StorageCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.StorageCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.StorageCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.StorageCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
