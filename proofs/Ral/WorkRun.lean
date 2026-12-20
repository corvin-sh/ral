import Ral.DomainWork
import Ral.LibraryRunner

namespace Ral.WorkCli
open LibraryCli

/-- Exercise the actual certified Module import, never an acceptance-only policy. -/
def select (name : String) : Except String Program :=
  match name with
  | "claim" => prepare (DomainWork.client .claim)
  | "renew" => prepare (DomainWork.client .renew)
  | "ack" => prepare (DomainWork.client .ack)
  | "nack" => prepare (DomainWork.client .nack)
  | "checkpoint" => prepare (DomainWork.client .checkpoint)
  | "cancel" => prepare (DomainWork.client .cancel)
  | "stop" => prepare (DomainWork.client .stop)
  | "finish" => prepare (DomainWork.client .finish)
  | _ => .error "unknown work acceptance client"

end Ral.WorkCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.WorkCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.WorkCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.WorkCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.WorkCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
