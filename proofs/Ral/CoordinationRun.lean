import Ral.DomainCoordination
import Ral.LibraryRunner

namespace Ral.CoordinationCli
open LibraryCli

/-- Every selector runs an imported certified P0 implementation, never the oracle. -/
def select (name : String) : Except String Program :=
  match name with
  | "acquire" => prepare (DomainCoordination.client .acquire)
  | "grantResponse" => prepare (DomainCoordination.client .grantResponse)
  | "acquireResponse" => prepare (DomainCoordination.client .acquireResponse)
  | "owner" => prepare (DomainCoordination.client .owner)
  | "ownerResponse" => prepare (DomainCoordination.client .ownerResponse)
  | "renew" => prepare (DomainCoordination.client .renew)
  | "renewResponse" => prepare (DomainCoordination.client .renewResponse)
  | "release" => prepare (DomainCoordination.client .release)
  | "releaseResponse" => prepare (DomainCoordination.client .releaseResponse)
  | "revokeResponse" => prepare (DomainCoordination.client .revokeResponse)
  | "stateRead" => prepare (DomainCoordination.client .stateRead)
  | "stateReadResponse" => prepare (DomainCoordination.client .stateReadResponse)
  | "stateCAS" => prepare (DomainCoordination.client .stateCAS)
  | "stateCASResponse" => prepare (DomainCoordination.client .stateCASResponse)
  | "semaphore" => prepare (DomainCoordination.client .semaphore)
  | "semaphoreResponse" => prepare (DomainCoordination.client .semaphoreResponse)
  | "barrier" => prepare (DomainCoordination.client .barrier)
  | "barrierAcquireResponse" => prepare (DomainCoordination.client .barrierAcquireResponse)
  | "barrierResponse" => prepare (DomainCoordination.client .barrierResponse)
  | "watch" => prepare (DomainCoordination.client .watch)
  | "watchResponse" => prepare (DomainCoordination.client .watchResponse)
  | "resource" => prepare (DomainCoordination.client .resource)
  | "resourceResponse" => prepare (DomainCoordination.client .resourceResponse)
  | "fence" => prepare DomainCoordination.fenceClient
  | _ => .error "unknown coordination acceptance client"

end Ral.CoordinationCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.CoordinationCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.CoordinationCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.CoordinationCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.CoordinationCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
