import Ral.DomainAuthority
import Ral.DomainStream
import Ral.DomainSaga
import Ral.LibraryRunner

namespace Ral.DomainCli
open LibraryCli

/-- Finite acceptance clients use ordinary imported module definitions. -/
def select (name : String) : Except String Program :=
  match name with
  | "authority" => prepare DomainAuthority.authorityDefinition.implementation
  | "protected" => prepare (DomainAuthority.client .nat)
  | "revalidate" => prepare (DomainAuthority.revalidate .nat)
  | "open" => prepare (DomainStream.client.val .open)
  | "read" => prepare (DomainStream.client.val .read)
  | "accept" => prepare (DomainStream.client.val .accept)
  | "flush-success" => prepare (DomainStream.client.val .flushSuccess)
  | "flush-failure" => prepare (DomainStream.client.val .flushFailure)
  | "cancel" => prepare (DomainStream.client.val .cancel)
  | "source-failure" => prepare (DomainStream.client.val .sourceFailure)
  | "sink-failure" => prepare (DomainStream.client.val .sinkFailure)
  | "sink-unknown" => prepare (DomainStream.client.val .sinkUnknown)
  | "transport-closed" => prepare (DomainStream.client.val .transportClosed)
  | "close" => prepare (DomainStream.client.val .close)
  | "saga-begin" => prepare (DomainSaga.client .begin)
  | "saga-lease" => prepare (DomainSaga.client .lease)
  | "saga-acknowledge" => prepare (DomainSaga.client .acknowledge)
  | "saga-uncertain" => prepare (DomainSaga.client .uncertain)
  | _ => .error "unknown domain acceptance client"

end Ral.DomainCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.DomainCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.DomainCli.select name) input)
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.DomainCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
