import Ral.DomainProtocol
import Ral.LibraryRunner

namespace Ral.ProtocolCli
open LibraryCli DomainProtocol ProtocolData

/-- Actual imported callers, not evaluator selectors that bypass the library. -/
def caller (f : PureFunction a b) : PureFunction a b :=
  (PureTerm.call f (PureTerm.ref .zero)).toFunction

def select (name : String) : Except String Program :=
  match name with
  | "select" => prepare (caller Source.selectionClient)
  | "add1" => prepare (caller (client Source.add1))
  | "add2" => prepare (caller (client Source.add2))
  | "add3" => prepare (caller (client Source.add3))
  | "add4" => prepare (caller (client Source.add4))
  | "add5" => prepare (caller (client Source.add5))
  | "add6" => prepare (caller (client Source.add6))
  | "add7" => prepare (caller (client Source.add7))
  | "readCounter" => prepare (caller (client Source.readCounter))
  | "createCounter" => prepare (caller (client Source.createCounter))
  | "replace1" => prepare (caller (client Source.replace1))
  | "replace2" => prepare (caller (client Source.replace2))
  | "replace3" => prepare (caller (client Source.replace3))
  | "createDocument" => prepare (caller (client Source.createDocument))
  | "readDocument" => prepare (caller (client Source.readDocument))
  | "move" => prepare (caller (client Source.moveContract))
  | "detail" => prepare (caller (calculationClient "domain.protocol.detail" Source.detail))
  | "response" => prepare (caller Source.responseClient)
  | "text" => prepare (caller (calculationClient "domain.protocol.text" (text 128)))
  | "bytes" => prepare (caller (calculationClient "domain.protocol.bytes" (boundedBytes 128)))
  | "dispatch" => prepare (caller DomainClientPolicy.dispatchClient)
  | "lifecycle" => prepare (caller DomainClientPolicy.client)
  | "deadline" => prepare (caller (calculationClient "domain.client.deadline" DomainClientPolicy.deadlineCalculation))
  | "retry" => prepare (caller (calculationClient "domain.client.retry" DomainClientPolicy.retryCalculation))
  | "attempts" => prepare (caller (calculationClient "domain.client.attempts" DomainClientPolicy.attemptsCalculation))
  | _ => .error "unknown protocol acceptance client"
end Ral.ProtocolCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.ProtocolCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.ProtocolCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.ProtocolCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.ProtocolCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
