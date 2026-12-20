import Ral.DomainObservability
import Ral.LibraryRunner

namespace Ral.ObservabilityCli
open Lean DomainObservability ObservabilityData

def declaration : ObservabilityData.Declaration := ⟨"accounts", "transfer"⟩

def select : String → Except String LibraryCli.Program
  | "parse" => LibraryCli.prepare parseClient
  | "encode" => LibraryCli.prepare encodeClient
  | "inbound" => LibraryCli.prepare inboundClient
  | "child" => LibraryCli.prepare childClient
  | "event" => LibraryCli.prepare (eventClient declaration)
  | "private_event" => LibraryCli.prepare (eventIgnoring declaration ProtocolData.Bytes)
  | "submit" => LibraryCli.prepare (proposalClient declaration)
  | _ => .error "unknown observability client"

def business := SourceTransaction.client .keyedObserved .inboxFirst SourceTransaction.transfer

def businessCode : Native.Code :=
  Native.compile (SourceTransaction.publication .keyedObserved .inboxFirst (eventTy := .unit))

def businessStore : List Ty :=
  [SourceTransaction.State TransactionData.Balances, SourceTransaction.Request]

def businessResult := SourceTransaction.Result TransactionData.Balances

def emit (name : String) : Except String Json := do
  if name != "business" then LibraryCli.emit (← select name)
  else
    let native := Native.Rust.prepare businessCode
    let text := Native.Rust.render native
    if Native.Rust.checkText native text then
      pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
        ("program", .str text), ("schema", Json.mkObj [
          ("store", .arr (businessStore.map Surface.Text.typeJson).toArray),
          ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson businessResult)])])
    else .error "business renderer check failed"

def costs (name : String) (input : Surface.Cli.Input) : Except String Json := do
  if name != "business" then LibraryCli.costs (← select name) input
  else
    if input.store != businessStore || input.event != .unit then
      throw "unexpected business world schema"
    match (Native.eraseWorld input.world).memory with
    | [old, request] =>
      let some old := validateValue old (SourceTransaction.State TransactionData.Balances)
        | .error "invalid business state"
      let some request := validateValue request SourceTransaction.Request
        | .error "invalid business request"
      let value := Checked.pair old request
      pure (Json.mkObj [("steps", toJson (business.steps value + 19)),
        ("cells", toJson (business.cells value + 14))])
    | _ => .error "expected packed business state and request"

def run (name : String) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json := do
  if name != "business" then LibraryCli.run (← select name) input steps cells
  else
    if input.store != businessStore || input.event != .unit then
      throw "unexpected business world schema"
    pure (LibraryCli.observation businessResult
      (Native.evaluate steps cells businessCode [] (Native.eraseWorld input.world)))

def batch (name : String) (input : Surface.Cli.Input) (budgets : Json) : Except String Json := do
  let rows ← budgets.getArr?
  let results ← rows.mapM fun row => do
    let pair ← row.getArr?
    if pair.size != 2 then throw "expected step/cell pair"
    run name input (← pair[0]!.getNat?) (← pair[1]!.getNat?)
  pure (Json.mkObj [("observations", .arr results)])

end Ral.ObservabilityCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (Ral.ObservabilityCli.emit name)
      | ["--cost", name, worldPath] => do
        let text ← IO.FS.readFile worldPath
        pure (do
          Ral.ObservabilityCli.costs name
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)))
      | ["--batch", name, worldPath, budgetPath] => do
        let text ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetPath
        pure (do
          Ral.ObservabilityCli.batch name
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) (← Lean.Json.parse budgets))
      | [name, worldPath, stepText, cellText] => do
        let text ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepText.toNat? | .error "invalid step budget"
          let some cells := cellText.toNat? | .error "invalid cell budget"
          Ral.ObservabilityCli.run name (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
