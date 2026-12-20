import Ral.DomainResourceOwnership
import Ral.LibraryRunner

namespace Ral.ResourceOwnershipCli
open Lean ResourceOwnership

def select (name : String) : Except String Operation :=
  match name with
  | "move" => .ok .move
  | "shared" => .ok .shared
  | "mutable" => .ok .mutable
  | "release" => .ok .release
  | "inspect" => .ok .inspect
  | "open" => .ok (.stream .open)
  | "read" => .ok (.stream .read)
  | "accept" => .ok (.stream .accept)
  | "flush_success" => .ok (.stream .flushSuccess)
  | "flush_failure" => .ok (.stream .flushFailure)
  | "cancel" => .ok (.stream .cancel)
  | "source_failure" => .ok (.stream .sourceFailure)
  | "sink_failure" => .ok (.stream .sinkFailure)
  | "sink_unknown" => .ok (.stream .sinkUnknown)
  | "transport_closed" => .ok (.stream .transportClosed)
  | "close" => .ok (.stream .close)
  | _ => .error "unknown resource ownership operation"

def nativeCode (op : Operation) : Except String Native.Code :=
  if allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (packet op).code) = true then
    .ok (Native.compile (publication (event := .unit) op allowed))
  else .error "resource preparation has an effect"

def store : List Ty := [State, .product Number Number]
def schema : Json := Json.mkObj [
  ("store", .arr (store.map Surface.Text.typeJson).toArray),
  ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson .nat)]

def emit (op : Operation) : Except String Json := do
  let code ← nativeCode op
  let native := Native.Rust.prepare code
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("schema", schema)])
  else .error "resource renderer failed independent text checking"

def costs (op : Operation) (input : Surface.Cli.Input) : Except String Json := do
  if input.store != store || input.event != .unit then throw "wrong resource schema"
  match (Native.eraseWorld input.world).memory with
  | [state, request] =>
    let some state := validateValue state State | .error "invalid resource state"
    let some request := validateValue request (.product Number Number) | .error "invalid resource request"
    let x := Checked.pair state request
    let steps := (packet op).steps x
    let cells := (packet op).cells x
    pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
      ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
      ("publication_cells", toJson (cells + 11))])
  | _ => .error "expected resource state and request"

def run (op : Operation) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json := do
  if input.store != store || input.event != .unit then throw "wrong resource schema"
  pure (LibraryCli.observation .nat
    (Native.evaluate steps cells (← nativeCode op) [] (Native.eraseWorld input.world)))

def batch (op : Operation) (input : Surface.Cli.Input) (budgets : Json) : Except String Json := do
  let rows ← budgets.getArr?
  let observations ← rows.mapM fun row => do
    let pair ← row.getArr?
    if pair.size != 2 then throw "expected step/cell budget pair"
    run op input (← pair[0]!.getNat?) (← pair[1]!.getNat?)
  pure (Json.mkObj [("observations", .arr observations)])
end Ral.ResourceOwnershipCli

def main (args : List String) : IO UInt32 := do
  try
    let answer ← match args with
      | ["--emit", name] => pure (do Ral.ResourceOwnershipCli.emit (← Ral.ResourceOwnershipCli.select name))
      | ["--cost", name, path] => do
        let text ← IO.FS.readFile path
        pure (do
          Ral.ResourceOwnershipCli.costs (← Ral.ResourceOwnershipCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)))
      | ["--batch", name, path, budgetsPath] => do
        let text ← IO.FS.readFile path
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          Ral.ResourceOwnershipCli.batch (← Ral.ResourceOwnershipCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) (← Lean.Json.parse budgets))
      | [name, path, stepsText, cellsText] => do
        let text ← IO.FS.readFile path
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.ResourceOwnershipCli.run (← Ral.ResourceOwnershipCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) steps cells)
      | _ => pure (.error "usage: --emit OP | --cost OP WORLD | --batch OP WORLD BUDGETS | OP WORLD STEPS CELLS")
    match answer with
    | .ok value => IO.println value.compress; return 0
    | .error error =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str error)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
