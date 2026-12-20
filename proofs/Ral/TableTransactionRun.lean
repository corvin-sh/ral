import Ral.TableTransaction
import Ral.LibraryRunner

namespace Ral.TableTransactionCli
open Lean TableTransaction

structure Selection where
  operation : Source.Operation
  publish : Bool

def select : String → Except String Selection
  | "swap" => .ok ⟨.plainSwap, false⟩
  | "advance" => .ok ⟨.advance, false⟩
  | "swap_publish" => .ok ⟨.plainSwap, true⟩
  | "advance_publish" => .ok ⟨.advance, true⟩
  | _ => .error "unknown constrained transaction client"

def store (s : Selection) : List Ty :=
  if s.publish then [SourceTransaction.State (Rows Source.Row), SourceTransaction.Request]
  else [Input Source.Row]

def result (s : Selection) : Ty := if s.publish then Result Source.Row else Output Source.Row

def nativeCode (s : Selection) : Except String Native.Code := do
  let f := Source.client s.operation
  if s.publish then
    if silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile f.code) = true then
      pure (Native.compile (publication f silent (eventTy := .unit)))
    else throw "constrained transaction preparation is not silent"
  else pure (← LibraryCli.prepare f).code

def schema (s : Selection) : Json := Json.mkObj [
  ("store", .arr ((store s).map Surface.Text.typeJson).toArray),
  ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson (result s))]

def emit (s : Selection) : Except String Json := do
  let code ← nativeCode s
  let native := Native.Rust.prepare code
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("schema", schema s)])
  else throw "constrained transaction renderer failed independent check"

def costs (s : Selection) (input : Surface.Cli.Input) : Except String Json := do
  if input.store != store s || input.event != .unit then throw "wrong constrained transaction world schema"
  if s.publish then
    match (Native.eraseWorld input.world).memory with
    | [rawState, rawRequest] =>
      let some old := validateValue rawState (SourceTransaction.State (Rows Source.Row))
        | .error "invalid packed constrained transaction state"
      let some request := validateValue rawRequest SourceTransaction.Request
        | .error "invalid constrained transaction request"
      let x := Checked.pair old request
      let f := Source.client s.operation
      let steps := f.steps x
      let cells := f.cells x
      pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
        ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
        ("publication_cells", toJson (cells + 11))])
    | _ => .error "expected one packed state slot and one request slot"
  else LibraryCli.costs (← LibraryCli.prepare (Source.client s.operation)) input

def run (s : Selection) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json := do
  if input.store != store s || input.event != .unit then throw "wrong constrained transaction world schema"
  pure (LibraryCli.observation (result s)
    (Native.evaluate steps cells (← nativeCode s) [] (Native.eraseWorld input.world)))

def batch (s : Selection) (input : Surface.Cli.Input) (budgets : Json) : Except String Json := do
  let rows ← budgets.getArr?
  let observations ← rows.mapM fun row => do
    let values ← row.getArr?
    if values.size != 2 then throw "expected step/cell pair"
    run s input (← values[0]!.getNat?) (← values[1]!.getNat?)
  pure (Json.mkObj [("observations", .arr observations)])

end Ral.TableTransactionCli

def main (args : List String) : IO UInt32 := do
  try
    let answer ← match args with
      | ["--emit", name] => pure (do Ral.TableTransactionCli.emit (← Ral.TableTransactionCli.select name))
      | ["--cost", name, path] => do
        let text ← IO.FS.readFile path
        pure (do
          Ral.TableTransactionCli.costs (← Ral.TableTransactionCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)))
      | ["--batch", name, path, budgetsPath] => do
        let text ← IO.FS.readFile path
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          Ral.TableTransactionCli.batch (← Ral.TableTransactionCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) (← Lean.Json.parse budgets))
      | [name, path, stepsText, cellsText] => do
        let text ← IO.FS.readFile path
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.TableTransactionCli.run (← Ral.TableTransactionCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match answer with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
