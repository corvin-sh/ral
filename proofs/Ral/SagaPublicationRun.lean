import Ral.SagaPublication
import Ral.LibraryRunner

namespace Ral.SagaPublicationCli
open Lean SagaPublication

def operation (name : String) : Except String DomainSaga.Operation :=
  match name with
  | "begin" => .ok .begin
  | "lease" => .ok .lease
  | "acknowledge" => .ok .acknowledge
  | "uncertain" => .ok .uncertain
  | _ => .error "unknown saga publication operation"

def store := [State, Request]
def schema : Json := Json.mkObj [
  ("store", .arr (store.map Surface.Text.typeJson).toArray),
  ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson DomainSaga.Result)]

def nativeCode (op : DomainSaga.Operation) : Native.Code :=
  Native.compile (code op (event := .unit))

def emit (op : DomainSaga.Operation) : Except String Json := do
  let compiled := nativeCode op
  let native := Native.Rust.prepare compiled
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("schema", schema)])
  else .error "saga publication renderer failed text checking"

def costs (op : DomainSaga.Operation) (input : Surface.Cli.Input) : Except String Json := do
  if input.store != store || input.event != .unit then
    throw "world does not have the saga publication schema"
  match (Native.eraseWorld input.world).memory with
  | [rawState, rawRequest] =>
    let some state := validateValue rawState State | .error "invalid saga state"
    let some request := validateValue rawRequest Request | .error "invalid saga request"
    let argument := Checked.pair state request
    let steps := (client op).steps argument
    let cells := (client op).cells argument
    pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
      ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
      ("publication_cells", toJson (cells + 11))])
  | _ => .error "saga publication expects packed state and read-only request"

def run (op : DomainSaga.Operation) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json :=
  if input.store = store ∧ input.event = .unit then
    .ok (LibraryCli.observation DomainSaga.Result
      (Native.evaluate steps cells (nativeCode op) [] (Native.eraseWorld input.world)))
  else .error "world does not have the saga publication schema"

end Ral.SagaPublicationCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.SagaPublicationCli.emit (← Ral.SagaPublicationCli.operation name))
      | ["--cost", name, path] => do
        let world ← IO.FS.readFile path
        pure (do
          Ral.SagaPublicationCli.costs (← Ral.SagaPublicationCli.operation name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)))
      | [name, path, stepsText, cellsText] => do
        let world ← IO.FS.readFile path
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.SagaPublicationCli.run (← Ral.SagaPublicationCli.operation name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)) steps cells)
      | _ => pure (.error "usage: --emit OP | --cost OP WORLD | OP WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
