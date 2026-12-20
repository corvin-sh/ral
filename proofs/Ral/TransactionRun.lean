import Ral.TransactionPublication
import Ral.SourceTransaction
import Ral.LibraryRunner

namespace Ral.TransactionCli
open Lean TransactionData DomainTransaction

inductive Selection where
  | transaction (policy : Policy) (publish : Bool)
  | outbox
  | audit
  | source (declaration : SourceTransaction.Declaration) (publish : Bool)
  | sourceOutbox
  | sourceAudit

def select : String → Except String Selection
  | "keyed" => .ok (.transaction .keyedFirst false)
  | "inbox" => .ok (.transaction .inboxFirst false)
  | "keyed_publish" => .ok (.transaction .keyedFirst true)
  | "inbox_publish" => .ok (.transaction .inboxFirst true)
  | "read_outbox" => .ok .outbox
  | "read_audit" => .ok .audit
  | "production" => .ok (.source .keyed false)
  | "production_publish" => .ok (.source .keyed true)
  | "production_observed" => .ok (.source .keyedObserved false)
  | "production_observed_publish" => .ok (.source .keyedObserved true)
  | "unkeyed" => .ok (.source .unkeyed false)
  | "unkeyed_publish" => .ok (.source .unkeyed true)
  | "unkeyed_observed" => .ok (.source .unkeyedObserved false)
  | "unkeyed_observed_publish" => .ok (.source .unkeyedObserved true)
  | "source_read_outbox" => .ok .sourceOutbox
  | "source_read_audit" => .ok .sourceAudit
  | _ => .error "unknown transaction client"

def store : Selection → List Ty
  | .transaction _ false => [Input Balances]
  | .transaction _ true => [State Balances, Request]
  | .outbox => [Input Balances]
  | .audit => [.product (Input Balances) (Audit Balances)]
  | .source _ false => [SourceTransaction.Input Balances]
  | .source _ true => [SourceTransaction.State Balances, SourceTransaction.Request]
  | .sourceOutbox => [SourceTransaction.Input Balances]
  | .sourceAudit => [.product (SourceTransaction.Input Balances) (SourceTransaction.Audit Balances)]

def result : Selection → Ty
  | .transaction _ false => Output Balances
  | .transaction _ true => Result Balances
  | .outbox => .option (Receipt Balances)
  | .audit => .option (Audit Balances)
  | .source _ false => SourceTransaction.Output Balances
  | .source _ true => SourceTransaction.Result Balances
  | .sourceOutbox => .option (SourceTransaction.Receipt Balances)
  | .sourceAudit => .option (SourceTransaction.Audit Balances)

def nativeCode : Selection → Except String Native.Code
  | .transaction policy false => do pure (← LibraryCli.prepare (client policy transferClient)).code
  | .transaction policy true => .ok (Native.compile (TransactionPublication.transferCode policy (eventTy := .unit)))
  | .outbox => do pure (← LibraryCli.prepare (readOutbox (state := Balances))).code
  | .audit => do pure (← LibraryCli.prepare (disclose (state := Balances) (.product Balances Balances))).code
  | .source declaration false =>
    do pure (← LibraryCli.prepare (SourceTransaction.client declaration .inboxFirst SourceTransaction.transfer)).code
  | .source declaration true =>
    .ok (Native.compile (SourceTransaction.publication declaration .inboxFirst (eventTy := .unit)))
  | .sourceOutbox => do pure (← LibraryCli.prepare (SourceTransaction.readOutbox (state := Balances))).code
  | .sourceAudit =>
    do pure (← LibraryCli.prepare (SourceTransaction.disclose (state := Balances) (.product Balances Balances))).code

def schema (selection : Selection) : Json := Json.mkObj [
  ("store", .arr ((store selection).map Surface.Text.typeJson).toArray),
  ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson (result selection))]

def emit (selection : Selection) : Except String Json := do
  let code ← nativeCode selection
  let native := Native.Rust.prepare code
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("schema", schema selection)])
  else .error "transaction renderer failed independent text check"

def costs (selection : Selection) (input : Surface.Cli.Input) : Except String Json := do
  if input.store != store selection || input.event != .unit then
    throw "world does not have the transaction schema"
  match selection with
  | .transaction policy false => LibraryCli.costs (← LibraryCli.prepare (client policy transferClient)) input
  | .outbox => LibraryCli.costs (← LibraryCli.prepare (readOutbox (state := Balances))) input
  | .audit => LibraryCli.costs (← LibraryCli.prepare (disclose (state := Balances) (.product Balances Balances))) input
  | .source declaration false =>
    LibraryCli.costs (← LibraryCli.prepare (SourceTransaction.client declaration .inboxFirst SourceTransaction.transfer)) input
  | .sourceOutbox => LibraryCli.costs (← LibraryCli.prepare (SourceTransaction.readOutbox (state := Balances))) input
  | .sourceAudit =>
    LibraryCli.costs (← LibraryCli.prepare (SourceTransaction.disclose (state := Balances) (.product Balances Balances))) input
  | .source declaration true =>
    match (Native.eraseWorld input.world).memory with
    | [rawState, rawRequest] =>
      let some old := validateValue rawState (SourceTransaction.State Balances) | .error "invalid source transaction state"
      let some request := validateValue rawRequest SourceTransaction.Request | .error "invalid source transaction request"
      let argument := Checked.pair old request
      let function := SourceTransaction.client declaration .inboxFirst SourceTransaction.transfer
      let steps := function.steps argument
      let cells := function.cells argument
      pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
        ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
        ("publication_cells", toJson (cells + 11))])
    | _ => .error "expected optional source transaction state and request"
  | .transaction policy true =>
    match (Native.eraseWorld input.world).memory with
    | [rawState, rawRequest] =>
      let some old := validateValue rawState (State Balances) | .error "invalid transaction state"
      let some request := validateValue rawRequest Request | .error "invalid transaction request"
      let argument := Checked.pair old request
      let steps := (client policy transferClient).steps argument
      let cells := (client policy transferClient).cells argument
      pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
        ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
        ("publication_cells", toJson (cells + 11))])
    | _ => .error "expected packed transaction state and request"

def run (selection : Selection) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json := do
  if input.store != store selection || input.event != .unit then
    throw "world does not have the transaction schema"
  pure (LibraryCli.observation (result selection)
    (Native.evaluate steps cells (← nativeCode selection) [] (Native.eraseWorld input.world)))

def batch (selection : Selection) (input : Surface.Cli.Input) (budgets : Json) : Except String Json := do
  let rows ← budgets.getArr?
  let observations ← rows.mapM fun row => do
    let pair ← row.getArr?
    if pair.size != 2 then throw "expected step/cell budget pair"
    run selection input (← pair[0]!.getNat?) (← pair[1]!.getNat?)
  pure (Json.mkObj [("observations", .arr observations)])

end Ral.TransactionCli

def main (args : List String) : IO UInt32 := do
  try
    let answer ← match args with
      | ["--emit", name] => pure (do Ral.TransactionCli.emit (← Ral.TransactionCli.select name))
      | ["--cost", name, path] => do
        let text ← IO.FS.readFile path
        pure (do
          Ral.TransactionCli.costs (← Ral.TransactionCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)))
      | ["--batch", name, path, budgetsPath] => do
        let text ← IO.FS.readFile path
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          Ral.TransactionCli.batch (← Ral.TransactionCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) (← Lean.Json.parse budgets))
      | [name, path, stepsText, cellsText] => do
        let text ← IO.FS.readFile path
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.TransactionCli.run (← Ral.TransactionCli.select name)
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
