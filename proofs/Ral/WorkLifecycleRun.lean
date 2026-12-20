import Ral.DomainWorkLifecycle
import Ral.LibraryRunner

namespace Ral.WorkLifecycleCli
open Lean DomainWorkLifecycle

inductive Selection where
  | lifecycle (op : Operation) (publish : Bool)
  | finalization (op : Finalize) (audited publish : Bool)

def select (name : String) : Except String Selection :=
  match name with
  | "enqueue" => .ok (.lifecycle .enqueue false)
  | "schedule" => .ok (.lifecycle .schedule false)
  | "status" => .ok (.lifecycle .status false)
  | "claim" => .ok (.lifecycle .claim false)
  | "from_outbox" => .ok (.lifecycle .fromOutbox false)
  | "request_compensation" => .ok (.lifecycle .requestCompensation false)
  | "enqueue_publish" => .ok (.lifecycle .enqueue true)
  | "schedule_publish" => .ok (.lifecycle .schedule true)
  | "status_publish" => .ok (.lifecycle .status true)
  | "claim_publish" => .ok (.lifecycle .claim true)
  | "from_outbox_publish" => .ok (.lifecycle .fromOutbox true)
  | "request_compensation_publish" => .ok (.lifecycle .requestCompensation true)
  | "ack" => .ok (.finalization .ack true false)
  | "finish" => .ok (.finalization .finish true false)
  | "compensate" => .ok (.finalization .compensate true false)
  | "ack_publish" => .ok (.finalization .ack true true)
  | "finish_publish" => .ok (.finalization .finish true true)
  | "compensate_publish" => .ok (.finalization .compensate true true)
  | "ack_unaudited" => .ok (.finalization .ack false false)
  | "ack_unaudited_publish" => .ok (.finalization .ack false true)
  | _ => .error "unknown work lifecycle client"

def store : Selection → List Ty
  | .lifecycle _ false => [Input]
  | .lifecycle _ true => [State, LifecycleRequest]
  | .finalization _ _ false => [WorkInput]
  | .finalization _ _ true => [WorkState, WorkRequest]
def result : Selection → Ty
  | .lifecycle _ false => Result
  | .lifecycle _ true => LifecycleResult
  | .finalization _ _ false => WorkOutput
  | .finalization _ _ true => WorkResult

def nativeCode : Selection → Except String Native.Code
  | .lifecycle op false => do pure (← LibraryCli.prepare (client op)).code
  | .lifecycle op true => .ok (Native.compile (lifecyclePublication op (event := .unit)))
  | .finalization op audited false => do pure (← LibraryCli.prepare (finalizationClient op audited)).code
  | .finalization op audited true => .ok (Native.compile (publication op audited (event := .unit)))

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
  else .error "work lifecycle renderer failed independent text check"

def publicationCosts (steps cells : Nat) : Json := Json.mkObj [
  ("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
  ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
  ("publication_cells", toJson (cells + 11))]

def costs (selection : Selection) (input : Surface.Cli.Input) : Except String Json := do
  if input.store != store selection || input.event != .unit then
    throw "world does not have the work lifecycle schema"
  match selection with
  | .lifecycle op false => LibraryCli.costs (← LibraryCli.prepare (client op)) input
  | .finalization op audited false => LibraryCli.costs (← LibraryCli.prepare (finalizationClient op audited)) input
  | .lifecycle op true =>
    match (Native.eraseWorld input.world).memory with
    | [old, request] =>
      let some old := validateValue old State | .error "invalid lifecycle state"
      let some request := validateValue request LifecycleRequest | .error "invalid lifecycle request"
      let x := Checked.pair old request
      pure (publicationCosts ((lifecyclePacket op).code.steps x) ((lifecyclePacket op).code.cells x))
    | _ => .error "expected lifecycle state and request"
  | .finalization op audited true =>
    match (Native.eraseWorld input.world).memory with
    | [old, request] =>
      let some old := validateValue old WorkState | .error "invalid work state"
      let some request := validateValue request WorkRequest | .error "invalid work request"
      let x := Checked.pair old request
      pure (publicationCosts ((finalizationClient op audited).steps x) ((finalizationClient op audited).cells x))
    | _ => .error "expected work state and request"

def run (selection : Selection) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json := do
  if input.store != store selection || input.event != .unit then
    throw "world does not have the work lifecycle schema"
  pure (LibraryCli.observation (result selection)
    (Native.evaluate steps cells (← nativeCode selection) [] (Native.eraseWorld input.world)))

def batch (selection : Selection) (input : Surface.Cli.Input) (budgets : Json) : Except String Json := do
  let rows ← budgets.getArr?
  let observations ← rows.mapM fun row => do
    let pair ← row.getArr?
    if pair.size != 2 then throw "expected step/cell budget pair"
    run selection input (← pair[0]!.getNat?) (← pair[1]!.getNat?)
  pure (Json.mkObj [("observations", .arr observations)])

end Ral.WorkLifecycleCli

def main (args : List String) : IO UInt32 := do
  try
    let answer ← match args with
      | ["--emit", name] => pure (do Ral.WorkLifecycleCli.emit (← Ral.WorkLifecycleCli.select name))
      | ["--cost", name, path] => do
        let text ← IO.FS.readFile path
        pure (do
          Ral.WorkLifecycleCli.costs (← Ral.WorkLifecycleCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)))
      | ["--batch", name, path, budgetsPath] => do
        let text ← IO.FS.readFile path
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          Ral.WorkLifecycleCli.batch (← Ral.WorkLifecycleCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) (← Lean.Json.parse budgets))
      | [name, path, stepsText, cellsText] => do
        let text ← IO.FS.readFile path
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.WorkLifecycleCli.run (← Ral.WorkLifecycleCli.select name)
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse text)) steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match answer with
    | .ok value => IO.println value.compress; return 0
    | .error error =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str error)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
