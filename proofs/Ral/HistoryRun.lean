import Keyed
import Ral.FiniteHistoryCore
import Ral.AtomicPreparation
import Ral.LibraryRunner

/-!
Executable finite-history acceptance clients. `history` prepares through the
certified Module import; `packed` publishes the entire balance/history pair in
one local store slot, leaving the request slot and event sequence unchanged.
This is conditional native-host evidence, not SQLite durability or remote
atomicity. Request identity is the complete Nat withdrawal amount in this client.

Commands: --emit CLIENT | --cost CLIENT WORLD | CLIENT WORLD STEPS CELLS.
Clients: history, packed. Packed cost output names the publication boundaries.
-/
namespace Ral.HistoryCli
open Lean PureTerm Library
open Domain.FiniteHistoryCore

abbrev Receipt : Ty := .product .nat .nat
abbrev State : Ty := DurableType .nat Receipt
abbrev Request : Ty := .product .nat .nat
abbrev Result : Ty := OutcomeType Receipt

/-- Withdraw at most the current balance. The saved receipt is (amount, balance
remaining), so replay after ordinary balance changes must return the old receipt.
An overdraft rejects without recording a key. Zero is a valid withdrawal. -/
def business : Business .nat Receipt :=
  (cases (call lessEqual (pair (second (ref .zero)) (first (ref .zero))))
    (bind (call subtract (ref (.successor .zero)))
      (right (pair (ref .zero)
        (pair (second (ref (.successor (.successor .zero)))) (ref .zero)))))
    (left (literal Checked.unit))).toFunction

/-- Actual imported finite-history client, not an alias for the mathematical model. -/
def history : PureFunction (InputType .nat Receipt) (OutputType .nat Receipt) :=
  client business

/-- Prepare the packed (state, result) consumed by AtomicPreparation.code. -/
def prepared : PureFunction (.product State Request) (.product State Result) :=
  (call history (ref .zero)).toFunction

structure Program where
  store : List Ty
  result : Ty
  code : Native.Code
  cost : List Value → Except String Json

def creditJson (steps cells : Nat) : Json :=
  Json.mkObj [("steps", toJson steps), ("cells", toJson cells)]

def select (name : String) : Except String Program := do
  match name with
  | "history" =>
    let program ← LibraryCli.prepare history
    pure ⟨[program.input], program.result, program.code, fun memory => do
      match memory with
      | [raw] =>
        let some value := validateValue raw program.input | .error "invalid history argument"
        let (steps, cells) := program.cost value
        pure (creditJson steps cells)
      | _ => .error "history expects one input slot"⟩
  | "packed" =>
    if allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile prepared.code) = true then
      let code : Term [State, Request] .unit [] Result := AtomicPreparation.code prepared allowed
      pure ⟨[State, Request], Result, Native.compile code, fun memory => do
        match memory with
        | [rawState, rawRequest] =>
          let some state := validateValue rawState State | .error "invalid packed history state"
          let some request := validateValue rawRequest Request | .error "invalid read-only request"
          let input := Checked.pair state request
          let steps := prepared.steps input
          let cells := prepared.cells input
          pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
            ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
            ("publication_cells", toJson (cells + 11))])
        | _ => .error "packed history expects state and request slots"⟩
    else .error "history preparation has effects"
  | _ => .error "unknown history client"

def schema (program : Program) : Json := Json.mkObj [
  ("store", .arr (program.store.map Surface.Text.typeJson).toArray),
  ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson program.result)]

def emit (program : Program) : Except String Json := do
  let native := Native.Rust.prepare program.code
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("schema", schema program)])
  else .error "history renderer failed independent text checking"

def costs (program : Program) (input : Surface.Cli.Input) : Except String Json :=
  if input.store = program.store ∧ input.event = .unit then
    program.cost (Native.eraseWorld input.world).memory
  else .error "world does not have the history client schema"

def run (program : Program) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json :=
  if input.store = program.store ∧ input.event = .unit then
    .ok (LibraryCli.observation program.result
      (Native.evaluate steps cells program.code [] (Native.eraseWorld input.world)))
  else .error "world does not have the history client schema"

end Ral.HistoryCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.HistoryCli.emit (← Ral.HistoryCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.HistoryCli.costs (← Ral.HistoryCli.select name) input)
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.HistoryCli.run (← Ral.HistoryCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
