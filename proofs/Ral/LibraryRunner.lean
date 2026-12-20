import Ral.PureWorld
import Ral.NativeRender
import Ral.SurfaceCli

namespace Ral.LibraryCli
open Lean

/-- Acceptance adapter for actual library functions; selectors belong to clients. -/
structure Program where
  input : Ty
  result : Ty
  code : Native.Code
  cost : Checked input → Nat × Nat

def prepare (function : PureFunction input output) : Except String Program :=
  if allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true then
    let body : Term [input] .unit [] output :=
      .call (PureWorld.embed function.code allowed) (.get .zero)
    .ok ⟨input, output, Native.compile body,
      fun value =>
        let result := function.run value
        (result.steps + 3, result.cells + 2)⟩
  else .error "library operator has a nonempty effect footprint"

def schema (program : Program) : Json := Json.mkObj [
  ("store", .arr #[Surface.Text.typeJson program.input]),
  ("event", Surface.Text.typeJson .unit),
  ("result", Surface.Text.typeJson program.result)]

def emit (program : Program) : Except String Json := do
  let native := Native.Rust.prepare program.code
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("schema", schema program)])
  else .error "library renderer failed independent text checking"

def observation (result : Ty) (outcome : Native.Outcome) : Json :=
  let (fields, world, steps, cells) := match outcome with
    | .success value world steps cells =>
      ([("kind", Json.str "success"), ("type", Surface.Text.typeJson result),
        ("value", Surface.Text.valueJson value)], world, steps, cells)
    | .failure code world steps cells =>
      ([("kind", Json.str "failure"), ("code", toJson code)], world, steps, cells)
    | .resource resource world steps cells =>
      ([("kind", Json.str "resource"), ("resource", Json.str
        (match resource with | .steps => "steps" | .cells => "cells"))], world, steps, cells)
    | .stuck world steps cells => ([("kind", Json.str "stuck")], world, steps, cells)
  Json.mkObj [("status", .str "executed"),
    ("observation", Json.mkObj (fields ++ [
      ("memory", .arr (world.memory.map Surface.Text.valueJson).toArray),
      ("events", .arr (world.eventsRev.reverse.map Surface.Text.valueJson).toArray)])),
    ("steps_left", toJson steps), ("cells_left", toJson cells)]

def run (program : Program) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json :=
  if input.store = [program.input] ∧ input.event = .unit then
    .ok (observation program.result (Native.evaluate steps cells program.code [] (Native.eraseWorld input.world)))
  else .error "world does not have the library operator schema"

/-- Reuse decoding and preparation while retaining each requested execution. -/
def batch (program : Program) (input : Surface.Cli.Input) (budgets : Lean.Json) :
    Except String Lean.Json := do
  let rows ← budgets.getArr?
  let observations ← rows.mapM fun row => do
    let pair ← row.getArr?
    if pair.size != 2 then .error "expected step/cell budget pair"
    else LibraryCli.run program input (← pair[0]!.getNat?) (← pair[1]!.getNat?)
  pure (Lean.Json.mkObj [("observations", .arr observations)])

def costs (program : Program) (input : Surface.Cli.Input) : Except String Json := do
  if input.store ≠ [program.input] ∨ input.event ≠ .unit then
    .error "world does not have the library operator schema"
  else
    match (Native.eraseWorld input.world).memory with
    | [raw] =>
      let some value := validateValue raw program.input | .error "invalid library argument"
      let (steps, cells) := program.cost value
      pure (Json.mkObj [("steps", toJson steps), ("cells", toJson cells)])
    | _ => .error "expected exactly one library argument"

end Ral.LibraryCli
