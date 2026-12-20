import Ral.RuntimeEffectPrograms
import Ral.RuntimeEffects
import Ral.NativeRender
import Ral.SurfaceCli

namespace Ral.RuntimeEffectCli
open Lean
open Native.External

/-- Explicit environment schedule: no omitted response is silently interpreted as success. -/
def schedule (failureAt : Option Nat) (code cursor : Nat) : Reply :=
  if failureAt = some cursor then .failed code else .accepted

def policyOf : String → Except String MemoryPolicy
  | "keep" => .ok .keepReached
  | "rollback" => .ok .rollbackOnFailure
  | _ => .error "expected keep or rollback memory policy"

def failureAtOf (text : String) : Except String (Option Nat) :=
  if text = "never" then .ok none
  else do
    let some cursor := text.toNat? | .error "expected never or a publication index"
    pure (some cursor)

def render (outcome : Native.External.Outcome) : Json :=
  let world := outcome.world
  let shared := [
    ("memory", Json.arr (world.memory.map Surface.Text.valueJson).toArray),
    ("events", Json.arr (world.eventsRev.reverse.map Surface.Text.valueJson).toArray)]
  let fields := match outcome with
    | .language (.success value ..) =>
      [("kind", Json.str "success"), ("type", Surface.Text.typeJson .nat),
       ("value", Surface.Text.valueJson value)]
    | .language (.failure code ..) => [("kind", Json.str "failure"), ("code", toJson code)]
    | .language (.resource kind ..) =>
      [("kind", Json.str "resource"), ("resource", Json.str
        (match kind with | .steps => "steps" | .cells => "cells"))]
    | .language (.stuck ..) => [("kind", Json.str "stuck")]
    | .ioFailure code value .. =>
      [("kind", Json.str "io_failure"), ("code", toJson code),
       ("attempted", Surface.Text.valueJson value), ("delivery", Json.str "unknown")]
  let status := match outcome with
    | .ioFailure .. => "environment_error"
    | .language (.stuck ..) => "backend_error"
    | _ => "executed"
  Json.mkObj [("status", .str status), ("observation", Json.mkObj (fields ++ shared)),
    ("steps_left", toJson outcome.stepsLeft), ("cells_left", toJson outcome.cellsLeft)]

/-- Emit the actual closed P0 client through the same compiler/renderer as the verified compiler transformations. -/
def emit (name : String) : Except String Json := do
  let some term := RuntimeEffectPrograms.select name | .error "unknown effect client"
  let code := Native.compile term
  let native := Native.Rust.prepare code
  let text := Native.Rust.render native
  if Native.Rust.checkText native text then
    pure (Json.mkObj [
      ("status", .str "compiled"), ("renderer_checked", .bool true),
      ("program", .str text), ("core", .str (reprStr term.erase)),
      ("schema", Json.mkObj [
        ("store", .arr (RuntimeEffectPrograms.store.map Surface.Text.typeJson).toArray),
        ("event", Surface.Text.typeJson .nat), ("result", Surface.Text.typeJson .nat)])])
  else .error "effect client renderer failed independent text checking"

def run (name : String) (input : Surface.Cli.Input) (policy : MemoryPolicy)
    (failureAt : Option Nat) (code steps cells : Nat) : Except String Json := do
  let some term := RuntimeEffectPrograms.select name | .error "unknown effect client"
  if input.store = RuntimeEffectPrograms.store ∧ input.event = .nat then
    pure (render (Native.External.run policy (schedule failureAt code) 0 steps cells
      (.evaluate (Native.compile term) [] .done) (Native.eraseWorld input.world)))
  else .error "world does not have the effect client schema"

end Ral.RuntimeEffectCli

/-- Acceptance-client executable, not a second general-purpose source compiler. -/
def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (Ral.RuntimeEffectCli.emit name)
      | [name, worldPath, policyText, failureAtText, codeText, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          let policy ← Ral.RuntimeEffectCli.policyOf policyText
          let failureAt ← Ral.RuntimeEffectCli.failureAtOf failureAtText
          let some code := codeText.toNat? | .error "invalid environment error code"
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.RuntimeEffectCli.run name input policy failureAt code steps cells)
      | _ => pure (.error "usage: --emit CLIENT | CLIENT WORLD POLICY FAIL_AT CODE STEPS CELLS")
    match result with
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
    | .ok value =>
      IO.println value.compress
      match (value.getObjValAs? String "status").toOption with
      | some "environment_error" => return 3
      | some "backend_error" => return 2
      | _ => return 0
  catch error =>
    IO.eprintln error.toString
    return 2
