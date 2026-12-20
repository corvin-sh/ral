import Ral.Destructure
import Ral.Observe
import Lean.Data.Json.FromToJson

namespace Ral.Surface.Cli
open Lean

structure Input where
  store : List Ty
  event : Ty
  world : World store event

def memoryOf : List Json → Except String (Σ store, Environment store)
  | [] => .ok ⟨[], Environment.empty⟩
  | .arr ⟨[type, value]⟩ :: rest => do
    let type ← Text.typeOf type
    let value ← Text.valueOf value
    match validateValue value type with
    | none => .error "initial memory value does not have its declared type"
    | some checked =>
      let ⟨types, memory⟩ ← memoryOf rest
      pure ⟨type :: types, Environment.cons checked memory⟩
  | _ => .error "memory entries must be [type,value]"

def inputOf (json : Json) : Except String Input := do
  let memory ← (← json.getObjVal? "memory").getArr?
  let ⟨store, values⟩ ← memoryOf memory.toList
  let event ← Text.typeOf (← json.getObjVal? "event")
  let events ← (← json.getObjVal? "events").getArr?
  let checkedEvents ← events.toList.mapM fun item => do
    let value ← Text.valueOf item
    match validateValue value event with
    | none => .error "initial event does not have its declared type"
    | some checked => pure checked
  pure ⟨store, event, ⟨values, checkedEvents.reverse⟩⟩

def observationJson (outcome : Outcome store event result) : Json :=
  let world := outcome.world
  let shared := [
    ("memory", .arr ((Environment.values world.memory).map Text.valueJson).toArray),
    ("events", .arr ((world.eventsRev.reverse.map (fun value => Text.valueJson value.val)).toArray))]
  match outcome with
  | .success value .. => Json.mkObj (("kind", .str "success") :: ("type", Text.typeJson result) ::
      ("value", Text.valueJson value.val) :: shared)
  | .failure code .. => Json.mkObj (("kind", .str "failure") :: ("code", toJson code) :: shared)
  | .resource kind .. => Json.mkObj (("kind", .str "resource") ::
      ("resource", .str (match kind with | .steps => "steps" | .cells => "cells")) :: shared)

def render (raw : Raw) (outcome : Outcome store event result) : Json :=
  Json.mkObj [
    ("status", .str "executed"),
    ("core", .str (reprStr raw)),
    ("observation", observationJson outcome),
    ("steps_left", toJson outcome.budget.1),
    ("cells_left", toJson outcome.budget.2)]

def run (source : String) (input : Input) (steps cells : Nat) : Except String Json := do
  let program ← Text.elaborate Destructure.registry source input.store input.event
  pure (render program.admitted.raw (program.execute steps cells input.world))

theorem run_semantics (input : Input) (program : Text.Program Destructure.registry source input.store input.event)
    (accepted : Text.elaborate Destructure.registry source input.store input.event = .ok program)
    (steps cells : Nat) :
    run source input steps cells = .ok (render program.admitted.raw
      (evaluate steps cells program.admitted.checked.snd.val Environment.empty input.world)) := by
  simp [run, accepted, Text.Program.execution_preserved] <;> rfl

end Ral.Surface.Cli
