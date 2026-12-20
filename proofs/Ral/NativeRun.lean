import Ral.NativeRender
import Ral.Native
import Ral.SurfaceCli

namespace Ral.Native.Cli
open Lean

/-- Accepted source and checked executable bytes travel together. Initial values
are deliberately not compiled into the program: only their type schema is fixed. -/
structure Emitted (source : String) (store : List Ty) (event : Ty) where
  program : Surface.Text.Program Surface.Destructure.registry source store event
  moduleText : String
  binding : Native.Rust.checkText
    (Native.Rust.prepare (Native.compile program.admitted.checked.snd.val)) moduleText = true

def emit (source : String) (input : Surface.Cli.Input) :
    Except String (Emitted source input.store input.event) := do
  let program ← Surface.Text.elaborate Surface.Destructure.registry source input.store input.event
  let code := Native.Rust.prepare (Native.compile program.admitted.checked.snd.val)
  let text := Native.Rust.render code
  if accepted : Native.Rust.checkText code text = true then
    pure ⟨program, text, accepted⟩
  else
    .error "native renderer text does not denote the compiled blocks"

/-- The accepted executable text decodes to the actual lowered program, whose
target execution preserves the original source outcome, world and budgets. -/
theorem Emitted.semantic_preservation (artifact : Emitted source store event)
    (steps cells : Nat) (world : Ral.World store event) :
    ∃ code,
      Native.Rust.parseText
        (Native.Rust.height
          (Native.Rust.prepare (Native.compile artifact.program.admitted.checked.snd.val)))
        artifact.moduleText = some code ∧
      Native.evaluate steps cells code [] (Native.eraseWorld world) =
        Native.eraseOutcome (artifact.program.execute steps cells world) := by
  refine ⟨Native.compile artifact.program.admitted.checked.snd.val,
    Native.Rust.checkText_sound _ _ artifact.binding, ?_⟩
  rw [artifact.program.execution_preserved]
  exact Native.evaluate_preservation steps cells _ Environment.empty world

def checkRendered (source : String) (input : Surface.Cli.Input) (text : String) :
    Except String Bool := do
  let program ← Surface.Text.elaborate Surface.Destructure.registry source input.store input.event
  pure (Native.Rust.checkText
    (Native.Rust.prepare (Native.compile program.admitted.checked.snd.val)) text)

def Emitted.schema (artifact : Emitted source store event) : Json :=
  Json.mkObj [
    ("store", .arr (store.map Surface.Text.typeJson).toArray),
    ("event", Surface.Text.typeJson event),
    ("result", Surface.Text.typeJson artifact.program.admitted.checked.fst)]

def Emitted.mainText (artifact : Emitted source store event) : String :=
  "#![recursion_limit = \"" ++ toString (artifact.moduleText.length + 256) ++ "\"]\n" ++
  "use ral_native_runtime as rt;\nmod program { include!(\"program.rs\"); }\n" ++
  "fn main() { rt::run_cli(program::entry, include_str!(\"schema.json\")); }\n"

end Ral.Native.Cli

/-- Compile only; execution/reference observations belong to separate commands. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-rendered", sourcePath, worldPath, textPath] =>
    try
      let source ← IO.FS.readFile sourcePath
      let world ← IO.FS.readFile worldPath
      let text ← IO.FS.readFile textPath
      let result := do
        let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
        Ral.Native.Cli.checkRendered source input text
      match result with
      | .ok true =>
        IO.println "{\"status\":\"checked\",\"renderer_checked\":true}"
        return 0
      | .ok false =>
        IO.println "{\"status\":\"rejected\",\"renderer_checked\":false}"
        return 1
      | .error reason =>
        IO.println ((Lean.Json.mkObj [("status", .str "rejected"), ("reason", .str reason)]).compress)
        return 1
    catch error =>
      IO.eprintln ((Lean.Json.mkObj [("status", .str "compiler_error"),
        ("reason", .str error.toString)]).compress)
      return 2
  | [sourcePath, worldPath, outputPath] =>
    try
      let source ← IO.FS.readFile sourcePath
      let world ← IO.FS.readFile worldPath
      let result := do
        let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
        let artifact ← Ral.Native.Cli.emit source input
        pure (artifact.moduleText, artifact.schema.compress, artifact.mainText)
      match result with
      | .error reason =>
        IO.println ((Lean.Json.mkObj [("status", .str "rejected"), ("reason", .str reason)]).compress)
        return 1
      | .ok (program, schema, wrapper) =>
        let output : System.FilePath := outputPath
        if ← output.pathExists then
          throw (IO.userError "native compiler output directory already exists")
        IO.FS.createDirAll output
        IO.FS.writeFile (output / "program.rs") program
        IO.FS.writeFile (output / "schema.json") (schema ++ "\n")
        IO.FS.writeFile (output / "main.rs") wrapper
        IO.println ((Lean.Json.mkObj [
          ("status", .str "compiled"), ("output", .str outputPath),
          ("renderer_checked", .bool true)]).compress)
        return 0
    catch error =>
      IO.eprintln ((Lean.Json.mkObj [("status", .str "compiler_error"),
        ("reason", .str error.toString)]).compress)
      return 2
  | _ =>
    IO.eprintln "usage: NativeRun SOURCE.json WORLD.json NEW_OUTPUT_DIRECTORY | --check-rendered SOURCE.json WORLD.json PROGRAM.rs"
    return 2
