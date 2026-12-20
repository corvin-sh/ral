import Ral.SurfaceCli

def main (args : List String) : IO UInt32 := do
  match args with
  | [sourcePath, worldPath, stepText, cellText] =>
    let source ← IO.FS.readFile sourcePath
    let world ← IO.FS.readFile worldPath
    let result := do
      let some steps := stepText.toNat? | .error "step budget must be a natural number"
      let some cells := cellText.toNat? | .error "cell budget must be a natural number"
      let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
      Ral.Surface.Cli.run source input steps cells
    match result with
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "rejected"), ("reason", .str reason)]).compress)
      return 1
    | .ok outcome => IO.println outcome.compress; return 0
  | _ =>
    IO.eprintln "usage: SurfaceRun SOURCE.json WORLD.json STEPS CELLS"
    return 2
