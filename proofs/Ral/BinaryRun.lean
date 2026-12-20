import Ral.BinaryWord
import Ral.LibraryRunner

namespace Ral.BinaryCli
open Lean Library.Binary LibraryCli


def select (name : String) (width : Nat) : Except String Program :=
  match name with
  | "zip" => prepare (zipWords width)
  | "add" => prepare (add width)
  | "compare" => prepare (Library.Binary.compare width)
  | _ => .error "expected zip, add or compare"


def bits (text : String) : Except String (List Bool) :=
  text.toList.mapM fun character =>
    if character = '0' then .ok false
    else if character = '1' then .ok true
    else .error "bit string contains a nonbinary character"

def costs (name : String) (width : Nat) (lhs rhs : List Bool) : Except String Json := do
  let value := Checked.pair (encode lhs) (encode rhs)
  let (steps, cells) ← match name with
    | "zip" => pure ((zipWords width).steps value + 3, (zipWords width).cells value + 2)
    | "add" => pure ((add width).steps value + 3, (add width).cells value + 2)
    | "compare" => pure ((Library.Binary.compare width).steps value + 3,
        (Library.Binary.compare width).cells value + 2)
    | _ => .error "expected zip, add or compare"
  pure (Json.mkObj [("steps", toJson steps), ("cells", toJson cells)])

end Ral.BinaryCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name, widthText] => pure (do
        let some width := widthText.toNat? | .error "invalid width"
        Ral.LibraryCli.emit (← Ral.BinaryCli.select name width))
      | ["--cost", name, widthText, lhs, rhs] => pure (do
        let some width := widthText.toNat? | .error "invalid width"
        Ral.BinaryCli.costs name width (← Ral.BinaryCli.bits lhs) (← Ral.BinaryCli.bits rhs))
      | [name, widthText, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some width := widthText.toNat? | .error "invalid width"
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.BinaryCli.select name width) input steps cells)
      | _ => pure (.error "usage: --emit OP WIDTH | --cost OP WIDTH LHS_BITS RHS_BITS | OP WIDTH WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
