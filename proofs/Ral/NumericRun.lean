import Ral.BinarySubtract
import Ral.BinaryMultiply
import Ral.FixedWord
import Ral.FixedWordSubtract
import Ral.SignedCompare
import Ral.BinaryNatural
import Ral.BinaryNaturalAdd
import Ral.BinaryNaturalSubtract
import Ral.LibraryRunner

namespace Ral.NumericCli
open LibraryCli PureTerm

/-- Both legs execute the imported provider, retaining rejection as an Option. -/
def fixedRoundTrip (width : Nat) :
    PureFunction (Library.FixedWord.type width) (.option (Library.FixedWord.type width)) :=
  (call (Library.FixedWord.client width).val.fromWord
    (call (Library.FixedWord.client width).val.toWord (ref .zero))).toFunction

/-- Malformed binary lengths must be rejected before the reverse conversion. -/
def wordRoundTrip (width : Nat) :
    PureFunction Library.Binary.word (.option Library.Binary.word) :=
  (cases (call (Library.FixedWord.client width).val.fromWord (ref .zero))
    (left (literal .unit))
    (right (call (Library.FixedWord.client width).val.toWord (ref .zero)))).toFunction

def selectFixed (width : Nat) (operation : String) : Except String Program :=
  match operation with
  | "toWord" => prepare (Library.FixedWord.client width).val.toWord
  | "fromWord" => prepare (Library.FixedWord.client width).val.fromWord
  | "roundtrip" => prepare (fixedRoundTrip width)
  | "wordRoundtrip" => prepare (wordRoundTrip width)
  | "compare" => prepare (Library.FixedWord.client width).val.compare
  | "equal" => prepare (Library.FixedWord.client width).val.equal
  | "lessEqual" => prepare (Library.FixedWord.client width).val.lessEqual
  | "checkedAdd" => prepare (Library.FixedWord.client width).val.checkedAdd
  | "carryAdd" => prepare (Library.FixedWord.carryClient width).val
  | "checkedSubtract" => prepare (Library.FixedWordSubtract.client width).val
  | "borrowSubtract" => prepare (Library.FixedWordSubtract.borrowSubtract width)
  | _ => .error "unknown fixed numeric acceptance client"

def widthOf (text : String) : Except String Nat :=
  match text with
  | "0" => .ok 0
  | "1" => .ok 1
  | "4" => .ok 4
  | "64" => .ok 64
  | _ => .error "numeric acceptance width must be 0, 1, 4, or 64"

/-- Finite structural-input probes, not universal soundness or host refinement. -/
def select (name : String) : Except String Program := do
  match name.splitOn "-" with
  | ["zip"] => prepare Library.BinaryZip.client.val
  | ["natural", "successor"] => prepare Library.BinaryNatural.successorClient.val
  | ["natural", "lessEqual"] => prepare Library.BinaryNatural.lessEqualClient.val
  | ["natural", "equal"] => prepare Library.BinaryNatural.equal
  | ["natural", "length"] => prepare (Library.BinaryNatural.length .unit)
  | ["natural", "add"] => prepare Library.BinaryNaturalAdd.add
  | ["natural", "subtract"] => prepare Library.BinaryNaturalSubtract.subtract
  | ["signed", "compare", width] =>
    let bits ← widthOf width
    if bits = 0 then .error "signed width must be positive"
    else prepare (Library.SignedCompare.client (bits - 1)).val
  | ["subtract", width] => prepare (Library.BinarySubtract.client (← widthOf width)).val
  | ["multiply", width] => prepare (Library.BinaryMultiply.client (← widthOf width)).val
  | ["fixed", operation, width] => selectFixed (← widthOf width) operation
  | _ => .error "unknown numeric acceptance client"

end Ral.NumericCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.NumericCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.NumericCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.NumericCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.NumericCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
