import Ral.DomainScalar
import Ral.LibraryRunner

namespace Ral.ScalarCli
open LibraryCli DomainScalar

def prepareVerified (name : String) (implementation : V a b) : Except String Program :=
  prepare (imported ("scalar." ++ name) implementation).val

def select (name : String) : Except String Program :=
  match name with
  | "i64-neg" => prepareVerified name i64Negate
  | "i64-sub" => prepareVerified name i64Subtract
  | "i64-mul" => prepareVerified name i64Multiply
  | "intermediate" => prepareVerified name multiplyThenSubtract
  | "big130-neg" => prepareVerified name (bigintNegate 130)
  | "big130-sub" => prepareVerified name (bigintSubtract 130)
  | "big130-double" => prepareVerified name (bigintMultiply 130 2)
  | "big130-minfactor" => prepareVerified name (bigintMultiply 130 (-(2 ^ 63)))
  | "big-invalid" => prepareVerified name (bigintNegate 8193)
  | "rescale-up" => prepareVerified name (decimalRescale 2 3 (-100000) 100000)
  | "rescale-down" => prepareVerified name (decimalRescale 3 2 (-10000) 10000)
  | "round" => prepareVerified name (decimalRound 3 2 (-10000) 10000)
  | "round-small" => prepareVerified name (decimalRound 3 2 (-999) 999)
  | "round-min" => prepareVerified name (decimalRound 18 0 (-(2 ^ 63)) (2 ^ 63 - 1))
  | "round-invalid" => prepareVerified name (decimalRound 2 3 (-100000) 100000)
  | "decimal-mul" => prepareVerified name (decimalProduct 2 2 2 (-10000) 10000)
  | "decimal-overflow" => prepareVerified name (decimalProduct 0 0 18 0 (2 ^ 63 - 1))
  | "decimal-div" => prepareVerified name (decimalDivision 2 2 2 (-10000) 10000)
  | "decimal-div-scale" => prepareVerified name (decimalDivision 0 18 18 (-(2 ^ 63)) (2 ^ 63 - 1))
  | "nominal-wide" => prepareVerified name (convert "Small" "Wide" 0 5 0 10)
  | "nominal-narrow" => prepareVerified name (convert "Wide" "Small" 0 10 0 5)
  | "reduce" => prepareVerified name reduce
  | "balanced" => prepareVerified name balanced
  | "reverse" => prepareVerified name reverseBalanced
  | "inspect" => prepareVerified name inspectOutcome
  | "inspect-optional" => prepareVerified name inspectOptionalOutcome
  | "preserve" => prepareVerified name (preserveResult Signed .boolean)
  | "text8" => prepare (textValid 8)
  | "bytes8" => prepare (bytesValid 8)
  | "text4096" => prepare (textValid 4096)
  | _ => .error "unknown scalar acceptance client"
end Ral.ScalarCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.ScalarCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.ScalarCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.ScalarCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.ScalarCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
