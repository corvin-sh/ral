import Ral.DomainResultUsage
import Ral.LibraryRunner

namespace Ral.ResultUsageCli
open LibraryCli ResultUsageData DomainResultUsage DomainResultUsage.Examples

def select (name : String) : Except String Program :=
  match name with
  | "forward" => prepare (client "result.forward" (forward Nested) (.forward _))
  | "discard" => prepare (client "result.discard" (discard Nested) (.discard _))
  | "inspect" => prepare (client "result.inspect" inspect inspectProof)
  | "nested" => prepare (client "result.nested" inspectNested inspectNestedProof)
  | "partial" => prepare (client "result.partial" partialNested partialNestedProof)
  | "branch" => prepare (client "result.branch" branchLocal branchLocalProof)
  | "optional" => prepare (client "result.optional" inspectOptional inspectOptionalProof)
  | "call" => prepare (client "result.call" callReturn callReturnProof)
  | "project" => prepare (client "result.project" projectedCall projectedCallProof)
  | "record" => prepare (client "result.record" inspectRecord inspectRecordProof)
  | "duplicate" => prepare (client "result.duplicate" (duplicateRecord Examples.Outcome) (.record _))
  | "wrap" => prepare (client "result.wrap" (wrapRight .unit Nested) (.right _ _))
  | "construct" => prepare (client "result.construct"
      (constructResult Examples.Outcome Examples.Outcome constructionId) (.construct _ _ _))
  | "construct-error" => prepare (client "result.construct-error"
      (constructError Examples.Outcome Examples.Outcome constructionId) (.constructErr _ _ _))
  | "constructed-error-match" => prepare (client "result.constructed-error-match"
      (bind (constructError Examples.Outcome Examples.Outcome constructionId) inspectNested)
        (.call (.constructErr _ _ _) inspectNestedProof))
  | "recreate" => prepare (client "result.recreate" recreate recreateProof)
  | "recreate-error" => prepare (client "result.recreate-error" recreateError recreateErrorProof)
  | "recreate-discard" => prepare (client "result.recreate-discard" recreateDiscard recreateDiscardProof)
  | "framed-construction" => prepare (client "result.framed-construction" framedConstruction framedConstructionProof)
  | "constructed-discard" => prepare (client "result.constructed-discard"
      (bind (constructResult Examples.Outcome Examples.Outcome constructionId)
        (discard Nested)) (.call (.construct _ _ _) (.discard _)))
  | "constructed-match" => prepare (client "result.constructed-match"
      (bind (constructResult Examples.Outcome Examples.Outcome constructionId)
        inspectNested) (.call (.construct _ _ _) inspectNestedProof))
  | "coverage" => prepare (DomainScalar.imported "result.coverage-diagnostic" covers).val
  | _ => .error "unknown result usage client"
end Ral.ResultUsageCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.ResultUsageCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.ResultUsageCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.ResultUsageCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.ResultUsageCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
