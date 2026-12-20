import Ral.SignedWord
import Ral.OrderedCollection
import Ral.LibraryRunner

namespace Ral.ValueCli
open LibraryCli PureTerm

/-- Width names below are actual widths; SignedWord's parameter is width minus one. -/
def signedClient (m : Nat) :=
  Module.importDefinition (Library.SignedWord.definition m)
    (Library.SignedWord.specification m) (Library.SignedWord.certificate m) True.intro

/-- Unit sets are derived from the imported map implementation, not a second provider. -/
def setInsertClient : PureFunction (OrderedCollection.Query .unit) (OrderedCollection.Collection .unit) :=
  (call (OrderedCollection.client .unit).val.put
    (pair (pair (first (ref .zero)) (literal .unit)) (second (ref .zero)))).toFunction

/-- The second insertion consumes the first result, exercising idempotence end to end. -/
def setInsertTwiceClient : PureFunction (OrderedCollection.Query .unit) (OrderedCollection.Collection .unit) :=
  (bind (call setInsertClient (ref .zero))
    (call setInsertClient (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

/-- Finite host acceptance only: no native signed scalar, heterogeneous key order,
    production capacity/ownership, or physical allocation refinement is asserted. -/
def select (name : String) : Except String Program :=
  match name with
  | "signed-add-1" => prepare (signedClient 0).val
  | "signed-add-4" => prepare (signedClient 3).val
  | "signed-add-64" => prepare Library.SignedWord.i64Client.val
  | "map-put" => prepare (OrderedCollection.client .nat).val.put
  | "map-lookup" => prepare (OrderedCollection.client .nat).val.lookup
  | "map-erase" => prepare (OrderedCollection.client .nat).val.erase
  | "set-insert" => prepare setInsertClient
  | "set-insert-twice" => prepare setInsertTwiceClient
  | "set-lookup" => prepare (OrderedCollection.client .unit).val.lookup
  | "set-erase" => prepare (OrderedCollection.client .unit).val.erase
  | _ => .error "unknown value acceptance client"

end Ral.ValueCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.ValueCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.ValueCli.select name) input)
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.ValueCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
