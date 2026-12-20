import Ral.DomainRelationalSourceExamples
import Ral.DomainRelationalJsonSize
import Ral.DomainRelationalPublication
import Ral.DomainCollectionLaws
import Ral.LibraryRunner

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.RelationalCollectionCli
open PureTerm Library SnapshotData DomainRelationalData LibraryCli
open DomainRelationalCollectionExamples
open Library.StructuralEquality

/-- Scalar table slice with exact ASCII-x run-length Text, signed amount,
    used/limit invariant and complete protected provenance. Padding is carried
    in the output, not an asserted out-of-band serializer measurement. -/
abbrev Item := DomainRelationalJsonSize.ScalarItem
abbrev Row := Ty.product Item (.product .nat (.product .nat (.list .nat)))

def rowId : PureFunction Row (FixedWord.type 63) := (fst _ _).compose (fst _ _)
def rowOrder : Order Row where
  compare := (fork ((fst _ _).compose rowId) ((snd _ _).compose rowId)).compose (fixedOrder 63).compare
  le a b := (fixedOrder 63).le a.parts.1.parts.1 b.parts.1.parts.1
  compare_spec a b := by
    rw [PureFunction.compose_meaning, fork_spec]
    simp only [PureFunction.compose_meaning, fst_spec, snd_spec, Checked.parts_pair, rowId]
    exact (fixedOrder 63).compare_spec a.parts.1.parts.1 b.parts.1.parts.1
  transitive := by intro a b c ab bc; exact (fixedOrder 63).transitive _ _ _ ab bc
  total := by intro a b; exact (fixedOrder 63).total _ _

def rowValid : PureFunction Row .boolean :=
  let used := (snd Item _).compose (fst .nat _)
  let limit := (snd Item _).compose ((snd .nat _).compose (fst .nat _))
  conjunction (le used limit) (le limit (number 100))

/-- The byte callback is an imported computational serializer-size client,
    independent of the materializer's checked byte accumulation/admission. -/
def scalarPlan (cardinality : Cardinality := .many) : Plan Row Item where
  select := constant (boolean true)
  valid := rowValid
  project := fst _ _
  sources := (snd _ _).compose ((snd _ _).compose (snd _ _))
  bytes := DomainRelationalJsonSize.scalarClient.val
  order := rowOrder
  delta := some ((fst _ _).compose ((snd _ _).compose (fst _ _)))
  cardinality := cardinality

def filteredPlan : Plan Row Item :=
  { scalarPlan with select :=
      (fork rowId (constant (FixedWord.ofNat 63 2))).compose (fixedEquality 63).compare }

def typedDeclared (query : Query) : PureFunction
    (.product Binding (.product (.list Link) (.list Document)))
    (.option (DomainRelationalData.Content Projection)) :=
  (fork (fst _ _) ((snd _ _).compose (DomainRelational.join foreignPredicate))).compose
    (DomainRelational.declaredMaterialize links (some documents) [linkEdge] query
      (linkPlan DomainRelationalJsonSize.typedClient.val))

/-- The positive path joins actual input tables before invoking the concrete
    source-certified client. Descriptor variations retain the generic path. -/
def typedSource : PureFunction
    (.product Binding (.product (.list Link) (.list Document)))
    (.option (DomainRelationalData.Content Projection)) :=
  (fork (fst _ _) ((snd _ _).compose (DomainRelational.join foreignPredicate))).compose
    DomainRelationalSourceExamples.typedSourceClient.val

/-- Every operation selector names an actual public client or composition.
    There is no selector that returns its oracle's expected value. -/
def select (name : String) : Except String Program :=
  match name with
  | "materialize" => prepare (DomainRelational.client scalarPlan).val
  | "materialize-filter" => prepare (DomainRelational.client filteredPlan).val
  | "materialize-optional" => prepare (DomainRelational.client (scalarPlan .optional)).val
  | "materialize-one" => prepare (DomainRelational.client (scalarPlan .one)).val
  | "pipeline" => prepare (DomainRelationalSnapshot.client scalarPlan).create
  | "scalar-json-size" => prepare DomainRelationalJsonSize.scalarClient.val
  | "typed-json-size" => prepare DomainRelationalJsonSize.typedClient.val
  | "create" => prepare (DomainSnapshot.productionClient Item Totals).create
  | "continue" => prepare (DomainSnapshot.productionClient Item Totals).continueSnapshot
  | "group" => prepare (DomainCollection.groupClient (fixedKeyOrder 64) (fixedEquality 64) 5 5 (by decide)).val
  | "group-small" => prepare (DomainCollection.groupClient (fixedKeyOrder 64) (fixedEquality 64) 2 5 (by decide)).val
  | "group-count" => prepare (DomainCollection.groupClient (fixedKeyOrder 64) (fixedEquality 64) 5 1 (by decide)).val
  | "merge" => prepare (DomainCollection.mergeClient (fixedKeyOrder 64) Binary.word Binary.word 5).val
  | "merge-zero" => prepare (DomainCollection.mergeClient (fixedKeyOrder 64) Binary.word Binary.word 0).val
  | "fold" => prepare DomainCollection.foldClient.val
  | "fold-range" => prepare paramFoldClient
  | "fold-positive" => prepare (DomainCollectionRange.client
      (signedLiteral 1 (by decide)) (signedLiteral 10 (by decide))).val
  | "owner-tenant" => prepare (ownerTenantFilter
      (.product (FixedWord.type 63) (FixedWord.type 63)) (fst _ _) (snd _ _)
      (FixedWord.ofNat 63 1) (FixedWord.ofNat 63 10))
  | "detail-equality" => prepare
      (productEquality labelEquality
        (productEquality labelEquality (productEquality natEquality natEquality))).compare
  | "typed-join" => prepare (DomainRelational.join foreignPredicate)
  | "typed-declared" => prepare typedSource
  | "typed-bad-order" => prepare (typedDeclared { linkQuery with order := ["b.detail"] })
  | "typed-bad-sum" => prepare (typedDeclared { linkQuery with aggregate := .sum "b.detail" })
  | "typed-empty-project" => prepare (typedDeclared { linkQuery with projection := [] })
  | "typed-empty-order" => prepare (typedDeclared { linkQuery with order := [] })
  | "typed-bad-alias" => prepare (typedDeclared { linkQuery with projection := ["c.id"] })
  | "typed-page-zero" => prepare (typedDeclared { linkQuery with limit := 0 })
  | "typed-page-hundred" => prepare (typedDeclared { linkQuery with limit := 100 })
  | "typed-page-over" => prepare (typedDeclared { linkQuery with limit := 101 })
  | "typed-no-edge" => prepare
      ((fork (fst _ _) ((snd _ _).compose (DomainRelational.join foreignPredicate))).compose
        (DomainRelational.declaredMaterialize links (some documents) [] linkQuery
          (linkPlan DomainRelationalJsonSize.typedClient.val)))
  | _ => .error "unknown relational/collection acceptance client"

end Ral.RelationalCollectionCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
    | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.RelationalCollectionCli.select name))
    | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.RelationalCollectionCli.select name) input)
    | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.RelationalCollectionCli.select name) input (← Lean.Json.parse budgets))
    | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.RelationalCollectionCli.select name) input steps cells)
    | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
        IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
        return 1
  catch error =>
    IO.eprintln error.toString
    return 2
