import Ral.LibraryArithmetic
import Ral.LibrarySequence
import Ral.LibraryBuffer
import Ral.LibraryEncoding
import Ral.LibraryMap
import Ral.LibrarySort
import Ral.LibraryEquality
import Ral.CompilerSymbols
import Ral.CompilerPreparation
import Ral.Observe
import Lean.Data.Json.FromToJson

namespace Ral.Library.Scenarios

open Lean

def initialWorld : World [] .unit := ⟨Environment.empty, [.unit]⟩

def emit (group label : String) (result : Outcome [] .unit output)
    (stepBudget cellBudget evaluations : Nat) (fixedBudget : Bool) (boundaries : List String) : IO Unit := do
  let remaining := result.budget
  IO.println (Json.mkObj [
    ("case", .str label),
    ("group", .str group),
    ("actual", .str (reprStr (observe result))),
    ("steps", toJson stepBudget),
    ("cells", toJson cellBudget),
    ("consumed_steps", toJson (stepBudget - remaining.1)),
    ("consumed_cells", toJson (cellBudget - remaining.2)),
    ("remaining_steps", toJson remaining.1),
    ("remaining_cells", toJson remaining.2),
    ("fixed_budget", toJson fixedBudget),
    ("boundaries_passed", toJson true),
    ("evaluations", toJson evaluations),
    ("boundaries", toJson boundaries),
    ("status", .str "passed")]).compress

def check (group label : String) (function : PureFunction input output) (value : Checked input)
    (expected : Value) : IO Unit := do
  let steps := function.steps value
  let cells := function.cells value
  let result := evaluate steps cells function.code (Environment.empty.cons value) initialWorld
  let actual := observe result
  let wanted := Observation.success output expected [] [.unit]
  unless actual == wanted do throw (IO.userError s!"{label}: {repr actual} != {repr wanted}")
  match result with
  | .success _ _ 0 0 => pure ()
  | _ => throw (IO.userError s!"{label}: incorrect exact budgets")
  let shortSteps := observe (evaluate (steps - 1) cells function.code (Environment.empty.cons value) initialWorld)
  unless shortSteps == .resource .steps [] [.unit] do
    throw (IO.userError s!"{label}: one fewer step did not reject: {repr shortSteps}")
  if cells > 0 then
    let shortCells := observe (evaluate steps (cells - 1) function.code (Environment.empty.cons value) initialWorld)
    unless shortCells == .resource .cells [] [.unit] do
      throw (IO.userError s!"{label}: one fewer cell did not reject: {repr shortCells}")
  emit group label result steps cells (if cells > 0 then 3 else 2) false
    (["expected-output", "world-preserved", "exact-leftover-zero", "one-fewer-step"] ++
      if cells > 0 then ["one-fewer-cell"] else ["zero-cell-budget"])

def numbers (values : List Nat) : Checked (.list .nat) :=
  Library.sequence (values.map Checked.nat)

def arithmetic : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "arithmetic"
  check "add-zero" Library.add (.pair (.nat 0) (.nat 0)) (.nat 0)
  check "add-positive" Library.add (.pair (.nat 12) (.nat 17)) (.nat 29)
  check "add-wide-nat" Library.add (.pair (.nat 2) (.nat 340282366920938463463374607431768211455)) (.nat 340282366920938463463374607431768211457)
  check "pred-zero" Library.predecessor (.nat 0) (.nat 0)
  check "pred-one" Library.predecessor (.nat 1) (.nat 0)
  check "pred-positive" Library.predecessor (.nat 21) (.nat 20)
  check "sub-underflow" Library.subtract (.pair (.nat 3) (.nat 7)) (.nat 0)
  check "sub-positive" Library.subtract (.pair (.nat 9) (.nat 4)) (.nat 5)
  check "sub-equal" Library.subtract (.pair (.nat 5) (.nat 5)) (.nat 0)
  check "zero-true" Library.isZero (.nat 0) (.left .unit)
  check "zero-false" Library.isZero (.nat 7) (.right .unit)
  check "le-equal" Library.lessEqual (.pair (.nat 5) (.nat 5)) (.left .unit)
  check "le-less" Library.lessEqual (.pair (.nat 3) (.nat 7)) (.left .unit)
  check "le-greater" Library.lessEqual (.pair (.nat 8) (.nat 2)) (.right .unit)

def sequences : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "sequence"
  check "length-empty" (Library.length .nat) (numbers []) (.nat 0)
  check "length-many" (Library.length .nat) (numbers [8,3,8,1]) (.nat 4)
  check "head-empty" (Library.head .nat) (numbers []) (.left .unit)
  check "head-first" (Library.head .nat) (numbers [8,3]) (.right (.nat 8))
  check "tail-empty" (Library.tail .nat) (numbers []) (numbers []).val
  check "tail-many" (Library.tail .nat) (numbers [8,3,1]) (numbers [3,1]).val
  check "map-empty" (Library.map PureFunction.successor) (numbers []) (numbers []).val
  check "map-successor" (Library.map PureFunction.successor) (numbers [8,3,0]) (numbers [9,4,1]).val
  check "map-composed" (Library.map (PureFunction.successor.compose PureFunction.successor)) (numbers [0,9]) (numbers [2,11]).val
  check "drop-zero" (Library.drop .nat) (.pair (.nat 0) (numbers [8,3])) (numbers [8,3]).val
  check "drop-one" (Library.drop .nat) (.pair (.nat 1) (numbers [8,3])) (numbers [3]).val
  check "drop-beyond" (Library.drop .nat) (.pair (.nat 5) (numbers [8,3])) (numbers []).val
  check "index-first" (Library.index .nat) (.pair (.nat 0) (numbers [8,3])) (.right (.nat 8))
  check "index-last" (Library.index .nat) (.pair (.nat 1) (numbers [8,3])) (.right (.nat 3))
  check "index-at-length" (Library.index .nat) (.pair (.nat 2) (numbers [8,3])) (.left .unit)
  check "index-empty" (Library.index .nat) (.pair (.nat 0) (numbers [])) (.left .unit)
  check "append-empty" (Library.append .nat) (.pair (numbers []) (numbers [])) (numbers []).val
  check "append-left-empty" (Library.append .nat) (.pair (numbers []) (numbers [2,1])) (numbers [2,1]).val
  check "append-right-empty" (Library.append .nat) (.pair (numbers [2,1]) (numbers [])) (numbers [2,1]).val
  check "append-order" (Library.append .nat) (.pair (numbers [8,3]) (numbers [2,1])) (numbers [8,3,2,1]).val

def numericBuffer (capacity : Nat) (values : List Nat) : Checked (Library.bufferType .nat) :=
  Library.buffer capacity (values.map Checked.nat)

def buffers : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "buffer"
  check "empty-zero-capacity" (Library.emptyBuffer .nat) (BinaryNatural.encode 0) (numericBuffer 0 []).val
  check "empty-positive-capacity" (Library.emptyBuffer .nat) (BinaryNatural.encode 3) (numericBuffer 3 []).val
  check "append-empty-zero" (Library.bufferAppend .nat) (.pair (numericBuffer 0 []) (numbers [])) (.right (numericBuffer 0 []).val)
  check "append-full-exact" (Library.bufferAppend .nat) (.pair (numericBuffer 3 [8]) (numbers [3,1])) (.right (numericBuffer 3 [8,3,1]).val)
  check "append-over-capacity" (Library.bufferAppend .nat) (.pair (numericBuffer 2 [8]) (numbers [3,1])) (.left .unit)
  check "append-invalid-old" (Library.bufferAppend .nat) (.pair (numericBuffer 1 [8,3]) (numbers [])) (.left .unit)
  check "append-full-empty" (Library.bufferAppend .nat) (.pair (numericBuffer 2 [8,3]) (numbers [])) (.right (numericBuffer 2 [8,3]).val)
  check "read-last" (Library.bufferRead .nat) (.pair (.nat 1) (numericBuffer 2 [8,3])) (.right (.nat 3))
  check "read-at-length" (Library.bufferRead .nat) (.pair (.nat 2) (numericBuffer 4 [8,3])) (.left .unit)
  check "range-zero-valid" (Library.boundedNat 0) (.nat 0) (.right (.nat 0))
  check "range-zero-invalid" (Library.boundedNat 0) (.nat 1) (.left .unit)
  check "byte-zero" Library.byte (.nat 0) (.right (.nat 0))
  check "byte-last" Library.byte (.nat 255) (.right (.nat 255))
  check "byte-invalid" Library.byte (.nat 256) (.left .unit)

def encoding : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "encoding"
  check "equal-zero" Library.equal (.pair (.nat 0) (.nat 0)) (.left .unit)
  check "equal-positive" Library.equal (.pair (.nat 7) (.nat 7)) (.left .unit)
  check "different-less" Library.equal (.pair (.nat 3) (.nat 7)) (.right .unit)
  check "different-greater" Library.equal (.pair (.nat 7) (.nat 3)) (.right .unit)
  check "frame-empty" Library.frame (numbers []) (numbers [0]).val
  check "frame-payload" Library.frame (numbers [2,255]) (numbers [2,2,255]).val
  check "unframe-empty-input" Library.unframe (numbers []) (.left .unit)
  check "unframe-zero-header" Library.unframe (numbers [0]) (.right (numbers []).val)
  check "unframe-valid" Library.unframe (numbers [2,2,255]) (.right (numbers [2,255]).val)
  check "unframe-truncated" Library.unframe (numbers [2,8]) (.left .unit)
  check "unframe-trailing" Library.unframe (numbers [1,8,3]) (.left .unit)
  check "unframe-zero-with-tail" Library.unframe (numbers [0,8]) (.left .unit)
  check "frame-roundtrip" (Library.frame.compose Library.unframe) (numbers [0,255,3]) (.right (numbers [0,255,3]).val)

def numericEntries (values : List (Nat × Nat)) : Checked (.list (.product .nat .nat)) :=
  Library.entries (values.map fun (key, value) => (key, Checked.nat value))

def maps : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "map"
  check "lookup-empty" (Library.mapLookup .nat) (.pair (.nat 0) (numericEntries [])) (.left .unit)
  check "lookup-first" (Library.mapLookup .nat) (.pair (.nat 2) (numericEntries [(2,8),(3,9)])) (.right (.nat 8))
  check "lookup-last" (Library.mapLookup .nat) (.pair (.nat 3) (numericEntries [(2,8),(3,9)])) (.right (.nat 9))
  check "lookup-absent" (Library.mapLookup .nat) (.pair (.nat 1) (numericEntries [(2,8),(3,9)])) (.left .unit)
  check "lookup-shadow" (Library.mapLookup .nat) (.pair (.nat 2) (numericEntries [(2,8),(2,9)])) (.right (.nat 8))
  check "put-empty" (Library.mapPut .nat) (.pair (.nat 0) (.pair (.nat 7) (numericEntries []))) (numericEntries [(0,7)]).val
  check "put-shadow" (Library.mapPut .nat) (.pair (.nat 2) (.pair (.nat 4) (numericEntries [(2,8),(3,9)]))) (numericEntries [(2,4),(2,8),(3,9)]).val
  check "erase-empty" (Library.mapErase .nat) (.pair (.nat 0) (numericEntries [])) (numericEntries []).val
  check "erase-first" (Library.mapErase .nat) (.pair (.nat 2) (numericEntries [(2,8),(3,9)])) (numericEntries [(3,9)]).val
  check "erase-last" (Library.mapErase .nat) (.pair (.nat 3) (numericEntries [(2,8),(3,9)])) (numericEntries [(2,8)]).val
  check "erase-absent" (Library.mapErase .nat) (.pair (.nat 1) (numericEntries [(2,8),(3,9)])) (numericEntries [(2,8),(3,9)]).val
  check "erase-all-shadowed" (Library.mapErase .nat) (.pair (.nat 2) (numericEntries [(2,8),(3,9),(2,4)])) (numericEntries [(3,9)]).val
  let payload := Library.sequence [Checked.nat 65, Checked.nat 66]
  check "lookup-sequence-value" (Library.mapLookup (.list .nat))
    (.pair (.nat 1) (Library.entries [(1,payload)])) (.right payload.val)
  -- Fixed refusal probe: never request the enormous exact cost for this key.
  let large := Checked.pair (Checked.nat 340282366920938463463374607431768211456) (numericEntries [(1,8)])
  let result := evaluate 100 100 (Library.mapLookup .nat).code (Environment.empty.cons large) initialWorld
  let actual := observe result
  unless actual == .resource .steps [] [.unit] do
    throw (IO.userError s!"wide-key-fixed-budget: {repr actual}")
  emit "map" "wide-key-fixed-budget" result 100 100 1 true ["fixed-step-refusal", "world-preserved"]

def records (values : List (Nat × Nat)) : Checked (.list (.product .nat .nat)) :=
  Library.sequence (values.map fun (key, payload) => Checked.pair (.nat key) (.nat payload))

def sorting : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "sort"
  check "insert-empty" (Library.sortInsert Library.ascending) (.pair (.nat 2) (numbers [])) (numbers [2]).val
  check "insert-first" (Library.sortInsert Library.ascending) (.pair (.nat 0) (numbers [1,3])) (numbers [0,1,3]).val
  check "insert-middle" (Library.sortInsert Library.ascending) (.pair (.nat 2) (numbers [1,3])) (numbers [1,2,3]).val
  check "insert-last" (Library.sortInsert Library.ascending) (.pair (.nat 4) (numbers [1,3])) (numbers [1,3,4]).val
  check "insert-duplicate" (Library.sortInsert Library.ascending) (.pair (.nat 3) (numbers [1,3])) (numbers [1,3,3]).val
  check "sort-empty" (Library.sort Library.ascending) (numbers []) (numbers []).val
  check "sort-single" (Library.sort Library.ascending) (numbers [4]) (numbers [4]).val
  check "sort-ascending" (Library.sort Library.ascending) (numbers [1,2,3]) (numbers [1,2,3]).val
  check "sort-reversed" (Library.sort Library.ascending) (numbers [3,2,1]) (numbers [1,2,3]).val
  check "sort-duplicates" (Library.sort Library.ascending) (numbers [3,1,3,0,1]) (numbers [0,1,1,3,3]).val
  check "sort-descending-instance" (Library.sort Library.descending) (numbers [1,9,3,9]) (numbers [9,9,3,1]).val
  check "sort-record-instance" (Library.sort (Library.byKey .nat)) (records [(2,10),(1,20),(2,30)]) (records [(1,20),(2,10),(2,30)]).val
  check "sort-mixed" (Library.sort Library.ascending) (numbers [8,3,5,1,0,9,2,7,6,4]) (numbers [0,1,2,3,4,5,6,7,8,9]).val

def nested (values : List (List Nat)) : Checked (.list (.list .nat)) :=
  Library.sequence (values.map numbers)

def equality : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "equality"
  let comparison := Library.sequenceEqual Library.natEquality
  check "sequence-equal-empty" comparison (.pair (numbers []) (numbers [])) (.left .unit)
  check "sequence-equal-left-empty" comparison (.pair (numbers []) (numbers [1])) (.right .unit)
  check "sequence-equal-right-empty" comparison (.pair (numbers [1]) (numbers [])) (.right .unit)
  check "sequence-equal-same" comparison (.pair (numbers [1,2,3]) (numbers [1,2,3])) (.left .unit)
  check "sequence-equal-first-diff" comparison (.pair (numbers [0,2,3]) (numbers [1,2,3])) (.right .unit)
  check "sequence-equal-last-diff" comparison (.pair (numbers [1,2,3]) (numbers [1,2,4])) (.right .unit)
  check "sequence-equal-left-prefix" comparison (.pair (numbers [1,2]) (numbers [1,2,3])) (.right .unit)
  check "sequence-equal-right-prefix" comparison (.pair (numbers [1,2,3]) (numbers [1,2])) (.right .unit)
  check "sequence-equal-raw-name" comparison (.pair (numbers [97,98]) (numbers [97,98])) (.left .unit)
  let structural := Library.sequenceEqual (Library.sequenceEquality Library.natEquality)
  check "nested-sequence-equal" structural (.pair (nested [[1],[2,3]]) (nested [[1],[2,3]])) (.left .unit)
  check "nested-sequence-different" structural (.pair (nested [[1],[2,3]]) (nested [[1],[2]])) (.right .unit)

def names (capacity : Nat) (values : List (List Nat)) : Checked (Library.bufferType (.list .nat)) :=
  Library.buffer capacity (values.map numbers)

def symbols : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "symbols"
  let allocate := Library.arenaAllocate .nat
  check "arena-first-slot" allocate (.pair (numericBuffer 1 []) (.nat 7)) (.right (.pair (.nat 0) (numericBuffer 1 [7]).val))
  check "arena-fresh-id" allocate (.pair (numericBuffer 3 [8,9]) (.nat 7)) (.right (.pair (.nat 2) (numericBuffer 3 [8,9,7]).val))
  check "arena-full" allocate (.pair (numericBuffer 2 [8,9]) (.nat 7)) (.left .unit)
  check "arena-invalid-capacity" allocate (.pair (numericBuffer 1 [8,9]) (.nat 7)) (.left .unit)
  let lookup := Library.findIndex Library.natEquality
  check "find-empty" lookup (.pair (.nat 0) (numbers [])) (.left .unit)
  check "find-first-shadow" lookup (.pair (.nat 2) (numbers [1,2,2])) (.right (.nat 1))
  check "find-last" lookup (.pair (.nat 3) (numbers [1,2,3])) (.right (.nat 2))
  check "find-missing" lookup (.pair (.nat 3) (numbers [1,2,2])) (.left .unit)
  let internNames := Library.intern (Library.sequenceEquality Library.natEquality)
  check "symbols-empty-name" internNames (.pair (names 1 []) (numbers [])) (.right (.pair (.nat 0) (names 1 [[]]).val))
  check "symbols-new" internNames (.pair (names 3 [[1],[2]]) (numbers [3])) (.right (.pair (.nat 2) (names 3 [[1],[2],[3]]).val))
  check "symbols-reuse-when-full" internNames (.pair (names 2 [[1],[2]]) (numbers [2])) (.right (.pair (.nat 1) (names 2 [[1],[2]]).val))
  check "symbols-full-missing" internNames (.pair (names 2 [[1],[2]]) (numbers [3])) (.left .unit)
  check "symbols-prefix-not-equal" internNames (.pair (names 3 [[1],[1,2]]) (numbers [1,2,3])) (.right (.pair (.nat 2) (names 3 [[1],[1,2],[1,2,3]]).val))
  check "symbols-raw-ascii-name" internNames (.pair (names 1 [[97,98]]) (numbers [97,98])) (.right (.pair (.nat 0) (names 1 [[97,98]]).val))
  check "symbols-first-existing-id" internNames (.pair (names 3 [[1],[1]]) (numbers [1])) (.right (.pair (.nat 0) (names 3 [[1],[1]]).val))

def tokens (values : List (Nat × Nat × Nat)) : Checked (.list Library.tokenType) :=
  Library.sequence (values.map fun value => Library.token value.1 value.2.1 value.2.2)

def prepared (label : String) (capacity : Nat) (input valid rejected : List (Nat × Nat × Nat)) : IO Unit :=
  check "compiler" label Library.prepareTokens (.pair (.nat capacity) (tokens input)) (.pair (tokens valid).val (tokens rejected).val)

def compiler : IO Unit := do
  let check := fun {input output : Ty} => check (input := input) (output := output) "compiler"
  let validate := Library.validateToken
  check "token-empty-source-eof" validate (.pair (.nat 0) (Library.token 0 0 7)) (.right (Library.token 0 0 7).val)
  check "token-exact-end" validate (.pair (.nat 5) (Library.token 2 3 4)) (.right (Library.token 2 3 4).val)
  check "token-empty-at-eof" validate (.pair (.nat 5) (Library.token 5 0 4)) (.right (Library.token 5 0 4).val)
  check "token-crosses-end" validate (.pair (.nat 5) (Library.token 2 4 4)) (.left .unit)
  check "token-start-after-end" validate (.pair (.nat 5) (Library.token 6 0 4)) (.left .unit)
  let readToken := Library.tokenRead .nat
  check "token-read-first" readToken (.pair (numbers [9,8,7,6]) (.pair (Library.token 1 2 3) (.nat 0))) (.right (.nat 8))
  check "token-read-last" readToken (.pair (numbers [9,8,7,6]) (.pair (Library.token 1 2 3) (.nat 1))) (.right (.nat 7))
  check "token-read-reject-relative-bound" readToken (.pair (numbers [9,8,7,6]) (.pair (Library.token 1 2 3) (.nat 2))) (.left .unit)
  check "token-read-empty-span" readToken (.pair (numbers [9,8,7,6]) (.pair (Library.token 1 0 3) (.nat 0))) (.left .unit)
  check "token-read-invalid-span-safe" readToken (.pair (numbers [9,8,7,6]) (.pair (Library.token 4 2 3) (.nat 0))) (.left .unit)
  check "diagnostics-empty" Library.orderDiagnostics (tokens []) (tokens []).val
  check "diagnostics-retain-duplicates" Library.orderDiagnostics (tokens [(3,2,7),(1,1,8),(2,0,6),(1,1,8)]) (tokens [(1,1,8),(1,1,8),(2,0,6),(3,2,7)]).val
  prepared "prepare-empty" 0 [] [] []
  prepared "prepare-all-valid-order-retained" 5 [(2,2,3),(0,1,1),(5,0,9)] [(2,2,3),(0,1,1),(5,0,9)] []
  prepared "prepare-all-invalid-ordered" 0 [(3,0,3),(1,0,1),(2,0,2)] [] [(1,0,1),(2,0,2),(3,0,3)]
  prepared "prepare-mixed-no-loss" 5 [(2,2,3),(8,1,4),(5,0,9),(4,2,2),(0,1,1),(8,1,4)] [(2,2,3),(5,0,9),(0,1,1)] [(4,2,2),(8,1,4),(8,1,4)]
  prepared "prepare-boundary-distinction" 0 [(0,0,3),(0,1,4)] [(0,0,3)] [(0,1,4)]

def runAll : IO Unit := do
  arithmetic
  sequences
  buffers
  encoding
  maps
  sorting
  equality
  symbols
  compiler

end Ral.Library.Scenarios

def main : IO Unit := Ral.Library.Scenarios.runAll
