import Ral.BufferedClientProof
import Ral.Observe
import Lean.Data.Json.FromToJson

namespace Ral.VCScenarios

open Lean Std.WP

/-- Existing events make accidental world replacement observable. -/
def pureWorld : World [] .unit := ⟨Environment.empty, [.unit, .unit]⟩

def effectWorld : World [.nat] .nat :=
  ⟨Environment.cons (.nat 2) Environment.empty, [.nat 9, .nat 8]⟩

def publishedWorld : World [.nat] .nat :=
  ⟨Environment.cons (.nat 4) Environment.empty, [.nat 4, .nat 2, .nat 9, .nat 8]⟩

def beforePublication : World [.nat] .nat :=
  ⟨Environment.cons (.nat 4) Environment.empty, [.nat 2, .nat 9, .nat 8]⟩

def suffixEnv : Environment [.unit, .unit, .unit] :=
  Environment.cons .unit (Environment.cons .unit (Environment.cons .unit Environment.empty))

/-- Read and publish the old value, update the store, then publish the new value. -/
def effectPrefix (suffix : Term [.nat] .nat [.unit, .unit, .unit] .nat) :
    Term [.nat] .nat [] .nat :=
  .bind (.emit (.get .zero))
    (.bind (.put .zero (.literal (.nat 4)))
      (.bind (.emit (.get .zero)) suffix))

def effectSuccess : Term [.nat] .nat [] .nat := effectPrefix (.get .zero)
def effectFailure : Term [.nat] .nat [] .nat := effectPrefix (.fail 13)

def publication : Control [.nat] .nat .unit := .returning (.nat 4) (.emit .done)

/-- One actual shared prefix, not an abstract effect model or an observation-only claim. -/
theorem effectPrefix_reaches (suffix : Term [.nat] .nat [.unit, .unit, .unit] .nat) :
    Reaches (.evaluate (effectPrefix suffix) Environment.empty .done) effectWorld
      (.evaluate suffix suffixEnv .done) publishedWorld 15 16 := by
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 0) rfl ?_
  refine Reaches.next (cost := 2) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 2) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  refine Reaches.next (cost := 0) rfl ?_
  refine Reaches.next (cost := 2) rfl ?_
  refine Reaches.next (cost := 1) rfl ?_
  exact .refl

theorem effectSuccess_reaches :
    Reaches (.evaluate effectSuccess Environment.empty .done) effectWorld
      (.returning (.nat 4) .done) publishedWorld 16 16 := by
  have last : Reaches (Control.evaluate (.get .zero) suffixEnv .done) publishedWorld
      (.returning (.nat 4) .done) publishedWorld 1 0 :=
    Reaches.next (cost := 0) rfl .refl
  exact (effectPrefix_reaches (.get .zero)).trans last

theorem effectSuccess_wp (post : Checked .nat → VC.Pred [.nat] .nat)
    (errors : VC.Fault → VC.Pred [.nat] .nat) (steps cells : Nat) :
    wp (Control.evaluate effectSuccess Environment.empty .done) post errors
      effectWorld (16 + steps) (16 + cells) = post (.nat 4) publishedWorld steps cells :=
  VC.wp_reaches_success effectSuccess_reaches steps cells

theorem effectFailure_wp (post : Checked .nat → VC.Pred [.nat] .nat)
    (errors : VC.Fault → VC.Pred [.nat] .nat) (steps cells : Nat) :
    wp (Control.evaluate effectFailure Environment.empty .done) post errors
      effectWorld (15 + (steps + 1)) (16 + cells) =
      errors (.failure 13) publishedWorld steps cells := by
  unfold effectFailure
  rw [VC.wp_reaches (effectPrefix_reaches (.fail 13)) (steps + 1) cells]
  exact VC.wp_fail 13 suffixEnv .done

/-- The world proposed by the emit transition is not committed on cell refusal. -/
theorem publication_refusal_wp (post : Checked .unit → VC.Pred [.nat] .nat)
    (errors : VC.Fault → VC.Pred [.nat] .nat) (steps : Nat) :
    wp publication post errors beforePublication (steps + 1) 1 =
      errors (.resource .cells) beforePublication steps 1 :=
  VC.wp_insufficient_cells
    (next := .returning .unit .done) (final := publishedWorld) (cost := 2)
    (by rfl) (by decide)

/-- Zero steps distinguish an unevaluated get from its already completed result. -/
theorem zero_control_wp (post : Checked .nat → VC.Pred [.nat] .nat)
    (errors : VC.Fault → VC.Pred [.nat] .nat) :
    wp (Control.evaluate (Term.get (store := [.nat]) (event := Ty.nat)
      (context := []) .zero) Environment.empty .done) post errors publishedWorld 0 0 =
        errors (.resource .steps) publishedWorld 0 0 ∧
    wp (Control.returning (.nat 4) .done) post errors publishedWorld 0 0 =
        post (.nat 4) publishedWorld 0 0 :=
  ⟨VC.wp_evaluate_zero _ _ _, VC.wp_done _ _ _ _ _ _⟩

def checkOutcome (label : String) (actual : Outcome store event output)
    (expected : Observation) (stepsLeft cellsLeft : Nat) : IO Unit := do
  unless observe actual == expected do
    throw (IO.userError s!"{label}: expected {reprStr expected}, got {reprStr (observe actual)}")
  unless actual.budget == (stepsLeft, cellsLeft) do
    throw (IO.userError s!"{label}: expected remaining budgets {(stepsLeft, cellsLeft)}, got {actual.budget}")

def outcomeJson (outcome : Outcome store event output) (steps cells : Nat) : Json :=
  Json.mkObj [
    ("actual", .str (reprStr (observe outcome))),
    ("steps", toJson steps), ("cells", toJson cells),
    ("remaining_steps", toJson outcome.budget.1),
    ("remaining_cells", toJson outcome.budget.2),
    ("consumed_steps", toJson (steps - outcome.budget.1)),
    ("consumed_cells", toJson (cells - outcome.budget.2))]

def emitRow (label : String) (runs : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj [
    ("case", .str label), ("evaluations", toJson runs.length),
    ("runs", Json.mkObj runs), ("status", .str "passed")]).compress

def numbers (values : List Nat) : Checked (.list .nat) :=
  Library.sequence (values.map Checked.nat)

def numericBuffer (capacity : Nat) (values : List Nat) : Checked (Library.bufferType .nat) :=
  Library.buffer capacity (values.map Checked.nat)

/-- Costs are computed once per small input; expected contents are supplied independently. -/
def checkAppend (label : String) (capacity : Nat) (old firstChunk secondChunk : List Nat)
    (expected : Option (List Nat)) (surplus : Bool := false) : IO Unit := do
  let function := Library.appendTwo .nat
  let input := Checked.pair (numericBuffer capacity old)
    (Checked.pair (numbers firstChunk) (numbers secondChunk))
  let env : Environment [.product (Library.bufferType .nat) (.product (.list .nat) (.list .nat))] :=
    Environment.cons input Environment.empty
  let steps := function.steps input
  let cells := function.cells input
  let expectedValue : Value := match expected with
    | none => .left .unit
    | some values => .right (numericBuffer capacity values).val
  let wanted := Observation.success (.option (Library.bufferType .nat)) expectedValue [] [.unit, .unit]
  let exactResult := evaluate steps cells function.code env pureWorld
  checkOutcome label exactResult wanted 0 0
  let mut runs := [("exact", outcomeJson exactResult steps cells)]
  if steps > 0 then
    let short := evaluate (steps - 1) cells function.code env pureWorld
    unless observe short == .resource .steps [] [.unit, .unit] && short.budget.1 == 0 do
      throw (IO.userError s!"{label}: one fewer step: {reprStr (observe short)}, {short.budget}")
    runs := runs ++ [("one_fewer_step", outcomeJson short (steps - 1) cells)]
  if cells > 0 then
    let short := evaluate steps (cells - 1) function.code env pureWorld
    unless observe short == .resource .cells [] [.unit, .unit] do
      throw (IO.userError s!"{label}: one fewer cell: {reprStr (observe short)}, {short.budget}")
    runs := runs ++ [("one_fewer_cell", outcomeJson short steps (cells - 1))]
  -- All these actual constructions allocate and take transitions. Keep row counts exact.
  unless steps > 0 && cells > 0 do
    throw (IO.userError s!"{label}: unexpectedly zero construction cost")
  if surplus then
    let result := evaluate (steps + 3) (cells + 5) function.code env pureWorld
    checkOutcome label result wanted 3 5
    runs := runs ++ [("surplus", outcomeJson result (steps + 3) (cells + 5))]
  emitRow label runs

def appendScenarios : IO Unit := do
  checkAppend "vc-append-exact-capacity" 3 [2] [1] [0] (some [2,1,0])
  checkAppend "vc-append-surplus-capacity" 5 [2] [0] [1] (some [2,0,1]) true
  checkAppend "vc-append-empty-first" 2 [1] [] [0] (some [1,0])
  checkAppend "vc-append-empty-second" 2 [1] [0] [] (some [1,0])
  checkAppend "vc-append-empty-chunks" 2 [1] [] [] (some [1])
  checkAppend "vc-append-duplicates-ordered" 5 [2,1] [2] [1,2] (some [2,1,2,1,2])
  checkAppend "vc-append-zero-capacity-empty" 0 [] [] [] (some [])
  checkAppend "vc-append-first-rejection" 1 [1] [2] [] none
  checkAppend "vc-append-second-rejection" 2 [1] [2] [0] none
  checkAppend "vc-append-invalid-old" 1 [1,2] [] [] none

def checkEffect (label : String) (term : Term [.nat] .nat [] .nat)
    (steps cells : Nat) (wanted : Observation) (leftSteps leftCells : Nat) : IO Unit := do
  let result := evaluate steps cells term Environment.empty effectWorld
  checkOutcome label result wanted leftSteps leftCells
  emitRow label [("evaluation", outcomeJson result steps cells)]

def effectScenarios : IO Unit := do
  let complete := Observation.success .nat (.nat 4) [.nat 4] [.nat 8, .nat 9, .nat 2, .nat 4]
  checkEffect "vc-effects-exact" effectSuccess 16 16 complete 0 0
  checkEffect "vc-effects-surplus" effectSuccess 19 21 complete 3 5
  checkEffect "vc-effects-failure-reached-world" effectFailure 19 21
    (.failure 13 [.nat 4] [.nat 8, .nat 9, .nat 2, .nat 4]) 3 5
  checkEffect "vc-effects-step-reached-prefix" effectSuccess 13 16
    (.resource .steps [.nat 4] [.nat 8, .nat 9, .nat 2]) 0 3
  checkEffect "vc-effects-cell-refuses-publication" effectSuccess 16 14
    (.resource .cells [.nat 4] [.nat 8, .nat 9, .nat 2]) 2 1
  let refused := execute 4 1 publication beforePublication
  checkOutcome "vc-publication-refusal" refused
    (.resource .cells [.nat 4] [.nat 8, .nat 9, .nat 2]) 3 1
  emitRow "vc-publication-refusal" [("execution", outcomeJson refused 4 1)]
  let committed := execute 4 7 publication beforePublication
  checkOutcome "vc-publication-surplus" committed
    (.success .unit .unit [.nat 4] [.nat 8, .nat 9, .nat 2, .nat 4]) 3 5
  emitRow "vc-publication-surplus" [("execution", outcomeJson committed 4 7)]
  let zero := evaluate 0 0 (Term.get (context := []) .zero) Environment.empty publishedWorld
  checkOutcome "vc-zero-steps-evaluate" zero
    (.resource .steps [.nat 4] [.nat 8, .nat 9, .nat 2, .nat 4]) 0 0
  emitRow "vc-zero-steps-evaluate" [("evaluation", outcomeJson zero 0 0)]
  let done := execute 0 0 (Control.returning (.nat 4) .done) publishedWorld
  checkOutcome "vc-zero-steps-done" done complete 0 0
  emitRow "vc-zero-steps-done" [("execution", outcomeJson done 0 0)]

end Ral.VCScenarios

def main : IO Unit := do
  Ral.VCScenarios.appendScenarios
  Ral.VCScenarios.effectScenarios
