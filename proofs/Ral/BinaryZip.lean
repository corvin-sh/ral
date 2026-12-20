import Ral.BinaryZipData
import Ral.Module
import Ral.SequenceTraversal

namespace Ral.Library.BinaryZip

open PureTerm
open Binary (word bitPair encode encodePair encodePairs decode)
open Traversal (reverseBody reverseBody_spec)

/-- Keep the existing length construction as a body, so a call shares its run. -/
private def countBody (item : Ty) : PureTerm [.list item] .nat :=
  sequenceFold (ref .zero) (lengthBody item [.list item])

private theorem countBody_spec (values : List (Checked item)) :
    ((countBody item).run (Environment.empty.cons (sequence values))).value =
      .nat values.length :=
  length_spec values

private theorem reversePairs_spec (values : List (Bool × Bool)) :
    ((reverseBody bitPair).run (Environment.empty.cons (encodePairs values))).value =
      encodePairs values.reverse := by
  simpa only [encodePairs, List.map_reverse] using
    reverseBody_spec (values.map encodePair)

private def scanState : Ty := .product word (.product word (.list bitPair))

private def encodeState (lhs rhs : List Bool) (acc : List (Bool × Bool)) : Checked scanState :=
  .pair (encode lhs) (.pair (encode rhs) (encodePairs acc))

private def encodeScan : Option (List Bool × List (Bool × Bool)) → Checked (.option scanState)
  | none => .left .unit
  | some (rhs, acc) => .right (encodeState [] rhs acc)

/-- One pair of heads per iteration. An early exhausted operand makes failure
    sticky; the final right suffix is checked separately. -/
private def scanStep (context : List Ty) :
    PureTerm (.nat :: .option scanState :: context) (.option scanState) :=
  cases (ref (.successor .zero))
    (left (literal .unit))
    (cases (unroll (first (ref .zero)))
      (left (literal .unit))
      (cases (unroll (first (second (ref (.successor .zero)))))
        (left (literal .unit))
        (right (pair (second (ref (.successor .zero)))
          (pair (second (ref .zero))
            (sequenceCons
              (pair (first (ref (.successor .zero))) (first (ref .zero)))
              (second (second (ref (.successor (.successor .zero)))))))))))

private theorem scan_none (env : Environment context) (count index : Nat) :
    (natLoopRun (scanStep context) env count index (.left .unit)).value = .left .unit := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
    change (natLoopRun (scanStep context) env count (index + 1) (.left .unit)).value = _
    exact ih (index + 1)

set_option backward.isDefEq.respectTransparency.types false in
private theorem scan_loop (env : Environment context) (lhs rhs : List Bool)
    (acc : List (Bool × Bool)) (index : Nat) :
    (natLoopRun (scanStep context) env lhs.length index
      (.right (encodeState lhs rhs acc))).value = encodeScan (scanModel lhs rhs acc) := by
  induction lhs generalizing rhs acc index with
  | nil => rfl
  | cons a as ih =>
    cases rhs with
    | nil =>
      change (natLoopRun (scanStep context) env as.length (index + 1) (.left .unit)).value =
        .left .unit
      exact scan_none env as.length (index + 1)
    | cons b bs =>
      change (natLoopRun (scanStep context) env as.length (index + 1)
        (.right (encodeState as bs ((a, b) :: acc)))).value =
          encodeScan (scanModel as bs ((a, b) :: acc))
      exact ih bs ((a, b) :: acc) (index + 1)

private def scanBody : PureTerm [.product word word] (.option scanState) :=
  natFold (call (countBody .boolean).toFunction (first (ref .zero)))
    (right (pair (first (ref .zero))
      (pair (second (ref .zero)) (literal (encodePairs [])))))
    (scanStep [.product word word])

set_option backward.isDefEq.respectTransparency.types false in
private theorem scanBody_spec (lhs rhs : List Bool) :
    (scanBody.run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      encodeScan (scanModel lhs rhs []) := by
  change (natLoopRun (scanStep [.product word word])
    (Environment.empty.cons (.pair (encode lhs) (encode rhs)))
    ((countBody .boolean).run (Environment.empty.cons (encode lhs))).value.asNat
    0 (.right (encodeState lhs rhs []))).value = _
  have count :
      ((countBody .boolean).run (Environment.empty.cons (encode lhs))).value =
        .nat lhs.length := by
    erw [countBody_spec]
    simp only [List.length_map] <;> rfl
  erw [count]
  exact scan_loop _ lhs rhs [] 0

private def finishBody : PureTerm [.option scanState] (.option (.list bitPair)) :=
  cases (ref .zero)
    (left (literal .unit))
    (cases (unroll (first (second (ref .zero))))
      (right (call (reverseBody bitPair).toFunction
        (second (second (ref (.successor .zero))))))
      (left (literal .unit)))

set_option backward.isDefEq.respectTransparency.types false in
private theorem finishBody_spec (result : Option (List Bool × List (Bool × Bool))) :
    (finishBody.run (Environment.empty.cons (encodeScan result))).value =
      optional ((finishModel result).map encodePairs) := by
  cases result with
  | none => rfl
  | some result =>
    rcases result with ⟨rhs, acc⟩
    cases rhs with
    | nil =>
      change Checked.right
        ((reverseBody bitPair).run (Environment.empty.cons (encodePairs acc))).value =
          Checked.right (encodePairs acc.reverse)
      rw [reversePairs_spec]
    | cons head rest => rfl

/-- A single, non-width-specialized P0 program. Neither syntax construction nor
    loop counts depend on the natural number encoded by either binary word. -/
def zipBody : PureTerm [.product word word] (.option (.list bitPair)) :=
  call finishBody.toFunction scanBody

def zipWords : PureFunction (.product word word) (.option (.list bitPair)) :=
  zipBody.toFunction

theorem zipBody_spec (lhs rhs : List Bool) :
    (zipBody.run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      optional ((zipModel lhs rhs).map encodePairs) := by
  rw [zipBody, call_value, toFunction_meaning, scanBody_spec, finishBody_spec, scan_finish_empty]

theorem zipBody_valid (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    (zipBody.run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      .right (encodePairs (lhs.zip rhs)) := by
  rw [zipBody_spec, zipModel_valid lhs rhs same]
  rfl

theorem zipWords_meaning_exact (input : Checked (.product word word)) :
    zipWords.meaning input = (zipBody.run (Environment.empty.cons input)).value := rfl

/-- Exact logical CEK budgets from the same shared run, not native allocations
    or wall-clock estimates. The natFold recurrences account for every step. -/
theorem zipWords_steps_exact (input : Checked (.product word word)) :
    zipWords.steps input = (zipBody.run (Environment.empty.cons input)).steps := rfl

theorem zipWords_cells_exact (input : Checked (.product word word)) :
    zipWords.cells input = (zipBody.run (Environment.empty.cons input)).cells := rfl

theorem zipWords_spec (lhs rhs : List Bool) :
    zipWords.meaning (.pair (encode lhs) (encode rhs)) =
      optional ((zipModel lhs rhs).map encodePairs) :=
  zipBody_spec lhs rhs

theorem zipWords_valid (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    zipWords.meaning (.pair (encode lhs) (encode rhs)) =
      .right (encodePairs (lhs.zip rhs)) :=
  zipBody_valid lhs rhs same

theorem zipWords_invalid (lhs rhs : List Bool) (different : lhs.length ≠ rhs.length) :
    zipWords.meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [zipWords_spec, zipModel_invalid lhs rhs different]
  rfl

theorem zipWords_rejected_iff (lhs rhs : List Bool) :
    zipWords.meaning (.pair (encode lhs) (encode rhs)) = .left .unit ↔
      lhs.length ≠ rhs.length := by
  by_cases same : lhs.length = rhs.length
  · rw [zipWords_valid lhs rhs same]
    constructor
    · intro impossible
      have raw := congrArg Subtype.val impossible
      cases raw
    · intro different
      exact False.elim (different same)
  · rw [zipWords_invalid lhs rhs same]
    exact ⟨fun _ => same, fun _ => rfl⟩

theorem zipWords_checked (lhs rhs : Checked word) :
    zipWords.meaning (.pair lhs rhs) =
      optional ((zipModel (decode lhs) (decode rhs)).map encodePairs) := by
  simpa only [Binary.encode_decode] using zipWords_spec (decode lhs) (decode rhs)

theorem zipWords_checked_input (input : Checked (.product word word)) :
    zipWords.meaning input =
      optional ((zipModel (decode input.parts.1) (decode input.parts.2)).map encodePairs) := by
  have eta : Checked.pair input.parts.1 input.parts.2 = input := by
    obtain ⟨raw, typed⟩ := input
    cases typed
    rfl
  simpa only [eta] using zipWords_checked input.parts.1 input.parts.2

theorem zipWords_checked_rejected_iff (lhs rhs : Checked word) :
    zipWords.meaning (.pair lhs rhs) = .left .unit ↔
      (decode lhs).length ≠ (decode rhs).length := by
  simpa only [Binary.encode_decode] using zipWords_rejected_iff (decode lhs) (decode rhs)

theorem zipWords_executes (input : Checked (.product word word)) (world : World [] .unit) :
    evaluate (zipWords.steps input + extraSteps) (zipWords.cells input + extraCells)
      zipWords.code (Environment.empty.cons input) world =
      .success (optional
        ((zipModel (decode input.parts.1) (decode input.parts.2)).map encodePairs))
        world extraSteps extraCells := by
  rw [← zipWords_checked_input]
  exact (zipWords.correct input world).execute

def definition : Module.Definition
    (PureFunction (.product word word) (.option (.list bitPair))) :=
  ⟨⟨"binary-word.zip-exact", 1⟩, zipWords⟩

def specification : Module.Specification
    (PureFunction (.product word word) (.option (.list bitPair))) :=
  ⟨⟨"binary-word.zip-exact-list", 1⟩, fun function => ∀ input,
    function.meaning input = optional
      ((zipModel (decode input.parts.1) (decode input.parts.2)).map encodePairs)⟩

theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => zipWords_checked_input⟩

def client := Module.importDefinition definition specification certificate True.intro

theorem client_spec (input : Checked (.product word word)) :
    client.val.meaning input = optional
      ((zipModel (decode input.parts.1) (decode input.parts.2)).map encodePairs) :=
  client.property.2 input

theorem client_executes (input : Checked (.product word word)) (world : World [] .unit) :
    evaluate (client.val.steps input + extraSteps) (client.val.cells input + extraCells)
      client.val.code (Environment.empty.cons input) world =
      .success (optional
        ((zipModel (decode input.parts.1) (decode input.parts.2)).map encodePairs))
        world extraSteps extraCells := by
  rw [← client_spec]
  exact (client.val.correct input world).execute

end Ral.Library.BinaryZip
