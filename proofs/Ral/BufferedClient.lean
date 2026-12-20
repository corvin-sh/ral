import Ral.LibraryBuffer
import Ral.VC

namespace Ral.Library
open PureTerm

/-- Two independently checked appends. A rejected first append skips the second;
a rejected second append does not masquerade as a successful prefix. -/
def appendTwo (item : Ty) :
    PureFunction (.product (bufferType item) (.product (.list item) (.list item)))
      (.option (bufferType item)) :=
  (cases
    (call (bufferAppend item) (pair (first (ref .zero)) (first (second (ref .zero)))))
    (literal (Checked.left (b := bufferType item) .unit))
    (call (bufferAppend item)
      (pair (ref .zero) (second (second (ref (.successor .zero))))))).toFunction

/-- An Id view of the certified function's meaning, not a separate runtime.
The next theorem binds it to the actual construction using certified combinator laws. -/
def appendTwoMeaning (item : Ty) (capacity : Nat) (old firstChunk secondChunk : List (Checked item)) :
    Id (Checked (.option (bufferType item))) := do
  let prefixResult ← pure ((bufferAppend item).meaning (.pair (buffer capacity old) (sequence firstChunk)))
  match prefixResult.branch with
  | .inl _ => pure (.left .unit)
  | .inr updated => pure ((bufferAppend item).meaning (.pair updated (sequence secondChunk)))

set_option backward.isDefEq.respectTransparency.types false in
theorem appendTwo_meaning (item : Ty) (capacity : Nat) (old firstChunk secondChunk : List (Checked item)) :
    (appendTwo item).meaning (.pair (buffer capacity old) (.pair (sequence firstChunk) (sequence secondChunk))) =
      (appendTwoMeaning item capacity old firstChunk secondChunk).run := by
  unfold appendTwo appendTwoMeaning
  generalize callee : bufferAppend item = operation
  simp only [toFunction_meaning, cases_value, call_value, pair_value, first_value,
    second_value, ref_value, literal_value, Environment.cons, Checked.parts_pair]
  cases branch : (operation.meaning (.pair (buffer capacity old) (sequence firstChunk))).branch <;>
    simp [branch]

/-- Caller-owned obligation: actual CEK code, complete ordered contents, unchanged
world and both remaining abstract budgets. This definition is not a proof. -/
def AppendTwoSpecification : Prop :=
  ∀ (item : Ty) (capacity : Nat) (old firstChunk secondChunk : List (Checked item)),
    old.length + firstChunk.length + secondChunk.length ≤ capacity →
    ∀ (world : World [] .unit) (extraSteps extraCells : Nat),
    let function := appendTwo item
    let input := Checked.pair (buffer capacity old) (Checked.pair (sequence firstChunk) (sequence secondChunk))
    evaluate (function.steps input + extraSteps) (function.cells input + extraCells)
      function.code (Environment.cons input Environment.empty) world =
        .success (.right (buffer capacity ((old ++ firstChunk) ++ secondChunk))) world extraSteps extraCells

/-- Independent required obligation: over-capacity requests return rejection,
not a truncated successful prefix, at the same actual CEK boundary. -/
def AppendTwoRejectSpecification : Prop :=
  ∀ (item : Ty) (capacity : Nat) (old firstChunk secondChunk : List (Checked item)),
    capacity < old.length + firstChunk.length + secondChunk.length →
    ∀ (world : World [] .unit) (extraSteps extraCells : Nat),
    let function := appendTwo item
    let input := Checked.pair (buffer capacity old) (Checked.pair (sequence firstChunk) (sequence secondChunk))
    evaluate (function.steps input + extraSteps) (function.cells input + extraCells)
      function.code (Environment.cons input Environment.empty) world =
        .success (.left .unit) world extraSteps extraCells

end Ral.Library
