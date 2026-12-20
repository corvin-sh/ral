import Ral.LibrarySequence

namespace Ral.Library

open PureTerm

structure Equality (item : Ty) where
  compare : PureFunction (.product item item) .boolean
  correct : ∀ x y, compare.meaning (.pair x y) = boolean (decide (x = y))

set_option backward.isDefEq.respectTransparency.types false in
def natEquality : Equality .nat where
  compare := equal
  correct := by
    intro x y
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    cases hx
    rename_i n
    cases hy
    rename_i m
    change equal.meaning (.pair (.nat n) (.nat m)) = boolean (decide ((Checked.nat n) = .nat m))
    rw [equal_spec]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, Checked.nat, Subtype.mk.injEq, Value.nat.injEq]

abbrev ComparisonState (item : Ty) := Ty.product .boolean (.product (.list item) (.list item))

def comparisonState (good : Bool) (left right : List (Checked item)) : Checked (ComparisonState item) :=
  .pair (boolean good) (.pair (sequence left) (sequence right))

/-- Compare one pair of heads and retain tails. Missing either head is a mismatch. -/
def zipStep (equality : Equality item) :
    PureFunction (.product (.list item) (.list item)) (ComparisonState item) :=
  (cases (unroll (first (ref .zero)))
    (pair (literal (boolean false)) (ref (.successor .zero)))
    (cases (unroll (second (ref (.successor .zero))))
      (pair (literal (boolean false)) (ref (.successor (.successor .zero))))
      (pair (call equality.compare (pair (first (ref (.successor .zero))) (first (ref .zero))))
        (pair (second (ref (.successor .zero))) (second (ref .zero)))))).toFunction

theorem zipStep_left_empty (equality : Equality item) (right : List (Checked item)) :
    (zipStep equality).meaning (.pair (sequence []) (sequence right)) = comparisonState false [] right := rfl

theorem zipStep_right_empty (equality : Equality item) (head : Checked item) (rest : List (Checked item)) :
    (zipStep equality).meaning (.pair (sequence (head :: rest)) (sequence [])) = comparisonState false (head :: rest) [] := rfl

theorem zipStep_cons (equality : Equality item) (leftHead rightHead : Checked item)
    (leftTail rightTail : List (Checked item)) :
    (zipStep equality).meaning (.pair (sequence (leftHead :: leftTail)) (sequence (rightHead :: rightTail))) =
      comparisonState (decide (leftHead = rightHead)) leftTail rightTail := by
  change Checked.pair (equality.compare.meaning (.pair leftHead rightHead))
    (.pair (sequence leftTail) (sequence rightTail)) = _
  rw [equality.correct]
  rfl

/-- Once a mismatch is known, further loop iterations do not compare elements. -/
def continueComparison (equality : Equality item) : PureFunction (ComparisonState item) (ComparisonState item) :=
  (cases (first (ref .zero)) (call (zipStep equality) (second (ref (.successor .zero))))
    (ref (.successor .zero))).toFunction

theorem continueComparison_false (equality : Equality item) (left right : List (Checked item)) :
    (continueComparison equality).meaning (comparisonState false left right) = comparisonState false left right := rfl

theorem continueComparison_true (equality : Equality item) (left right : List (Checked item)) :
    (continueComparison equality).meaning (comparisonState true left right) =
      (zipStep equality).meaning (.pair (sequence left) (sequence right)) := rfl

def finishComparison (item : Ty) : PureFunction (ComparisonState item) .boolean :=
  (cases (first (ref .zero))
    (cases (unroll (second (second (ref (.successor .zero)))))
      (literal (boolean true)) (literal (boolean false)))
    (literal (boolean false))).toFunction

theorem finishComparison_false (left right : List (Checked item)) :
    (finishComparison item).meaning (comparisonState false left right) = boolean false := rfl

theorem repeatComparison_false (equality : Equality item) (count : Nat) (left right : List (Checked item)) :
    repeatValue (continueComparison equality).meaning count (comparisonState false left right) =
      comparisonState false left right := by
  induction count with
  | zero => rfl
  | succ count ih => rw [repeatValue, continueComparison_false, ih]

theorem finishComparison_repeat (equality : Equality item) (left right : List (Checked item)) :
    (finishComparison item).meaning (repeatValue (continueComparison equality).meaning left.length
      (comparisonState true left right)) = boolean (decide (left = right)) := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons leftHead leftTail ih =>
    cases right with
    | nil =>
      change (finishComparison item).meaning (repeatValue (continueComparison equality).meaning (leftTail.length + 1)
        (comparisonState true (leftHead :: leftTail) [])) = _
      rw [repeatValue, continueComparison_true, zipStep_right_empty, repeatComparison_false, finishComparison_false]
      rfl
    | cons rightHead rightTail =>
      change (finishComparison item).meaning (repeatValue (continueComparison equality).meaning (leftTail.length + 1)
        (comparisonState true (leftHead :: leftTail) (rightHead :: rightTail))) = _
      rw [repeatValue, continueComparison_true, zipStep_cons]
      by_cases same : leftHead = rightHead
      · rw [show decide (leftHead = rightHead) = true from decide_eq_true same, ih]
        subst rightHead
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.cons.injEq, true_and]
      · rw [show decide (leftHead = rightHead) = false from decide_eq_false same,
          repeatComparison_false, finishComparison_false]
        have different : leftHead :: leftTail ≠ rightHead :: rightTail := fun h => same (List.cons.inj h).1
        rw [show decide (leftHead :: leftTail = rightHead :: rightTail) = false from decide_eq_false different]

def sequenceEqual (equality : Equality item) : PureFunction (.product (.list item) (.list item)) .boolean :=
  (bind (natFold (call (length item) (first (ref .zero)))
      (pair (literal (boolean true)) (ref .zero))
      (call (continueComparison equality) (ref (.successor .zero))))
    (call (finishComparison item) (ref .zero))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem sequenceEqual_spec (equality : Equality item) (left right : List (Checked item)) :
    (sequenceEqual equality).meaning (.pair (sequence left) (sequence right)) = boolean (decide (left = right)) := by
  simp only [sequenceEqual, toFunction_meaning, bind_value, call_value, ref_value, Environment.cons,
    natFold_value, pair_value, first_value, literal_value, Checked.parts_pair,
    length_spec, Checked.asNat_nat, natLoop_call_value]
  exact finishComparison_repeat equality left right

def sequenceEquality (equality : Equality item) : Equality (.list item) where
  compare := sequenceEqual equality
  correct := by
    intro left right
    have specification := sequenceEqual_spec equality (sequenceValues left) (sequenceValues right)
    rw [sequence_sequenceValues, sequence_sequenceValues] at specification
    refine specification.trans (congrArg boolean ?_)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro same
      have encoded := congrArg sequence same
      simpa only [sequence_sequenceValues] using encoded
    · exact congrArg sequenceValues

end Ral.Library
