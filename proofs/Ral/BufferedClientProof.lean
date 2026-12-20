import Ral.BufferedClient
import Ral.Solver
import Lean.Elab.Tactic.VCGen

namespace Ral.Library
open Std.WP
set_option experimental.vcgen true

set_option backward.isDefEq.respectTransparency.types false in
theorem appendTwo_vc (item : Ty) (capacity : Nat) (old firstChunk secondChunk : List (Checked item))
    (fits : old.length + firstChunk.length + secondChunk.length ≤ capacity) :
    ⦃True⦄ appendTwoMeaning item capacity old firstChunk secondChunk
    ⦃fun result => result = .right (buffer capacity ((old ++ firstChunk) ++ secondChunk))⦄ := by
  have firstFits : old.length + firstChunk.length ≤ capacity := by ral_smt
  have secondFits : (old ++ firstChunk).length + secondChunk.length ≤ capacity := by
    simp only [List.length_append]
    ral_smt
  unfold appendTwoMeaning
  generalize callee : bufferAppend item = operation
  have operation_spec (before chunk : List (Checked item)) :
      operation.meaning (.pair (buffer capacity before) (sequence chunk)) =
        if before.length + chunk.length ≤ capacity
        then .right (buffer capacity (before ++ chunk)) else .left .unit := by
    rw [← callee]
    exact bufferAppend_spec capacity before chunk
  clear callee
  vcgen <;> simp_all [operation_spec, Checked.branch_right]
  all_goals subst_vars
  all_goals simp_all [operation_spec]

set_option backward.isDefEq.respectTransparency.types false in
theorem appendTwo_operational_vc (item : Ty) (capacity : Nat)
    (old firstChunk secondChunk : List (Checked item))
    (fits : old.length + firstChunk.length + secondChunk.length ≤ capacity) :
    let function := appendTwo item
    let input := Checked.pair (buffer capacity old) (Checked.pair (sequence firstChunk) (sequence secondChunk))
    Triple (Control.evaluate function.code (Environment.cons input Environment.empty) .done)
      (fun _ steps cells => steps = function.steps input ∧ cells = function.cells input)
      (fun result _ steps cells =>
        result = .right (buffer capacity ((old ++ firstChunk) ++ secondChunk)) ∧ steps = 0 ∧ cells = 0)
      (fun _ _ _ _ => False) := by
  have established :
      (appendTwo item).meaning (.pair (buffer capacity old) (.pair (sequence firstChunk) (sequence secondChunk))) =
        .right (buffer capacity ((old ++ firstChunk) ++ secondChunk)) := by
    rw [appendTwo_meaning]
    exact (appendTwo_vc item capacity old firstChunk secondChunk fits).le_wp trivial
  dsimp only
  vcgen [VC.pureFunction_spec]
  all_goals
    intros
    refine ⟨0, 0, ?_, ?_, established, rfl, rfl⟩
    all_goals simp_all

set_option backward.isDefEq.respectTransparency.types false in
theorem appendTwo_verified : AppendTwoSpecification := by
  intro item capacity old firstChunk secondChunk fits world extraSteps extraCells
  dsimp only
  rw [PureFunction.executes]
  congr 1
  rw [appendTwo_meaning]
  exact (appendTwo_vc item capacity old firstChunk secondChunk fits).le_wp trivial

set_option backward.isDefEq.respectTransparency.types false in
theorem appendTwo_reject_vc (item : Ty) (capacity : Nat) (old firstChunk secondChunk : List (Checked item))
    (over : capacity < old.length + firstChunk.length + secondChunk.length) :
    ⦃True⦄ appendTwoMeaning item capacity old firstChunk secondChunk
    ⦃fun result => result = .left .unit⦄ := by
  unfold appendTwoMeaning
  generalize callee : bufferAppend item = operation
  have operation_spec (before chunk : List (Checked item)) :
      operation.meaning (.pair (buffer capacity before) (sequence chunk)) =
        if before.length + chunk.length ≤ capacity
        then .right (buffer capacity (before ++ chunk)) else .left .unit := by
    rw [← callee]
    exact bufferAppend_spec capacity before chunk
  clear callee
  by_cases firstFits : old.length + firstChunk.length ≤ capacity
  · vcgen <;> simp_all [operation_spec, Checked.branch_right]
    all_goals subst_vars
    all_goals
      have noFit : ¬ ((old ++ firstChunk).length + secondChunk.length ≤ capacity) := by
        simp only [List.length_append]
        ral_smt
      exact (operation_spec (old ++ firstChunk) secondChunk).trans (if_neg noFit)
  · vcgen <;> simp [operation_spec, firstFits, Checked.branch_left] at *

set_option backward.isDefEq.respectTransparency.types false in
theorem appendTwo_reject_verified : AppendTwoRejectSpecification := by
  intro item capacity old firstChunk secondChunk over world extraSteps extraCells
  dsimp only
  rw [PureFunction.executes]
  congr 1
  rw [appendTwo_meaning]
  exact (appendTwo_reject_vc item capacity old firstChunk secondChunk over).le_wp trivial

end Ral.Library
