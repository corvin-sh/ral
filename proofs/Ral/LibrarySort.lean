import Ral.LibraryOrder

namespace Ral.Library

open PureTerm

abbrev InsertCarry (item : Ty) : Ty := .product (.list item) (.list item)
abbrev InsertInput (item : Ty) : Ty := .product item (.list item)
abbrev InsertLayer (item : Ty) : Ty := .sum .unit (.product item (InsertCarry item))

/-- Keep original and inserted suffixes. The original current list is bound once,
    rather than reconstructed independently in the output and selected branch. -/
def insertCons (order : Order item) :
    PureTerm [.product item (InsertCarry item), InsertLayer item, InsertInput item] (InsertCarry item) :=
  bind (sequenceCons (first (ref .zero)) (first (second (ref .zero))))
    (pair (ref .zero)
      (cases (call order.compare (pair
        (first (ref (.successor (.successor (.successor .zero))))) (first (ref (.successor .zero)))))
        (sequenceCons (first (ref (.successor (.successor (.successor (.successor .zero))))))
          (ref (.successor .zero)))
        (sequenceCons (first (ref (.successor (.successor .zero))))
          (second (second (ref (.successor (.successor .zero))))))))

def insertBody (order : Order item) : PureTerm [InsertLayer item, InsertInput item] (InsertCarry item) :=
  cases (ref .zero)
    (pair (literal (sequence []))
      (sequenceCons (first (ref (.successor (.successor .zero)))) (literal (sequence []))))
    (insertCons order)

def sortInsert (order : Order item) : PureFunction (InsertInput item) (.list item) :=
  (second (sequenceFold (second (ref .zero)) (insertBody order))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem insert_loop (order : Order item) (env : Environment [InsertInput item]) (value : Checked item)
    (valueExact : (env .zero).parts.1 = value) (values : List (Checked item)) :
    (sequenceFoldRun (insertBody order) env values).value =
      .pair (sequence values) (sequence (insertModel order value values)) := by
  induction values with
  | nil =>
    change Checked.pair (sequence []) (sequence [(env .zero).parts.1]) = _
    rw [valueExact]
    rfl
  | cons head rest ih =>
    change ((insertBody order).run (env.cons (.right (.pair head
      (sequenceFoldRun (insertBody order) env rest).value)))).value = _
    rw [ih]
    simp only [insertBody, insertCons, cases_value, bind_value, call_value, pair_value, first_value,
      second_value, sequenceCons_value, ref_value, Environment.cons,
      Checked.parts_pair, Checked.branch_right, valueExact, order.compare_spec]
    cases h : order.le value head with
    | false => simp only [h, boolean_false, Checked.branch_right, insertModel, Bool.false_eq_true, ↓reduceIte]; rfl
    | true => simp only [h, boolean_true, Checked.branch_left, insertModel, ↓reduceIte]; rfl

theorem sortInsert_spec (order : Order item) (value : Checked item) (values : List (Checked item)) :
    (sortInsert order).meaning (.pair value (sequence values)) = sequence (insertModel order value values) := by
  change (sequenceFoldRun (insertBody order) (Environment.empty.cons (.pair value (sequence values)))
    (sequenceValues (sequence values))).value.parts.2 = _
  rw [sequenceValues_sequence, insert_loop order _ value rfl]
  rfl

def sortBody (order : Order item) (context : List Ty) :
    PureTerm (.sum .unit (.product item (.list item)) :: context) (.list item) :=
  cases (ref .zero) (literal (sequence [])) (call (sortInsert order) (ref .zero))

def sort (order : Order item) : PureFunction (.list item) (.list item) :=
  (sequenceFold (ref .zero) (sortBody order [.list item])).toFunction

theorem sort_loop (order : Order item) (env : Environment context) (values : List (Checked item)) :
    (sequenceFoldRun (sortBody order context) env values).value = sequence (sortModel order values) := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    change (sortInsert order).meaning (.pair head (sequenceFoldRun (sortBody order context) env rest).value) = _
    rw [ih, sortInsert_spec]
    rfl

theorem sort_spec (order : Order item) (values : List (Checked item)) :
    (sort order).meaning (sequence values) = sequence (sortModel order values) := by
  change (sequenceFoldRun (sortBody order [.list item]) (Environment.empty.cons (sequence values))
    (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence]
  exact sort_loop _ _ _

theorem sort_permutation (order : Order item) (values : List (Checked item)) :
    (sequenceValues ((sort order).meaning (sequence values))).Perm values := by
  rw [sort_spec, sequenceValues_sequence]
  exact sortModel_perm order values

theorem sort_ordered (order : Order item) (values : List (Checked item)) :
    (sequenceValues ((sort order).meaning (sequence values))).Pairwise (fun x y => order.le x y = true) := by
  rw [sort_spec, sequenceValues_sequence]
  exact sortModel_sorted order values

/-- The functional contract and exact resource certificate share the same code.
    Native compilation and physical resource bounds are separate obligations. -/
theorem sort_executes (order : Order item) (values : List (Checked item)) (world : World [] .unit) :
    evaluate ((sort order).steps (sequence values) + extraSteps) ((sort order).cells (sequence values) + extraCells)
      (sort order).code (Environment.empty.cons (sequence values)) world =
      .success (sequence (sortModel order values)) world extraSteps extraCells := by
  simpa only [sort_spec] using (sort order).executes (sequence values) world

end Ral.Library
