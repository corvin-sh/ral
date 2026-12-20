import Ral.LibrarySequence

namespace Ral.Library

open PureTerm

/-- A Nat-sequence frame contains a length header followed by the whole payload.
    This is not a UTF-8 parser or a native byte ABI. -/
def frame : PureFunction (.list .nat) (.list .nat) :=
  (sequenceCons (call (length .nat) (ref .zero)) (ref .zero)).toFunction

theorem frame_spec (payload : List (Checked .nat)) :
    frame.meaning (sequence payload) = sequence (.nat payload.length :: payload) := by
  change Checked.roll (d := .sum (.constant .unit) (.product (.constant .nat) .recursive))
    (Checked.right (Checked.pair ((length .nat).meaning (sequence payload)) (sequence payload))) = _
  rw [length_spec]
  rfl

def unframeCons (context : List Ty) : PureTerm (.product .nat (.list .nat) :: context) (.option (.list .nat)) :=
  cases (call equal (pair (first (ref .zero)) (call (length .nat) (second (ref .zero)))))
    (right (second (ref (.successor .zero)))) (literal (Checked.left (b := .list .nat) .unit))

set_option backward.isDefEq.respectTransparency.types false in
theorem unframeCons_spec (env : Environment context) (header : Nat) (payload : List (Checked .nat)) :
    ((unframeCons context).run (env.cons (.pair (.nat header) (sequence payload)))).value =
      if header = payload.length then .right (sequence payload) else .left .unit := by
  simp only [unframeCons, cases_value, call_value, pair_value, first_value, second_value,
    right_value, ref_value, literal_value, Environment.cons, Checked.parts_pair]
  rw [length_spec, equal_spec]
  by_cases agrees : header = payload.length
  · rw [ite_eq_left agrees, show (header == payload.length) = true from beq_iff_eq.mpr agrees]; rfl
  · rw [ite_eq_right agrees, show (header == payload.length) = false from beq_eq_false_iff_ne.mpr agrees]; rfl

def unframe : PureFunction (.list .nat) (.option (.list .nat)) :=
  (cases (unroll (ref .zero)) (literal (Checked.left (b := .list .nat) .unit))
    (unframeCons [.list .nat])).toFunction

theorem unframe_empty : unframe.meaning (sequence []) = .left .unit := rfl

theorem unframe_cons (header : Nat) (payload : List (Checked .nat)) :
    unframe.meaning (sequence (.nat header :: payload)) =
      if header = payload.length then .right (sequence payload) else .left .unit :=
  unframeCons_spec (Environment.empty.cons (sequence (.nat header :: payload))) header payload

set_option backward.isDefEq.respectTransparency.types false in
theorem unframe_frame (payload : List (Checked .nat)) :
    unframe.meaning (frame.meaning (sequence payload)) = .right (sequence payload) := by
  rw [frame_spec, unframe_cons, ite_eq_left rfl]

set_option backward.isDefEq.respectTransparency.types false in
theorem unframe_rejects_mismatch (header : Nat) (payload : List (Checked .nat))
    (mismatch : header ≠ payload.length) :
    unframe.meaning (sequence (.nat header :: payload)) = .left .unit := by
  rw [unframe_cons, ite_eq_right mismatch]

set_option backward.isDefEq.respectTransparency.types false in
/-- Trailing elements are not silently ignored; the header covers the entire input. -/
theorem unframe_rejects_trailing (payload : List (Checked .nat)) (extra : Checked .nat) :
    unframe.meaning (sequence (.nat payload.length :: (payload ++ [extra]))) = .left .unit := by
  apply unframe_rejects_mismatch
  simp only [List.length_append, List.length_singleton]
  omega

end Ral.Library
