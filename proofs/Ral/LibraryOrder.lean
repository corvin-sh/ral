import Ral.LibrarySequence

namespace Ral.Library

/-- A total preorder suffices for sortedness and permutation. Antisymmetry is
    deliberately not required: records may compare equal on their sort key. -/
structure Order (item : Ty) where
  compare : PureFunction (.product item item) .boolean
  le : Checked item → Checked item → Bool
  compare_spec : ∀ x y, compare.meaning (.pair x y) = boolean (le x y)
  transitive : ∀ x y z, le x y = true → le y z = true → le x z = true
  total : ∀ x y, le x y = true ∨ le y x = true

theorem Order.reflexive (order : Order item) (value : Checked item) : order.le value value = true :=
  (order.total value value).elim id id

def insertModel (order : Order item) (value : Checked item) : List (Checked item) → List (Checked item)
  | [] => [value]
  | head :: rest => if order.le value head then value :: head :: rest else head :: insertModel order value rest

def sortModel (order : Order item) : List (Checked item) → List (Checked item)
  | [] => []
  | head :: rest => insertModel order head (sortModel order rest)

theorem insertModel_perm (order : Order item) (value : Checked item) (values : List (Checked item)) :
    (insertModel order value values).Perm (value :: values) := by
  induction values with
  | nil => exact .refl _
  | cons head rest ih =>
    cases h : order.le value head with
    | false =>
      simp only [insertModel, h, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons head).trans (.swap value head rest)
    | true => simp only [insertModel, h, ↓reduceIte]; exact .refl _

theorem insertModel_sorted (order : Order item) (value : Checked item) (values : List (Checked item))
    (sorted : values.Pairwise (fun x y => order.le x y = true)) :
    (insertModel order value values).Pairwise (fun x y => order.le x y = true) := by
  induction values with
  | nil => exact .cons (by simp) .nil
  | cons head rest ih =>
    obtain ⟨headBefore, restSorted⟩ := List.pairwise_cons.mp sorted
    cases h : order.le value head with
    | false =>
      simp only [insertModel, h, Bool.false_eq_true, ↓reduceIte]
      apply List.Pairwise.cons ?_ (ih restSorted)
      intro other member
      have original := (insertModel_perm order value rest).mem_iff.mp member
      cases List.mem_cons.mp original with
      | inl same =>
        subst other
        exact (order.total value head).resolve_left (by simp [h])
      | inr present => exact headBefore other present
    | true =>
      simp only [insertModel, h, ↓reduceIte]
      apply List.Pairwise.cons ?_ sorted
      intro other member
      cases List.mem_cons.mp member with
      | inl same => subst other; exact h
      | inr present => exact order.transitive value head other h (headBefore other present)

theorem sortModel_perm (order : Order item) (values : List (Checked item)) :
    (sortModel order values).Perm values := by
  induction values with
  | nil => exact .nil
  | cons head rest ih => exact (insertModel_perm order head (sortModel order rest)).trans (ih.cons head)

theorem sortModel_sorted (order : Order item) (values : List (Checked item)) :
    (sortModel order values).Pairwise (fun x y => order.le x y = true) := by
  induction values with
  | nil => exact .nil
  | cons head rest ih => exact insertModel_sorted order head (sortModel order rest) ih

theorem lessEqual_checked_spec (left right : Checked .nat) :
    lessEqual.meaning (.pair left right) = boolean (decide (left.asNat ≤ right.asNat)) := by
  obtain ⟨left, leftTyped⟩ := left
  obtain ⟨right, rightTyped⟩ := right
  cases leftTyped
  cases rightTyped
  exact lessEqual_spec _ _

def ascending : Order .nat where
  compare := lessEqual
  le x y := decide (x.asNat ≤ y.asNat)
  compare_spec := lessEqual_checked_spec
  transitive := by intro x y z xy yz; simp only [decide_eq_true_eq] at *; omega
  total := by intro x y; simp only [decide_eq_true_eq]; omega

def descendingCompare : PureFunction (.product .nat .nat) .boolean :=
  (PureTerm.call lessEqual (PureTerm.pair (PureTerm.second (PureTerm.ref .zero))
    (PureTerm.first (PureTerm.ref .zero)))).toFunction

def descending : Order .nat where
  compare := descendingCompare
  le x y := decide (y.asNat ≤ x.asNat)
  compare_spec x y := lessEqual_checked_spec y x
  transitive := by intro x y z xy yz; simp only [decide_eq_true_eq] at *; omega
  total := by intro x y; simp only [decide_eq_true_eq]; omega

/-- Open instantiation for records ordered by their Nat key. -/
def keyCompare (payload : Ty) : PureFunction
    (.product (.product .nat payload) (.product .nat payload)) .boolean :=
  (PureTerm.call lessEqual (PureTerm.pair (PureTerm.first (PureTerm.first (PureTerm.ref .zero)))
    (PureTerm.first (PureTerm.second (PureTerm.ref .zero))))).toFunction

def byKey (payload : Ty) : Order (.product .nat payload) where
  compare := keyCompare payload
  le x y := decide (x.parts.1.asNat ≤ y.parts.1.asNat)
  compare_spec x y := lessEqual_checked_spec x.parts.1 y.parts.1
  transitive := by intro x y z xy yz; simp only [decide_eq_true_eq] at *; omega
  total := by intro x y; simp only [decide_eq_true_eq]; omega

end Ral.Library
