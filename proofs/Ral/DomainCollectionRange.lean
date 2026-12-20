import Ral.DomainCollection

namespace Ral.DomainCollectionRange

open Library DomainCollection DomainCollectionData

/-- Exact and symbolic admission concern every evaluated nonempty prefix, plus
    the result of an empty fold. They do not reject a zero seed before the first
    item of a known nonempty exact fold. -/
def ExactAdmissible (lower upper : Int) (values : List Int) : Prop :=
  ∀ initialItems suffix, values = initialItems ++ suffix →
    (initialItems ≠ [] ∨ values = []) → lower ≤ initialItems.sum ∧ initialItems.sum ≤ upper

def SymbolicAdmissible {environment : Type} (lower upper : Int) (slots : List (environment → Bool × Int)) : Prop :=
  ∀ valuation, ExactAdmissible lower upper
    (slots.map fun slot => let value := slot valuation; if value.1 then value.2 else 0)

/-- The capacity-only source rule is deliberately conservative and includes
    zero in its envelope. It is not substituted for exact/symbolic prefixes. -/
def CapacityAdmissible (lower upper itemLower itemUpper : Int) (capacity : Nat) : Prop :=
  lower ≤ min 0 (itemLower * (capacity : Int)) ∧
    max 0 (itemUpper * (capacity : Int)) ≤ upper

private theorem scale_nonnegative (value : Int) (nonnegative : 0 ≤ value) (count : Nat) :
    0 ≤ value * (count : Int) := by
  induction count with
  | zero => simp
  | succ count ih =>
    have successor : ((count + 1 : Nat) : Int) = (count : Int) + 1 := by omega
    rw [successor, Int.mul_add, Int.mul_one]
    omega

private theorem scale_nonpositive (value : Int) (nonpositive : value ≤ 0) (count : Nat) :
    value * (count : Int) ≤ 0 := by
  induction count with
  | zero => simp
  | succ count ih =>
    have successor : ((count + 1 : Nat) : Int) = (count : Int) + 1 := by omega
    rw [successor, Int.mul_add, Int.mul_one]
    omega

private theorem scale_min_zero (value : Int) (count : Nat) :
    min 0 value * (count : Int) = min 0 (value * (count : Int)) := by
  by_cases sign : value ≤ 0
  · rw [Int.min_eq_right sign, Int.min_eq_right (scale_nonpositive value sign count)]
  · have positive : 0 ≤ value := by omega
    rw [Int.min_eq_left positive, Int.zero_mul, Int.min_eq_left (scale_nonnegative value positive count)]

private theorem scale_max_zero (value : Int) (count : Nat) :
    max 0 value * (count : Int) = max 0 (value * (count : Int)) := by
  by_cases sign : 0 ≤ value
  · rw [Int.max_eq_right sign, Int.max_eq_right (scale_nonnegative value sign count)]
  · have negative : value ≤ 0 := by omega
    rw [Int.max_eq_left negative, Int.zero_mul, Int.max_eq_left (scale_nonpositive value negative count)]

private theorem bounded_sum (lower upper : Int) (lowZero : lower ≤ 0) (highZero : 0 ≤ upper)
    (capacity : Nat) (values : List Int) (lengthBound : values.length ≤ capacity)
    (elements : ∀ value ∈ values, lower ≤ value ∧ value ≤ upper) :
    lower * (capacity : Int) ≤ values.sum ∧ values.sum ≤ upper * (capacity : Int) := by
  induction capacity generalizing values with
  | zero =>
    have empty : values = [] := by
      cases values with
      | nil => rfl
      | cons value rest => simp only [List.length_cons] at lengthBound; omega
    subst values
    simp
  | succ capacity ih =>
    have successor : ((capacity + 1 : Nat) : Int) = (capacity : Int) + 1 := by omega
    cases values with
    | nil =>
      have low := scale_nonpositive lower lowZero capacity
      have high := scale_nonnegative upper highZero capacity
      simp only [List.sum_nil, successor, Int.mul_add, Int.mul_one]
      omega
    | cons value rest =>
      have smaller : rest.length ≤ capacity := by simp only [List.length_cons] at lengthBound; omega
      have tail := ih rest smaller (fun x member => elements x (List.mem_cons_of_mem value member))
      have head := elements value (List.mem_cons_self)
      simp only [List.sum_cons, successor, Int.mul_add, Int.mul_one]
      omega

theorem capacity_sum_bound (itemLower itemUpper : Int) (capacity : Nat) (values : List Int)
    (lengthBound : values.length ≤ capacity)
    (elements : ∀ value ∈ values, itemLower ≤ value ∧ value ≤ itemUpper) :
    min 0 (itemLower * (capacity : Int)) ≤ values.sum ∧
      values.sum ≤ max 0 (itemUpper * (capacity : Int)) := by
  have bounds := bounded_sum (min 0 itemLower) (max 0 itemUpper)
    (Int.min_le_left _ _) (Int.le_max_left _ _) capacity values lengthBound
    (fun value member => ⟨Int.le_trans (Int.min_le_right _ _) (elements value member).1,
      Int.le_trans (elements value member).2 (Int.le_max_right _ _)⟩)
  simpa only [scale_min_zero, scale_max_zero] using bounds

theorem capacity_admits_every_prefix (lower upper itemLower itemUpper : Int) (capacity : Nat)
    (admitted : CapacityAdmissible lower upper itemLower itemUpper capacity)
    (values : List Int) (lengthBound : values.length ≤ capacity)
    (elements : ∀ value ∈ values, itemLower ≤ value ∧ value ≤ itemUpper) :
    ExactAdmissible lower upper values := by
  intro initialItems suffix split _
  have initialLength : initialItems.length ≤ capacity := by
    rw [split, List.length_append] at lengthBound
    omega
  have bounds := capacity_sum_bound itemLower itemUpper capacity initialItems initialLength
    (fun value member => elements value (by rw [split]; exact List.mem_append_left suffix member))
  exact ⟨Int.le_trans admitted.1 bounds.1, Int.le_trans bounds.2 admitted.2⟩

/-- Runtime traces give exact mathematical intermediate sums, not just a final
    in-range result. This directly links signedFoldRange's proved traversal to
    the source exact/symbolic prefix obligations. -/
theorem trace_prefix_bound (trace : NominalTrace lower upper acc words result)
    (initialItems suffix : List (List Bool)) (split : words = initialItems ++ suffix)
    (nonempty : initialItems ≠ []) :
    SignedWord.signedValue lower ≤ SignedWord.signedValue acc + (initialItems.map SignedWord.signedValue).sum ∧
    SignedWord.signedValue acc + (initialItems.map SignedWord.signedValue).sum ≤ SignedWord.signedValue upper := by
  induction trace generalizing initialItems with
  | nil acc =>
    cases initialItems with
    | nil => exact False.elim (nonempty rfl)
    | cons value rest => cases split
  | cons acc word next result rest addition within tail ih =>
    cases initialItems with
    | nil => exact False.elim (nonempty rfl)
    | cons value remaining =>
      have equal : word = value ∧ rest = remaining ++ suffix := List.cons.inj split
      have headEqual : word = value := equal.1
      subst value
      have exactAdd := (SignedWord.success_exact 63 acc word next addition).2.2.2
      cases remaining with
      | nil =>
        have bounds := (nominalWithin_sound lower upper next within).2.2.2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
        omega
      | cons nextValue more =>
        have bounds := ih (nextValue :: more) equal.2 (by intro impossible; cases impossible)
        simp only [List.map_cons, List.sum_cons]
        simp only [List.map_cons, List.sum_cons] at bounds
        omega

/-- A capacity-only positive result range cannot assume away its empty prefix;
    the separately proved exact [5] client may still return a value in [1,10]. -/
theorem positive_capacity_rejected : ¬ CapacityAdmissible 1 10 1 10 1 := by
  unfold CapacityAdmissible
  decide

def definition (lower upper : Checked Binary.word) :
    Module.Definition (PureFunction (.list Binary.word) (.option Binary.word)) :=
  ⟨⟨"domain.collection.nominal-prefix-fold", 1⟩, signedFoldRange lower upper⟩

def specification (lower upper : Checked Binary.word) :
    Module.Specification (PureFunction (.list Binary.word) (.option Binary.word)) :=
  ⟨⟨"domain.collection.nominal-prefix-fold-exact", 1⟩, fun function => ∀ input,
    function.meaning input = Library.optional
      ((nominalFoldModel (Binary.decode lower) (Binary.decode upper)
        ((sequenceValues input).map Binary.decode)).map Binary.encode)⟩

theorem certificate (lower upper : Checked Binary.word) :
    Module.Certificate True (specification lower upper) (definition lower upper) :=
  ⟨fun _ => signedFoldRange_spec lower upper⟩

def client (lower upper : Checked Binary.word) :=
  Module.importDefinition (definition lower upper) (specification lower upper)
    (certificate lower upper) True.intro

theorem client_spec (lower upper : Checked Binary.word) (input : Checked (.list Binary.word)) :
    (client lower upper).val.meaning input = Library.optional
      ((nominalFoldModel (Binary.decode lower) (Binary.decode upper)
        ((sequenceValues input).map Binary.decode)).map Binary.encode) :=
  (client lower upper).property.2 input

theorem client_words (lower upper : Checked Binary.word) (words : List (List Bool)) :
    (client lower upper).val.meaning (sequence (words.map Binary.encode)) =
      Library.optional ((nominalFoldModel (Binary.decode lower) (Binary.decode upper) words).map Binary.encode) :=
  signedFoldRange_words lower upper words

end Ral.DomainCollectionRange
