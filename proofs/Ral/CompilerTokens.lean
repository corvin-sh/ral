import Ral.LibrarySequence

namespace Ral.Checked

theorem nat_eta (value : Checked .nat) : Checked.nat value.asNat = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

theorem pair_eta (value : Checked (.product a b)) : Checked.pair value.parts.1 value.parts.2 = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

end Ral.Checked

namespace Ral.Library

open PureTerm

/-- Raw source-unit span and opaque token kind, not a claim about lexing or UTF-8. -/
def tokenType : Ty := .product .nat (.product .nat .nat)
def token (start count kind : Nat) : Checked tokenType := .pair (.nat start) (.pair (.nat count) (.nat kind))
def tokenStart (value : Checked tokenType) : Nat := value.parts.1.asNat
def tokenLength (value : Checked tokenType) : Nat := value.parts.2.parts.1.asNat
def tokenKind (value : Checked tokenType) : Nat := value.parts.2.parts.2.asNat

theorem token_eta (value : Checked tokenType) : token (tokenStart value) (tokenLength value) (tokenKind value) = value := by
  simp only [token, tokenStart, tokenLength, tokenKind, Checked.nat_eta, Checked.pair_eta]
  exact Checked.pair_eta value

def TokenFits (sourceLength : Nat) (value : Checked tokenType) : Prop := tokenStart value + tokenLength value ≤ sourceLength

instance tokenFitsDecidable (sourceLength : Nat) (value : Checked tokenType) : Decidable (TokenFits sourceLength value) :=
  inferInstanceAs (Decidable (tokenStart value + tokenLength value ≤ sourceLength))

def validateToken : PureFunction (.product .nat tokenType) (.option tokenType) :=
  (cases (call lessEqual (pair
      (call add (pair (first (second (ref .zero))) (first (second (second (ref .zero)))))) (first (ref .zero))))
    (right (second (ref (.successor .zero)))) (left (literal .unit))).toFunction

set_option backward.isDefEq.respectTransparency false in
theorem validateToken_spec (sourceLength start count kind : Nat) :
    validateToken.meaning (.pair (.nat sourceLength) (token start count kind)) =
      if start + count ≤ sourceLength then .right (token start count kind) else .left .unit := by
  simp only [validateToken, toFunction_meaning, cases_value, call_value, pair_value, first_value, second_value,
    ref_value, tokenType, Environment.cons, token, Checked.parts_pair, add_spec, lessEqual_spec]
  by_cases fits : start + count ≤ sourceLength <;>
    simp only [fits, decide_true, decide_false, boolean_true, boolean_false, Checked.branch_left,
      Checked.branch_right, right_value, left_value, literal_value, second_value, ref_value,
      Environment.cons, Checked.parts_pair, ↓reduceIte]

set_option backward.isDefEq.respectTransparency false in
theorem validateToken_checked_spec (sourceLength : Nat) (value : Checked tokenType) :
    validateToken.meaning (.pair (.nat sourceLength) value) =
      if TokenFits sourceLength value then .right value else .left .unit := by
  have law := validateToken_spec sourceLength (tokenStart value) (tokenLength value) (tokenKind value)
  simpa only [token_eta, TokenFits] using law

/-- Relative reads reject an index outside the token and remain optional even
    for malformed spans. TokenFits is needed only to guarantee success. -/
def tokenRead (item : Ty) : PureFunction (.product (.list item) (.product tokenType .nat)) (.option item) :=
  (cases (call lessEqual (pair (successor (second (second (ref .zero))))
      (first (second (first (second (ref .zero)))))))
    (call (index item) (pair
      (call add (pair (first (first (second (ref (.successor .zero))))) (second (second (ref (.successor .zero))))))
      (first (ref (.successor .zero)))))
    (left (literal .unit))).toFunction

set_option backward.isDefEq.respectTransparency false in
theorem tokenRead_spec (source : List (Checked item)) (start count kind relative : Nat) :
    (tokenRead item).meaning (.pair (sequence source) (.pair (token start count kind) (.nat relative))) =
      if relative < count then optional (source[start + relative]?) else .left .unit := by
  simp only [tokenRead, toFunction_meaning, cases_value, call_value, pair_value, first_value, second_value,
    ref_value, tokenType, Environment.cons, token, Checked.parts_pair, successor_value, Checked.asNat_nat, lessEqual_spec]
  by_cases inside : relative < count
  · have bound : relative + 1 ≤ count := by omega
    simp only [bound, inside, decide_true, boolean_true, Checked.branch_left, add_spec, index_spec, ↓reduceIte]
  · have bound : ¬relative + 1 ≤ count := by omega
    simp only [bound, inside, decide_false, boolean_false, Checked.branch_right, left_value, literal_value, ↓reduceIte]

set_option backward.isDefEq.respectTransparency.types false in
theorem tokenRead_succeeds (source : List (Checked item)) (start count kind relative : Nat)
    (fits : start + count ≤ source.length) (inside : relative < count) :
    (tokenRead item).meaning (.pair (sequence source) (.pair (token start count kind) (.nat relative))) =
      .right (source[start + relative]'(by omega)) := by
  rw [tokenRead_spec, ite_eq_left inside, List.getElem?_eq_getElem (by omega)]
  rfl

end Ral.Library
