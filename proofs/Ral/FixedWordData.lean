import Ral.BinaryWordData

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.Library.FixedWord

/-- MSB-first Boolean product fields, with exactly one Unit terminator. -/
def type : Nat → Ty
  | 0 => .unit
  | width + 1 => .product .boolean (type width)

private theorem pair_eta (x : Checked (.product a b)) :
    Checked.pair x.parts.1 x.parts.2 = x := by
  obtain ⟨raw, typed⟩ := x
  cases typed
  rfl

private theorem unit_eta (x : Checked .unit) : x = .unit := by
  obtain ⟨raw, typed⟩ := x
  cases typed
  rfl

def decode : (width : Nat) → Checked (type width) → List Bool
  | 0, _ => []
  | width + 1, x => Binary.decodeBit x.parts.1 :: decode width x.parts.2

/-- Checked host conversion: neither missing fields nor a trailing suffix is accepted. -/
def encode : (width : Nat) → List Bool → Option (Checked (type width))
  | 0, [] => some .unit
  | width + 1, bit :: rest =>
    (encode width rest).map (fun tail => .pair (boolean bit) tail)
  | _, _ => none

@[simp] theorem decode_length (width : Nat) (x : Checked (type width)) :
    (decode width x).length = width := by
  induction width with
  | zero => rfl
  | succ width ih => simp [decode, ih]

@[simp] theorem encode_decode (width : Nat) (x : Checked (type width)) :
    encode width (decode width x) = some x := by
  induction width with
  | zero => simp [decode, encode, unit_eta x]
  | succ width ih =>
    simp only [decode, encode, ih, Option.map_some, Binary.boolean_decodeBit, pair_eta]

theorem decode_encode (width : Nat) (bits : List Bool) (x : Checked (type width))
    (success : encode width bits = some x) : decode width x = bits := by
  induction width generalizing bits with
  | zero =>
    cases bits with
    | nil => rfl
    | cons b bs => simp [encode] at success
  | succ width ih =>
    cases bits with
    | nil => simp [encode] at success
    | cons b bs =>
      cases h : encode width bs with
      | none => simp [encode, h] at success
      | some tail =>
        simp only [encode, h, Option.map_some, Option.some.injEq] at success
        subst x
        simp only [decode, Checked.parts_pair, Binary.decodeBit_boolean]
        rw [ih bs tail h]

theorem encode_exists_iff (width : Nat) (bits : List Bool) :
    (∃ x, encode width bits = some x) ↔ bits.length = width := by
  constructor
  · rintro ⟨x, success⟩
    rw [← decode_encode width bits x success, decode_length]
  · intro length
    induction width generalizing bits with
    | zero =>
      cases bits with
      | nil => exact ⟨.unit, rfl⟩
      | cons b bs => simp at length
    | succ width ih =>
      cases bits with
      | nil => simp at length
      | cons b bs =>
        have restLength : bs.length = width := by simpa using length
        obtain ⟨tail, success⟩ := ih bs restLength
        refine ⟨.pair (boolean b) tail, ?_⟩
        simp only [encode, success, Option.map_some]

theorem encode_none_iff (width : Nat) (bits : List Bool) :
    encode width bits = none ↔ bits.length ≠ width := by
  have h := encode_exists_iff width bits
  cases result : encode width bits <;> simp_all

/-- Mathematical interpretation only; executable operators never fold this Nat. -/
def value (width : Nat) (x : Checked (type width)) : Nat := Binary.value (decode width x)

theorem value_bound (width : Nat) (x : Checked (type width)) :
    value width x < 2 ^ width := by
  simpa only [value, decode_length] using Binary.value_bound (decode width x)

/-- Equal-length bit strings have a unique numerical interpretation. -/
theorem bits_value_injective_of_length (lhs rhs : List Bool)
    (width : lhs.length = rhs.length) (equal : Binary.value lhs = Binary.value rhs) : lhs = rhs := by
  induction lhs generalizing rhs with
  | nil => cases rhs <;> simp_all
  | cons a as ih =>
    cases rhs with
    | nil => simp at width
    | cons b bs =>
      have lengths : as.length = bs.length := Nat.succ.inj width
      have leftBound := Binary.value_bound as
      have rightBound := Binary.value_bound bs
      rw [lengths] at leftBound
      cases a <;> cases b <;>
        simp only [Binary.value, Binary.bitValue, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_mul, Nat.zero_add, Nat.one_mul, lengths] at equal
      · exact congrArg (List.cons false) (ih bs lengths (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih bs lengths (by omega))

theorem value_injective (width : Nat) (x y : Checked (type width))
    (equal : value width x = value width y) : x = y := by
  have bits := bits_value_injective_of_length (decode width x) (decode width y)
    (by simp only [decode_length]) equal
  have encoded := congrArg (encode width) bits
  simpa only [encode_decode, Option.some.injEq] using encoded

/-- Host-only bounded literal construction, one recursive step per bit. -/
def boundedLiteral : (width : Nat) → Nat → Checked (type width)
  | 0, _ => .unit
  | width + 1, n =>
    if 2 ^ width ≤ n then
      .pair (boolean true) (boundedLiteral width (n - 2 ^ width))
    else .pair (boolean false) (boundedLiteral width n)

theorem boundedLiteral_exact (width n : Nat) (bound : n < 2 ^ width) :
    value width (boundedLiteral width n) = n := by
  induction width generalizing n with
  | zero =>
    have zero : n = 0 := by simpa using bound
    subst n
    rfl
  | succ width ih =>
    simp only [Nat.pow_succ] at bound
    by_cases high : 2 ^ width ≤ n
    · have rest : n - 2 ^ width < 2 ^ width := by omega
      rw [boundedLiteral, if_pos high]
      change 1 * 2 ^ (decode width (boundedLiteral width (n - 2 ^ width))).length +
        value width (boundedLiteral width (n - 2 ^ width)) = n
      rw [Nat.one_mul, decode_length, ih _ rest]
      omega
    · have rest : n < 2 ^ width := by omega
      rw [boundedLiteral, if_neg high]
      change 0 * 2 ^ (decode width (boundedLiteral width n)).length +
        value width (boundedLiteral width n) = n
      simpa only [Nat.zero_mul, Nat.zero_add] using ih n rest

/-- Host literal encoding is modulo 2^width, including width zero. -/
def ofNat (width n : Nat) : Checked (type width) := boundedLiteral width (n % 2 ^ width)

theorem ofNat_modulo (width n : Nat) : value width (ofNat width n) = n % 2 ^ width :=
  boundedLiteral_exact width _ (Nat.mod_lt _ (Nat.two_pow_pos width))

theorem ofNat_exact (width n : Nat) (bound : n < 2 ^ width) :
    value width (ofNat width n) = n := by
  rw [ofNat_modulo, Nat.mod_eq_of_lt bound]

@[simp] theorem value_zero (x : Checked (type 0)) : value 0 x = 0 := rfl

/-- Structural pairs consumed directly by the binary fold. -/
def pairs (width : Nat) (lhs rhs : Checked (type width)) : List (Bool × Bool) :=
  (decode width lhs).zip (decode width rhs)

theorem pairs_length (width : Nat) (lhs rhs : Checked (type width)) :
    (pairs width lhs rhs).length = width := by
  simp [pairs, List.length_zip]

theorem pairs_projections (width : Nat) (lhs rhs : Checked (type width)) :
    (pairs width lhs rhs).map Prod.fst = decode width lhs ∧
    (pairs width lhs rhs).map Prod.snd = decode width rhs :=
  Binary.zip_projections _ _ (by simp)

def compareModel (width : Nat) (lhs rhs : Checked (type width)) : Ordering :=
  Binary.compareModel (pairs width lhs rhs)

theorem compareModel_numeric (width : Nat) (lhs rhs : Checked (type width)) :
    (compareModel width lhs rhs = .lt ↔ value width lhs < value width rhs) ∧
    (compareModel width lhs rhs = .eq ↔ value width lhs = value width rhs) ∧
    (compareModel width lhs rhs = .gt ↔ value width rhs < value width lhs) := by
  have projections := pairs_projections width lhs rhs
  simpa only [compareModel, projections.1, projections.2, value] using
    Binary.compareModel_spec (pairs width lhs rhs)

def addModel (width : Nat) (lhs rhs : Checked (type width)) : Bool × List Bool :=
  Binary.addModel (pairs width lhs rhs)

theorem addModel_length (width : Nat) (lhs rhs : Checked (type width)) :
    (addModel width lhs rhs).2.length = width := by
  rw [addModel, Binary.addModel_length, pairs_length]

theorem addModel_conservation (width : Nat) (lhs rhs : Checked (type width)) :
    Binary.bitValue (addModel width lhs rhs).1 * 2 ^ width +
      Binary.value (addModel width lhs rhs).2 = value width lhs + value width rhs := by
  have projections := pairs_projections width lhs rhs
  simpa only [addModel, pairs_length, projections.1, projections.2, value] using
    Binary.addModel_conservation (pairs width lhs rhs)

def checkedAddModel (width : Nat) (lhs rhs : Checked (type width)) : Option (Checked (type width)) :=
  if (addModel width lhs rhs).1 then none else encode width (addModel width lhs rhs).2

theorem checkedAddModel_overflow (width : Nat) (lhs rhs : Checked (type width)) :
    checkedAddModel width lhs rhs = none ↔ 2 ^ width ≤ value width lhs + value width rhs := by
  have conservation := addModel_conservation width lhs rhs
  have length := addModel_length width lhs rhs
  have bound := Binary.value_bound (addModel width lhs rhs).2
  rw [length] at bound
  cases carry : (addModel width lhs rhs).1 with
  | false =>
    have exactValue : Binary.value (addModel width lhs rhs).2 =
        value width lhs + value width rhs := by
      simpa only [carry, Binary.bitValue, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_mul, Nat.zero_add] using conservation
    have totalBound : value width lhs + value width rhs < 2 ^ width := by
      rw [← exactValue]
      exact bound
    simp only [checkedAddModel, carry, Bool.false_eq_true, ↓reduceIte]
    rw [encode_none_iff]
    constructor
    · intro impossible
      exact False.elim (impossible length)
    · intro impossible
      omega
  | true =>
    have carried : 2 ^ width + Binary.value (addModel width lhs rhs).2 =
        value width lhs + value width rhs := by
      simpa only [carry, Binary.bitValue, ↓reduceIte, Nat.one_mul] using conservation
    have overflow : 2 ^ width ≤ value width lhs + value width rhs := by
      rw [← carried]
      exact Nat.le_add_right _ _
    simp [checkedAddModel, carry, overflow]

theorem checkedAddModel_exact (width : Nat) (lhs rhs result : Checked (type width))
    (success : checkedAddModel width lhs rhs = some result) :
    value width result = value width lhs + value width rhs := by
  have conservation := addModel_conservation width lhs rhs
  cases carry : (addModel width lhs rhs).1 with
  | true => simp [checkedAddModel, carry] at success
  | false =>
    simp only [checkedAddModel, carry, Bool.false_eq_true, ↓reduceIte] at success
    have decoded := decode_encode width _ result success
    simpa only [carry, Binary.bitValue, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_mul, Nat.zero_add, value, decoded] using conservation

end Ral.Library.FixedWord
