import Ral.LibrarySequence

namespace Ral.Library.Binary

/-- An MSB-first binary word, not a signed integer or a native BigInt. -/
def word : Ty := .list .boolean
def bitPair : Ty := .product .boolean .boolean
def sumResult : Ty := .product .boolean word
def ordering : Ty := .sum .unit (.sum .unit .unit)

def decodeBit (value : Checked .boolean) : Bool :=
  match value.branch with
  | .inl _ => true
  | .inr _ => false

@[simp] theorem decodeBit_boolean (bit : Bool) : decodeBit (boolean bit) = bit := by
  cases bit <;> rfl

@[simp] theorem boolean_decodeBit (value : Checked .boolean) : boolean (decodeBit value) = value := by
  rcases value with ⟨value, typed⟩
  cases typed with
  | left typed => cases typed; rfl
  | right typed => cases typed; rfl

def encode (bits : List Bool) : Checked word := sequence (bits.map boolean)
def decode (value : Checked word) : List Bool := (sequenceValues value).map decodeBit

@[simp] theorem decode_encode (bits : List Bool) : decode (encode bits) = bits := by
  simp [decode, encode, sequenceValues_sequence, List.map_map, Function.comp_def]

@[simp] theorem encode_decode (value : Checked word) : encode (decode value) = value := by
  simp [encode, decode, List.map_map, Function.comp_def]
  exact sequence_sequenceValues value

theorem encode_injective {xs ys : List Bool} (equal : encode xs = encode ys) : xs = ys := by
  simpa only [decode_encode] using congrArg decode equal

def bitValue (bit : Bool) : Nat := if bit then 1 else 0

/-- The head carries the most significant weight. Leading zeroes are retained. -/
def value : List Bool → Nat
  | [] => 0
  | bit :: rest => bitValue bit * 2 ^ rest.length + value rest

theorem value_bound (bits : List Bool) : value bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    cases bit <;> simp only [value, bitValue, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.length_cons, Nat.pow_succ]
    all_goals omega

def encodePair (bits : Bool × Bool) : Checked bitPair :=
  .pair (boolean bits.1) (boolean bits.2)
def encodePairs (bits : List (Bool × Bool)) : Checked (.list bitPair) :=
  sequence (bits.map encodePair)
def encodeSum (result : Bool × List Bool) : Checked sumResult :=
  .pair (boolean result.1) (encode result.2)
def encodeOrdering : Ordering → Checked ordering
  | .lt => .left .unit
  | .eq => .right (.left .unit)
  | .gt => .right (.right .unit)

/-- Exact-width specification: neither a short input nor an extra suffix is accepted. -/
def zipModel : Nat → List Bool → List Bool → Option (List (Bool × Bool))
  | 0, [], [] => some []
  | n + 1, a :: as, b :: bs => (zipModel n as bs).map (fun rest => (a, b) :: rest)
  | _, _, _ => none

theorem zipModel_spec (width : Nat) (lhs rhs : List Bool) :
    zipModel width lhs rhs =
      if lhs.length = width ∧ rhs.length = width then some (lhs.zip rhs) else none := by
  induction width generalizing lhs rhs with
  | zero => cases lhs <;> cases rhs <;> simp [zipModel]
  | succ width ih =>
    cases lhs with
    | nil => cases rhs <;> simp [zipModel]
    | cons a as =>
      cases rhs with
      | nil => simp [zipModel]
      | cons b bs =>
        rw [zipModel, ih]
        by_cases h : as.length = width ∧ bs.length = width
        · simp [h]
        · simp [h]

theorem zipModel_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    zipModel width lhs rhs = some (lhs.zip rhs) := by
  simp [zipModel_spec, leftWidth, rightWidth]

theorem zipModel_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    zipModel width lhs rhs = none := by
  rw [zipModel_spec]
  rcases invalid with h | h <;> simp [h]

theorem zip_projections (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    (lhs.zip rhs).map Prod.fst = lhs ∧ (lhs.zip rhs).map Prod.snd = rhs := by
  induction lhs generalizing rhs with
  | nil => cases rhs <;> simp_all
  | cons a as ih =>
    cases rhs with
    | nil => simp_all
    | cons b bs =>
      have rest := ih bs (by simpa using same)
      simp_all

theorem zip_length (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    (lhs.zip rhs).length = lhs.length := by
  have h := congrArg List.length (zip_projections lhs rhs same).1
  simpa using h

/-- Constant-size full-adder truth table, returning (carry, sum bit). -/
def fullBit : Bool → Bool → Bool → Bool × Bool
  | false, false, false => (false, false)
  | false, false, true => (false, true)
  | false, true, false => (false, true)
  | false, true, true => (true, false)
  | true, false, false => (false, true)
  | true, false, true => (true, false)
  | true, true, false => (true, false)
  | true, true, true => (true, true)

theorem fullBit_conservation (a b carry : Bool) :
    2 * bitValue (fullBit a b carry).1 + bitValue (fullBit a b carry).2 =
      bitValue a + bitValue b + bitValue carry := by
  cases a <;> cases b <;> cases carry <;> rfl

def addBit (bits : Bool × Bool) (rest : Bool × List Bool) : Bool × List Bool :=
  let next := fullBit bits.1 bits.2 rest.1
  (next.1, next.2 :: rest.2)

def addModel : List (Bool × Bool) → Bool × List Bool
  | [] => (false, [])
  | bits :: rest => addBit bits (addModel rest)

theorem addModel_length (bits : List (Bool × Bool)) :
    (addModel bits).2.length = bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => simpa [addModel, addBit] using congrArg Nat.succ ih

theorem addModel_conservation (bits : List (Bool × Bool)) :
    bitValue (addModel bits).1 * 2 ^ bits.length + value (addModel bits).2 =
      value (bits.map Prod.fst) + value (bits.map Prod.snd) := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    rcases bit with ⟨a, b⟩
    have length := addModel_length rest
    cases result : addModel rest with
    | mk carry sum =>
      rw [result] at ih length
      cases a <;> cases b <;> cases carry <;>
        simp [addModel, addBit, result, fullBit, value, bitValue, length,
          List.length_map, Nat.pow_succ] at * <;> omega

def compareBit : Bool → Bool → Ordering → Ordering
  | false, true, _ => .lt
  | true, false, _ => .gt
  | _, _, rest => rest

def compareModel : List (Bool × Bool) → Ordering
  | [] => .eq
  | (a, b) :: rest => compareBit a b (compareModel rest)

theorem compareModel_spec (bits : List (Bool × Bool)) :
    (compareModel bits = .lt ↔ value (bits.map Prod.fst) < value (bits.map Prod.snd)) ∧
    (compareModel bits = .eq ↔ value (bits.map Prod.fst) = value (bits.map Prod.snd)) ∧
    (compareModel bits = .gt ↔ value (bits.map Prod.snd) < value (bits.map Prod.fst)) := by
  induction bits with
  | nil => simp [compareModel, value]
  | cons bit rest ih =>
    rcases bit with ⟨a, b⟩
    have leftBound := value_bound (rest.map Prod.fst)
    have rightBound := value_bound (rest.map Prod.snd)
    cases a <;> cases b <;>
      simp_all [compareModel, compareBit, value, bitValue, List.length_map] <;> omega

end Ral.Library.Binary
