import Lean

/-!
An abstract model of the pure Option/Result wire representation: two mathematical
integers `(tag, payload)`, standing for two i64 slots. Payload predicates are
explicit obligations (e.g. bounded integers, enum ordinals, or Bool's 0/1).
These theorems establish properties of this model, not of Rust code generation,
the parser, SMT checking, the i64 ABI, or their refinement to this model.
-/

namespace Outcomes

abbrev Wire := Int × Int

-- A source-level numeric range must also fit the signed 64-bit slot.
def i64Valid (value : Int) : Prop := -(2 ^ 63) ≤ value ∧ value < 2 ^ 63

def boundedInt (lower upper value : Int) : Prop :=
  lower ≤ value ∧ value ≤ upper ∧ i64Valid value

def enumOrdinal (size : Int) (value : Int) : Prop :=
  0 ≤ value ∧ value < size ∧ i64Valid value

def boolValid (value : Int) : Prop := value = 0 ∨ value = 1

instance : DecidablePred boolValid :=
  fun value => inferInstanceAs (Decidable (value = 0 ∨ value = 1))

def encodeBool (value : Bool) : Int := if value then 1 else 0

def decodeBool (value : Int) : Option Bool :=
  if value = 0 then some false else if value = 1 then some true else none

theorem bool_roundtrip (value : Bool) : decodeBool (encodeBool value) = some value := by
  cases value <;> rfl

theorem bool_encoding_valid (value : Bool) : boolValid (encodeBool value) := by
  cases value <;> simp [boolValid, encodeBool]

theorem bool_valid_iff_decodable (value : Int) :
    boolValid value ↔ (decodeBool value).isSome = true := by
  by_cases zero : value = 0
  · simp [boolValid, decodeBool, zero]
  · by_cases one : value = 1
    · simp [boolValid, decodeBool, zero, one]
    · simp [boolValid, decodeBool, zero, one]

theorem bool_decode_encoding (value : Int) (valid : boolValid value) :
    ∃ decoded, decodeBool value = some decoded ∧ encodeBool decoded = value := by
  rcases valid with zero | one
  · subst value
    exact ⟨false, rfl, rfl⟩
  · subst value
    exact ⟨true, rfl, rfl⟩

-- Integer 2 is a valid bounded Int payload, but cannot be a Bool payload.
theorem integer_two_not_bool :
    boundedInt 0 2 2 ∧ decodeBool 2 = none := by
  simp [boundedInt, i64Valid, decodeBool]

-- None has one canonical payload: zero, even if the payload type permits others.
def encodeOption : Option Int → Wire
  | none => (0, 0)
  | some value => (1, value)

def optionValid (P : Int → Prop) (wire : Wire) : Prop :=
  (wire.1 = 0 ∧ wire.2 = 0) ∨ (wire.1 = 1 ∧ P wire.2)

def decodeOption (P : Int → Prop) [DecidablePred P] (wire : Wire) :
    Option (Option Int) :=
  if wire.1 = 0 then
    if wire.2 = 0 then some none else none
  else if wire.1 = 1 then
    if P wire.2 then some (some wire.2) else none
  else none

theorem option_none_roundtrip (P : Int → Prop) [DecidablePred P] :
    decodeOption P (encodeOption none) = some none := by
  simp [encodeOption, decodeOption]

theorem option_some_roundtrip (P : Int → Prop) [DecidablePred P]
    (value : Int) (valid : P value) :
    decodeOption P (encodeOption (some value)) = some (some value) := by
  simp [encodeOption, decodeOption, valid]

theorem option_valid_iff_decodable (P : Int → Prop) [DecidablePred P]
    (wire : Wire) : optionValid P wire ↔ (decodeOption P wire).isSome = true := by
  rcases wire with ⟨tag, payload⟩
  by_cases zeroTag : tag = 0
  · subst tag
    by_cases zeroPayload : payload = 0
    · subst payload
      simp [optionValid, decodeOption]
    · simp [optionValid, decodeOption, zeroPayload]
  · by_cases oneTag : tag = 1
    · subst tag
      by_cases valid : P payload
      · simp [optionValid, decodeOption, valid]
      · simp [optionValid, decodeOption, valid]
    · simp [optionValid, decodeOption, zeroTag, oneTag]

theorem option_decode_encode (P : Int → Prop) [DecidablePred P]
    (wire : Wire) (value : Option Int)
    (decoded : decodeOption P wire = some value) :
    encodeOption value = wire := by
  rcases wire with ⟨tag, payload⟩
  by_cases zeroTag : tag = 0
  · subst tag
    by_cases zeroPayload : payload = 0
    · subst payload
      simp [decodeOption] at decoded
      subst value
      rfl
    · simp [decodeOption, zeroPayload] at decoded
  · by_cases oneTag : tag = 1
    · subst tag
      by_cases valid : P payload
      · simp [decodeOption, valid] at decoded
        subst value
        rfl
      · simp [decodeOption, valid] at decoded
    · simp [decodeOption, zeroTag, oneTag] at decoded

theorem option_none_ne_some (value : Int) :
    encodeOption none ≠ encodeOption (some value) := by
  simp [encodeOption]

theorem option_some_injective (a b : Int)
    (equal : encodeOption (some a) = encodeOption (some b)) : a = b := by
  exact congrArg Prod.snd equal

def optionBranch (P : Int → Prop) [DecidablePred P]
    (wire : Wire) (noneCase : α) (someCase : Int → α) : Option α :=
  (decodeOption P wire).map fun
    | none => noneCase
    | some value => someCase value

theorem option_select_none (P : Int → Prop) [DecidablePred P]
    (noneCase : α) (someCase : Int → α) :
    optionBranch P (0, 0) noneCase someCase = some noneCase := by
  simp [optionBranch, decodeOption]

theorem option_select_some (P : Int → Prop) [DecidablePred P]
    (value : Int) (valid : P value) (noneCase : α) (someCase : Int → α) :
    optionBranch P (1, value) noneCase someCase = some (someCase value) := by
  simp [optionBranch, decodeOption, valid]

theorem option_select_exhaustive (P : Int → Prop) [DecidablePred P]
    (wire : Wire) (valid : optionValid P wire)
    (noneCase : α) (someCase : Int → α) :
    (wire = (0, 0) ∧ optionBranch P wire noneCase someCase = some noneCase) ∨
    (∃ payload, P payload ∧ wire = (1, payload) ∧
      optionBranch P wire noneCase someCase = some (someCase payload)) := by
  rcases wire with ⟨tag, payload⟩
  change (tag = 0 ∧ payload = 0) ∨ (tag = 1 ∧ P payload) at valid
  rcases valid with ⟨tagZero, payloadZero⟩ | ⟨tagOne, validPayload⟩
  · subst tag
    subst payload
    exact Or.inl ⟨rfl, option_select_none P noneCase someCase⟩
  · subst tag
    exact Or.inr ⟨payload, validPayload, rfl,
      option_select_some P payload validPayload noneCase someCase⟩

theorem option_select_invalid (P : Int → Prop) [DecidablePred P]
    (wire : Wire) (invalid : ¬ optionValid P wire)
    (noneCase : α) (someCase : Int → α) :
    optionBranch P wire noneCase someCase = none := by
  cases observed : decodeOption P wire with
  | none => simp [optionBranch, observed]
  | some value =>
    have accepted : (decodeOption P wire).isSome = true := by simp [observed]
    exact False.elim (invalid ((option_valid_iff_decodable P wire).mpr accepted))

theorem option_bool_roundtrip (value : Bool) :
    decodeOption boolValid (encodeOption (some (encodeBool value))) =
      some (some (encodeBool value)) :=
  option_some_roundtrip boolValid (encodeBool value) (bool_encoding_valid value)


-- Except.error is the Err constructor; Except.ok is Ok.
def encodeResult : Except Int Int → Wire
  | .ok value => (0, value)
  | .error value => (1, value)

def resultValid (okP errP : Int → Prop) (wire : Wire) : Prop :=
  (wire.1 = 0 ∧ okP wire.2) ∨ (wire.1 = 1 ∧ errP wire.2)

def decodeResult (okP errP : Int → Prop) [DecidablePred okP]
    [DecidablePred errP] (wire : Wire) : Option (Except Int Int) :=
  if wire.1 = 0 then
    if okP wire.2 then some (.ok wire.2) else none
  else if wire.1 = 1 then
    if errP wire.2 then some (.error wire.2) else none
  else none

theorem result_ok_roundtrip (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP]
    (value : Int) (valid : okP value) :
    decodeResult okP errP (encodeResult (.ok value)) = some (.ok value) := by
  simp [encodeResult, decodeResult, valid]

theorem result_err_roundtrip (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP]
    (value : Int) (valid : errP value) :
    decodeResult okP errP (encodeResult (.error value)) = some (.error value) := by
  simp [encodeResult, decodeResult, valid]

theorem result_bool_ok_roundtrip (errP : Int → Prop) [DecidablePred errP]
    (value : Bool) :
    decodeResult boolValid errP
      (encodeResult (.ok (encodeBool value))) =
        some (.ok (encodeBool value)) :=
  result_ok_roundtrip boolValid errP (encodeBool value) (bool_encoding_valid value)

theorem result_valid_iff_decodable (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP] (wire : Wire) :
    resultValid okP errP wire ↔ (decodeResult okP errP wire).isSome = true := by
  rcases wire with ⟨tag, payload⟩
  by_cases zeroTag : tag = 0
  · subst tag
    by_cases valid : okP payload
    · simp [resultValid, decodeResult, valid]
    · simp [resultValid, decodeResult, valid]
  · by_cases oneTag : tag = 1
    · subst tag
      by_cases valid : errP payload
      · simp [resultValid, decodeResult, valid]
      · simp [resultValid, decodeResult, valid]
    · simp [resultValid, decodeResult, zeroTag, oneTag]

theorem result_decode_encode (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP] (wire : Wire)
    (value : Except Int Int) (decoded : decodeResult okP errP wire = some value) :
    encodeResult value = wire := by
  rcases wire with ⟨tag, payload⟩
  by_cases zeroTag : tag = 0
  · subst tag
    by_cases valid : okP payload
    · simp [decodeResult, valid] at decoded
      subst value
      rfl
    · simp [decodeResult, valid] at decoded
  · by_cases oneTag : tag = 1
    · subst tag
      by_cases valid : errP payload
      · simp [decodeResult, valid] at decoded
        subst value
        rfl
      · simp [decodeResult, valid] at decoded
    · simp [decodeResult, zeroTag, oneTag] at decoded

theorem result_ok_ne_err (ok err : Int) :
    encodeResult (.ok ok) ≠ encodeResult (.error err) := by
  simp [encodeResult]

theorem result_ok_injective (a b : Int)
    (equal : encodeResult (.ok a) = encodeResult (.ok b)) : a = b := by
  exact congrArg Prod.snd equal

theorem result_err_injective (a b : Int)
    (equal : encodeResult (.error a) = encodeResult (.error b)) : a = b := by
  exact congrArg Prod.snd equal

def resultBranch (okP errP : Int → Prop) [DecidablePred okP]
    [DecidablePred errP] (wire : Wire) (okCase errCase : Int → α) : Option α :=
  (decodeResult okP errP wire).map fun
    | .ok value => okCase value
    | .error value => errCase value

theorem result_select_ok (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP] (value : Int) (valid : okP value)
    (okCase errCase : Int → α) :
    resultBranch okP errP (0, value) okCase errCase = some (okCase value) := by
  simp [resultBranch, decodeResult, valid]

theorem result_select_err (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP] (value : Int) (valid : errP value)
    (okCase errCase : Int → α) :
    resultBranch okP errP (1, value) okCase errCase = some (errCase value) := by
  simp [resultBranch, decodeResult, valid]

theorem result_select_exhaustive (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP] (wire : Wire)
    (valid : resultValid okP errP wire) (okCase errCase : Int → α) :
    (∃ payload, okP payload ∧ wire = (0, payload) ∧
      resultBranch okP errP wire okCase errCase = some (okCase payload)) ∨
    (∃ payload, errP payload ∧ wire = (1, payload) ∧
      resultBranch okP errP wire okCase errCase = some (errCase payload)) := by
  rcases wire with ⟨tag, payload⟩
  change (tag = 0 ∧ okP payload) ∨ (tag = 1 ∧ errP payload) at valid
  rcases valid with ⟨tagZero, validPayload⟩ | ⟨tagOne, validPayload⟩
  · subst tag
    exact Or.inl ⟨payload, validPayload, rfl,
      result_select_ok okP errP payload validPayload okCase errCase⟩
  · subst tag
    exact Or.inr ⟨payload, validPayload, rfl,
      result_select_err okP errP payload validPayload okCase errCase⟩

theorem result_select_invalid (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP] (wire : Wire)
    (invalid : ¬ resultValid okP errP wire) (okCase errCase : Int → α) :
    resultBranch okP errP wire okCase errCase = none := by
  cases observed : decodeResult okP errP wire with
  | none => simp [resultBranch, observed]
  | some value =>
    have accepted : (decodeResult okP errP wire).isSome = true := by simp [observed]
    exact False.elim (invalid ((result_valid_iff_decodable okP errP wire).mpr accepted))

-- The decoders do not silently accept malformed tags or a nonzero None payload.
theorem option_reject_noncanonical_none (P : Int → Prop) [DecidablePred P]
    (payload : Int) (nonzero : payload ≠ 0) :
    decodeOption P (0, payload) = none := by
  simp [decodeOption, nonzero]

theorem option_reject_bad_tag (P : Int → Prop) [DecidablePred P]
    (tag payload : Int) (notNone : tag ≠ 0) (notSome : tag ≠ 1) :
    decodeOption P (tag, payload) = none := by
  simp [decodeOption, notNone, notSome]

theorem result_reject_bad_tag (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP]
    (tag payload : Int) (notOk : tag ≠ 0) (notErr : tag ≠ 1) :
    decodeResult okP errP (tag, payload) = none := by
  simp [decodeResult, notOk, notErr]

theorem option_reject_bad_payload (P : Int → Prop) [DecidablePred P]
    (payload : Int) (invalid : ¬ P payload) :
    decodeOption P (1, payload) = none := by
  simp [decodeOption, invalid]

theorem result_reject_bad_ok (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP]
    (payload : Int) (invalid : ¬ okP payload) :
    decodeResult okP errP (0, payload) = none := by
  simp [decodeResult, invalid]

theorem result_reject_bad_err (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP]
    (payload : Int) (invalid : ¬ errP payload) :
    decodeResult okP errP (1, payload) = none := by
  simp [decodeResult, invalid]

-- Result's zero payload is meaningful on BOTH branches; Option's None zero
-- is instead required even if the Some payload domain excludes zero.
theorem result_zero_distinct (okP errP : Int → Prop)
    [DecidablePred okP] [DecidablePred errP]
    (okZero : okP 0) (errZero : errP 0) :
    decodeResult okP errP (0, 0) = some (.ok 0) ∧
    decodeResult okP errP (1, 0) = some (.error 0) := by
  simp [decodeResult, okZero, errZero]

#print axioms bool_roundtrip
#print axioms bool_encoding_valid
#print axioms bool_valid_iff_decodable
#print axioms bool_decode_encoding
#print axioms integer_two_not_bool
#print axioms option_none_roundtrip
#print axioms option_some_roundtrip
#print axioms option_valid_iff_decodable
#print axioms option_decode_encode
#print axioms option_none_ne_some
#print axioms option_some_injective
#print axioms option_select_none
#print axioms option_select_some
#print axioms option_select_invalid
#print axioms option_select_exhaustive
#print axioms option_bool_roundtrip
#print axioms result_ok_roundtrip
#print axioms result_bool_ok_roundtrip
#print axioms result_err_roundtrip
#print axioms result_valid_iff_decodable
#print axioms result_decode_encode
#print axioms result_ok_ne_err
#print axioms result_ok_injective
#print axioms result_err_injective
#print axioms result_select_ok
#print axioms result_select_err
#print axioms result_select_invalid
#print axioms result_select_exhaustive
#print axioms option_reject_noncanonical_none
#print axioms option_reject_bad_tag
#print axioms result_reject_bad_tag
#print axioms option_reject_bad_payload
#print axioms result_reject_bad_ok
#print axioms result_reject_bad_err
#print axioms result_zero_distinct

end Outcomes
