namespace Ral.ProofNative.Source.Words

/-- Eight base-256 digits, least significant first. -/
private def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | k+1, n => UInt8.ofNat (n % 256) :: digits k (n / 256)

private def readDigits : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs)
  | _+1, [] => none
  | k+1, b :: bs => do
    let (n, tail) ← readDigits k bs
    return (b.toNat + 256 * n, tail)

private theorem digits_length (k n : Nat) : (digits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [digits, ih]

private theorem readDigits_digits (k n : Nat) (tail : List UInt8)
    (h : n < 256 ^ k) :
    readDigits k (digits k n ++ tail) = some (n, tail) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ k ih =>
    have hb : n % 256 < 256 := Nat.mod_lt _ (by omega)
    have hq : n / 256 < 256 ^ k := by
      have hm : n % 256 + 256 * (n / 256) = n := Nat.mod_add_div n 256
      have hp : 256 ^ (k+1) = 256 * 256 ^ k := by
        simp [Nat.pow_succ, Nat.mul_comm]
      omega
    simp only [digits, List.cons_append, readDigits]
    rw [ih (n / 256) hq]
    have hv : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      simp [Nat.mod_eq_of_lt hb]
    simp [hv, Nat.mod_add_div n 256]

private theorem readDigits_short (k : Nat) (bs : List UInt8)
    (h : bs.length < k) : readDigits k bs = none := by
  induction k generalizing bs with
  | zero => omega
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have ht : bs.length < k := by simpa using h
      simp [readDigits, ih bs ht]

/-- The signed word is serialized by its underlying unsigned bit pattern. -/
def int (x : Int64) : List UInt8 := digits 8 x.toUInt64.toNat

def readInt (bs : List UInt8) : Option (Int64 × List UInt8) := do
  let (n, tail) ← readDigits 8 bs
  return ((UInt64.ofNat n).toInt64, tail)

@[simp] theorem int_length (x : Int64) : (int x).length = 8 :=
  digits_length 8 _

theorem readInt_short (bs : List UInt8) (h : bs.length < 8) :
    readInt bs = none := by
  simp [readInt, readDigits_short 8 bs h]

@[simp] theorem readInt_int (x : Int64) (tail : List UInt8) :
    readInt (int x ++ tail) = some (x, tail) := by
  have hn : x.toUInt64.toNat < 256 ^ 8 := by
    have h := UInt64.toNat_lt x.toUInt64
    omega
  simp only [int, readInt, readDigits_digits 8 _ tail hn]
  simp [UInt64.ofNat_toNat, UInt64.toInt64]

/-- Only 0 and 1 are valid Boolean octets. -/
def flag (x : Bool) : List UInt8 := [if x then 1 else 0]

def readFlag : List UInt8 → Option (Bool × List UInt8)
  | [] => none
  | b :: tail =>
    if b == (0 : UInt8) then some (false, tail)
    else if b == (1 : UInt8) then some (true, tail)
    else none

@[simp] theorem readFlag_flag (x : Bool) (tail : List UInt8) :
    readFlag (flag x ++ tail) = some (x, tail) := by
  cases x <;> rfl

theorem readFlag_invalid (b : UInt8) (tail : List UInt8)
    (h0 : b ≠ 0) (h1 : b ≠ 1) : readFlag (b :: tail) = none := by
  simp [readFlag, h0, h1]

/-- A base-128 varint: high bit marks a following digit. No fixed width bound. -/
def count (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + n % 128) :: count (n / 128)
termination_by n
decreasing_by
  have h : 0 < n := by omega
  exact Nat.div_lt_self h (by omega)

/-- The end of a varint is determined by the high bit, not the input length. -/
def readCount : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else do
      let (n, tail) ← readCount bs
      return (b.toNat - 128 + 128 * n, tail)

@[simp] theorem readCount_count (n : Nat) (tail : List UInt8) :
    readCount (count n ++ tail) = some (n, tail) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [count]
    split
    · rename_i hsmall
      have hn : (UInt8.ofNat n).toNat = n := by
        simp; omega
      simp [readCount, hn, hsmall]
    · rename_i hlarge
      have hmod : n % 128 < 128 := Nat.mod_lt _ (by omega)
      have hb : (UInt8.ofNat (128 + n % 128)).toNat = 128 + n % 128 := by
        simp [UInt8.toNat_ofNat]; omega
      have hq : n / 128 < n := Nat.div_lt_self (by omega) (by omega)
      simp only [List.cons_append, readCount, hb,
        ite_eq_right (by omega : ¬ 128 + n % 128 < 128)]
      rw [ih (n / 128) hq]
      simp [Nat.mod_add_div n 128]

/-- A length-framed raw byte sequence; zeros and arbitrary non-UTF8 octets survive. -/
def bytes (bs : List UInt8) : List UInt8 := count bs.length ++ bs

private def readPayload : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, rest => some ([], rest)
  | _+1, [] => none
  | n+1, b :: rest => do
    let (data, tail) ← readPayload n rest
    return (b :: data, tail)

private theorem readPayload_append (bs tail : List UInt8) :
    readPayload bs.length (bs ++ tail) = some (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.length_cons, List.cons_append, readPayload, ih]; rfl

def readBytes (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (n, rest) ← readCount bs
  readPayload n rest

@[simp] theorem readBytes_bytes (bs tail : List UInt8) :
    readBytes (bytes bs ++ tail) = some (bs, tail) := by
  simp [bytes, readBytes, readPayload_append, List.append_assoc]

/-- UTF-8 bytes with an octet length prefix, including embedded NUL. -/
def text (s : String) : List UInt8 := bytes s.toUTF8.data.toList

def readText (bs : List UInt8) : Option (String × List UInt8) := do
  let (data, tail) ← readBytes bs
  let s ← String.fromUTF8? data.toByteArray
  return (s, tail)

@[simp] theorem readText_text (s : String) (tail : List UInt8) :
    readText (text s ++ tail) = some (s, tail) := by
  have harr : s.toUTF8.data.toList.toByteArray = s.toUTF8 :=
    ByteArray.ext (by simp [List.data_toByteArray, Array.toArray_toList])
  have hutf : String.fromUTF8? (s.toUTF8.data.toList.toByteArray) = some s := by
    rw [harr]
    unfold String.fromUTF8?
    split
    · rename_i h
      simp [String.toUTF8]
    · rename_i h
      exact False.elim (h s.isValidUTF8)
  have hutf' : String.fromUTF8? (s.toByteArray.data.toList.toByteArray) = some s := by
    simpa only [String.toUTF8] using hutf
  simp [text, readText, readBytes_bytes, hutf']

end Ral.ProofNative.Source.Words
