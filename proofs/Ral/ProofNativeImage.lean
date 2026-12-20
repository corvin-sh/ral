namespace Ral.ProofNative.Source.Atomic

/-- Stack addresses include the incarnation of the slot, not just its index. -/
structure Place where
  slot : Nat
  generation : Nat
  fields : List String := []

inductive Val where
  | int (x : Int64)
  | flag (x : Bool)
  | bytes (block : Storage.Buffer) (xs : ByteArray)
  | seq (block : Storage.Buffer) (xs : Array Val)
  | record (fields : List (String × Val))
  | tag (name : String) (payload : Option Val)
  | address (p : Place)

/- Portable, prefix-decodable slot images. These are not a transmute of
Rust objects. No padding, unstable enum discriminants or stack loans are
copied. Descriptor generations are identities, not native pointers. -/
namespace Image
open Words
abbrev Octets := List UInt8
abbrev Put (α : Type) := α → Option Octets
abbrev Get (α : Type) := Octets → Option (α × Octets)

def Correct {α : Type} (put : Put α) (get : Get α) : Prop :=
  ∀ x bs, put x = some bs → ∀ tail, get (bs ++ tail) = some (x,tail)

private def putBlock (b : Storage.Buffer) : Octets :=
  count b.limit ++ count b.shape.size ++ count b.shape.alignment ++
  count b.capacity ++ count b.base ++ count b.generation

private def getBlock : Get Storage.Buffer := fun bs => do
  let (limit,bs) ← readCount bs
  let (size,bs) ← readCount bs
  let (alignment,bs) ← readCount bs
  let (capacity,bs) ← readCount bs
  let (base,bs) ← readCount bs
  let (generation,bs) ← readCount bs
  return (⟨limit,⟨size,alignment⟩,capacity,base,generation⟩,bs)

@[simp] private theorem block_ok (b : Storage.Buffer) (tail : Octets) :
    getBlock (putBlock b ++ tail) = some (b,tail) := by
  simp [getBlock,putBlock,List.append_assoc]

private def many {α : Type} (put : Put α) : Put (List α)
  | [] => some []
  | x :: xs => do return (← put x) ++ (← many put xs)

private def takeN {α : Type} (get : Get α) : Nat → Get (List α)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (x,rest) ← get bs
    let (xs,tail) ← takeN get n rest
    return (x::xs,tail)

private theorem many_ok {α : Type} {put : Put α} {get : Get α} (ok : Correct put get)
    (xs : List α) (bs : Octets) (h : many put xs = some bs) (tail : Octets) :
    takeN get xs.length (bs ++ tail) = some (xs,tail) := by
  induction xs generalizing bs with
  | nil => simp [many] at h; subst bs; rfl
  | cons x xs ih =>
    cases hx : put x with
    | none => simp [many,hx] at h
    | some a =>
      cases hs : many put xs with
      | none => simp [many,hx,hs] at h
      | some b =>
        simp [many,hx,hs] at h
        subst bs
        simp [takeN,List.append_assoc,ok x a hx,ih b hs]

private def named (put : Put Val) : Put (String × Val) := fun (name,x) => do
  return text name ++ (← put x)

private def getNamed (get : Get Val) : Get (String × Val) := fun bs => do
  let (name,rest) ← readText bs
  let (x,tail) ← get rest
  return ((name,x),tail)

private theorem named_ok {put : Put Val} {get : Get Val} (ok : Correct put get) :
    Correct (named put) (getNamed get) := by
  rintro ⟨name,x⟩ bs h tail
  cases hx : put x with
  | none => simp [named,hx] at h
  | some a =>
    simp [named,hx] at h
    subst bs
    simp [getNamed,List.append_assoc,ok x a hx]

/-- A refused encoding is not the encoding of any value. In particular
an address used to implement a loan may never be stored as owned data. -/
def pack : Nat → Put Val
  | 0, _ => none
  | _+1, .address _ => none
  | _+1, .int x => some (0 :: int x)
  | _+1, .flag x => some (1 :: flag x)
  | _+1, .bytes b xs => some (2 :: (putBlock b ++ bytes xs.data.toList))
  | n+1, .seq b xs => do return 3 :: (putBlock b ++ count xs.size ++ (← many (pack n) xs.toList))
  | n+1, .record fs => do return 4 :: (count fs.length ++ (← many (named (pack n)) fs))
  | _+1, .tag name none => some (5 :: text name)
  | n+1, .tag name (some v) => do return 6 :: (text name ++ (← pack n v))

def unpack : Nat → Get Val
  | 0, _ | _, [] => none
  | n+1, tag :: bs => do
    match tag with
    | 0 => let (x,t) ← readInt bs; return (.int x,t)
    | 1 => let (x,t) ← readFlag bs; return (.flag x,t)
    | 2 =>
      let (b,r) ← getBlock bs
      let (xs,t) ← readBytes r
      return (.bytes b ⟨xs.toArray⟩,t)
    | 3 =>
      let (b,r) ← getBlock bs
      let (len,r) ← readCount r
      let (xs,t) ← takeN (unpack n) len r
      return (.seq b xs.toArray,t)
    | 4 =>
      let (len,r) ← readCount bs
      let (fs,t) ← takeN (getNamed (unpack n)) len r
      return (.record fs,t)
    | 5 => let (name,t) ← readText bs; return (.tag name none,t)
    | 6 =>
      let (name,r) ← readText bs
      let (v,t) ← unpack n r
      return (.tag name (some v),t)
    | _ => none

theorem roundtrip (depth : Nat) : Correct (pack depth) (unpack depth) := by
  induction depth with
  | zero => intro x bs h; simp [pack] at h
  | succ n ih =>
    intro x bs h tail
    cases x with
    | address => simp [pack] at h
    | int x => simp [pack] at h; subst bs; simp [unpack]
    | flag x => simp [pack] at h; subst bs; simp [unpack]
    | bytes b xs =>
      simp [pack] at h; subst bs; simp [unpack,List.append_assoc]
    | seq b xs =>
      cases hs : many (pack n) xs.toList with
      | none => simp [pack,hs] at h
      | some a =>
        simp [pack,hs] at h; subst bs
        have read := many_ok ih _ _ hs tail
        simp only [Array.length_toList] at read
        simp [unpack,List.append_assoc,read]
    | record fs =>
      cases hs : many (named (pack n)) fs with
      | none => simp [pack,hs] at h
      | some a =>
        simp [pack,hs] at h; subst bs
        simp [unpack,List.append_assoc,many_ok (named_ok ih) _ _ hs tail]
    | tag name v =>
      cases v with
      | none => simp [pack] at h; subst bs; simp [unpack]
      | some x =>
        cases hx : pack n x with
        | none => simp [pack,hx] at h
        | some a =>
          simp [pack,hx] at h; subst bs
          simp [unpack,List.append_assoc,ih x a hx]

def decode (bs : Octets) : Option Val := do
  let (v,[]) ← unpack 256 bs | none
  return v

theorem decode_written (v : Val) (bs : Octets) (h : pack 256 v = some bs) : decode bs = some v := by
  have read := roundtrip 256 v bs h []
  rw [List.append_nil] at read
  simp [decode,read]

theorem unique (v w : Val) (bs : Octets) (left : pack 256 v = some bs) (right : pack 256 w = some bs) :
    v = w := Option.some.inj ((decode_written _ _ left).symm.trans (decode_written _ _ right))

end Image
end Ral.ProofNative.Source.Atomic
