import Std

namespace Ral

/- Closed first-order types and strictly positive polynomial descriptions.
   Recursive positions have no function/negative constructor. A description
   may refer to already constructed closed types through `constant`. -/
mutual
  inductive Ty where
    | unit
    | nat
    | sum (left right : Ty)
    | product (left right : Ty)
    | mu (description : Desc)
    deriving DecidableEq, Repr
  inductive Desc where
    | constant (type : Ty)
    | recursive
    | sum (left right : Desc)
    | product (left right : Desc)
    deriving DecidableEq, Repr
end

def Desc.instantiate : Desc → Ty → Ty
  | .constant type, _ => type
  | .recursive, type => type
  | .sum left right, type => .sum (left.instantiate type) (right.instantiate type)
  | .product left right, type => .product (left.instantiate type) (right.instantiate type)

inductive Value where
  | unit
  | nat (value : Nat)
  | left (value : Value)
  | right (value : Value)
  | pair (first second : Value)
  | roll (value : Value)
  deriving DecidableEq, Repr

inductive HasType : Value → Ty → Prop where
  | unit : HasType .unit .unit
  | nat : HasType (.nat n) .nat
  | left : HasType v a → HasType (.left v) (.sum a b)
  | right : HasType v b → HasType (.right v) (.sum a b)
  | pair : HasType v a → HasType w b → HasType (.pair v w) (.product a b)
  | roll : HasType v (d.instantiate (.mu d)) → HasType (.roll v) (.mu d)

def checkValue : Value → Ty → Bool
  | .unit, .unit => true
  | .nat _, .nat => true
  | .left v, .sum a _ => checkValue v a
  | .right v, .sum _ b => checkValue v b
  | .pair v w, .product a b => checkValue v a && checkValue w b
  | .roll v, .mu d => checkValue v (d.instantiate (.mu d))
  | _, _ => false

theorem checkValue_sound {v : Value} {type : Ty} :
    checkValue v type = true → HasType v type := by
  induction v generalizing type with
  | unit => cases type <;> simp [checkValue]; exact HasType.unit
  | nat n => cases type <;> simp [checkValue]; exact HasType.nat
  | left v ih =>
    cases type <;> simp [checkValue]
    exact fun h => HasType.left (ih h)
  | right v ih =>
    cases type <;> simp [checkValue]
    exact fun h => HasType.right (ih h)
  | pair v w ihv ihw =>
    cases type <;> simp [checkValue]
    exact fun hv hw => HasType.pair (ihv hv) (ihw hw)
  | roll v ih =>
    cases type <;> simp [checkValue]
    exact fun h => HasType.roll (ih h)

theorem checkValue_complete {v : Value} {type : Ty} (h : HasType v type) :
    checkValue v type = true := by
  induction h <;> simp_all [checkValue]

abbrev Checked (type : Ty) := { value : Value // HasType value type }

def validateValue (value : Value) (type : Ty) : Option (Checked type) :=
  if h : checkValue value type = true then some ⟨value, checkValue_sound h⟩ else none

theorem validateValue_exact (value : Value) (type : Ty) (checked : Checked type)
    (h : validateValue value type = some checked) : checked.val = value := by
  unfold validateValue at h
  split at h
  · cases h
    rfl
  · contradiction

def Ty.boolean : Ty := .sum .unit .unit
def Ty.option (a : Ty) : Ty := .sum .unit a
def Ty.list (a : Ty) : Ty := .mu (.sum (.constant .unit) (.product (.constant a) .recursive))
def Ty.tree (a : Ty) : Ty :=
  .mu (.sum (.constant .unit) (.product (.constant a) (.product .recursive .recursive)))

/- Context membership uses de Bruijn positions. Names are resolved before this
   representation, so binding and substitution cannot capture surface names. -/
inductive Var : List Ty → Ty → Type where
  | zero : Var (a :: context) a
  | successor : Var context a → Var (b :: context) a

def Var.index : Var context a → Nat
  | .zero => 0
  | .successor v => v.index + 1

def lookup : (context : List Ty) → Nat → Option (Σ a, Var context a)
  | [], _ => none
  | a :: _, 0 => some ⟨a, .zero⟩
  | _ :: context, n + 1 => do
    let ⟨a, v⟩ ← lookup context n
    pure ⟨a, .successor v⟩

theorem lookup_exact (context : List Ty) (n : Nat) (a : Ty) (v : Var context a)
    (h : lookup context n = some ⟨a, v⟩) : v.index = n := by
  induction context generalizing n with
  | nil => simp [lookup] at h
  | cons b context ih =>
    cases n with
    | zero => cases h; rfl
    | succ n =>
      cases hw : lookup context n with
      | none => simp [lookup, hw] at h
      | some found =>
        obtain ⟨c, w⟩ := found
        change (lookup context n).bind (fun found =>
          some (⟨found.fst, Var.successor found.snd⟩ : Σ type, Var (b :: context) type)) = some ⟨a, v⟩ at h
        rw [hw] at h
        have hv := Option.some.inj h
        cases hv
        simpa [Var.index] using congrArg Nat.succ (ih n w hw)

abbrev Environment (context : List Ty) := ∀ {type}, Var context type → Checked type

def Environment.empty : Environment [] := fun v => nomatch v

def Environment.cons (value : Checked a) (env : Environment context) : Environment (a :: context)
  | _, .zero => value
  | _, .successor v => env v

end Ral
