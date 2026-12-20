import Ral.Term

namespace Ral

/- Untrusted, serializable object syntax. Every successful check returns a
   term together with a kernel-checked equality to this exact input syntax. -/
inductive Raw where
  | variable (index : Nat)
  | literal (type : Ty) (value : Value)
  | bind (value body : Raw)
  | successor (value : Raw)
  | pair (x y : Raw)
  | first (value : Raw)
  | second (value : Raw)
  | left (other : Ty) (value : Raw)
  | right (other : Ty) (value : Raw)
  | cases (value lhs rhs : Raw)
  | natFold (count initial body : Raw)
  | roll (description : Desc) (value : Raw)
  | unroll (value : Raw)
  | fold (result : Ty) (value body : Raw)
  | call (parameter : Ty) (function argument : Raw)
  | get (address : Nat)
  | put (address : Nat) (value : Raw)
  | emit (value : Raw)
  | fail (type : Ty) (code : Nat)
  deriving DecidableEq, Repr

def Term.erase : Term store event context type → Raw
  | .variable v => .variable v.index
  | @Term.literal _ _ type _ value => .literal type value.val
  | .bind value body => .bind value.erase body.erase
  | .successor value => .successor value.erase
  | .pair x y => .pair x.erase y.erase
  | .first value => .first value.erase
  | .second value => .second value.erase
  | @Term.left _ _ _ _ b value => .left b value.erase
  | @Term.right _ _ _ _ a value => .right a value.erase
  | .cases value lhs rhs => .cases value.erase lhs.erase rhs.erase
  | .natFold count initial body => .natFold count.erase initial.erase body.erase
  | @Term.roll _ _ _ d value => .roll d value.erase
  | .unroll value => .unroll value.erase
  | @Term.fold _ _ _ _ a value body => .fold a value.erase body.erase
  | @Term.call _ _ a _ _ function argument => .call a function.erase argument.erase
  | .get address => .get address.index
  | .put address value => .put address.index value.erase
  | .emit value => .emit value.erase
  | @Term.fail _ _ _ type code => .fail type code

abbrev CheckedSource (store : List Ty) (event : Ty) (context : List Ty) (source : Raw) :=
  Σ type, { term : Term store event context type // term.erase = source }

inductive CheckError where
  | unboundVariable (index : Nat)
  | invalidLiteral (type : Ty)
  | typeMismatch (expected actual : Ty)
  | expectedProduct
  | expectedSum
  | expectedRecursive
  | unknownAddress (index : Nat)
  deriving Repr, DecidableEq

def expectType (expected : Ty) (found : CheckedSource store event context source) :
    Except CheckError { term : Term store event context expected // term.erase = source } :=
  if h : found.fst = expected then
    match found, h with
    | ⟨_, term⟩, rfl => .ok term
  else .error (.typeMismatch expected found.fst)

def check (store : List Ty) (event : Ty) (context : List Ty) :
    (source : Raw) → Except CheckError (CheckedSource store event context source)
  | .variable index =>
    match h : lookup context index with
    | none => .error (.unboundVariable index)
    | some ⟨type, v⟩ => .ok ⟨type, .variable v, congrArg Raw.variable (lookup_exact context index type v h)⟩
  | .literal type value =>
    if h : checkValue value type = true then
      .ok ⟨type, .literal ⟨value, checkValue_sound h⟩, rfl⟩
    else .error (.invalidLiteral type)
  | .bind value body => do
    let ⟨a, v, hv⟩ ← check store event context value
    let ⟨b, term, ht⟩ ← check store event (a :: context) body
    pure ⟨b, .bind v term, by simp [Term.erase, hv, ht]⟩
  | .successor value => do
    let ⟨v, hv⟩ ← expectType .nat (← check store event context value)
    pure ⟨.nat, .successor v, by simp [Term.erase, hv]⟩
  | .pair x y => do
    let ⟨a, vx, hx⟩ ← check store event context x
    let ⟨b, vy, hy⟩ ← check store event context y
    pure ⟨.product a b, .pair vx vy, by simp [Term.erase, hx, hy]⟩
  | .first value => do
    match ← check store event context value with
    | ⟨.product a _, v, hv⟩ => pure ⟨a, .first v, by simp [Term.erase, hv]⟩
    | _ => .error .expectedProduct
  | .second value => do
    match ← check store event context value with
    | ⟨.product _ b, v, hv⟩ => pure ⟨b, .second v, by simp [Term.erase, hv]⟩
    | _ => .error .expectedProduct
  | .left other value => do
    let ⟨a, v, hv⟩ ← check store event context value
    pure ⟨.sum a other, .left v, by simp [Term.erase, hv]⟩
  | .right other value => do
    let ⟨b, v, hv⟩ ← check store event context value
    pure ⟨.sum other b, .right v, by simp [Term.erase, hv]⟩
  | .cases value lhs rhs => do
    match ← check store event context value with
    | ⟨.sum a b, v, hv⟩ =>
      let ⟨c, l, hl⟩ ← check store event (a :: context) lhs
      let ⟨r, hr⟩ ← expectType c (← check store event (b :: context) rhs)
      pure ⟨c, .cases v l r, by simp [Term.erase, hv, hl, hr]⟩
    | _ => .error .expectedSum
  | .natFold count initial body => do
    let ⟨n, hn⟩ ← expectType .nat (← check store event context count)
    let ⟨a, value, hv⟩ ← check store event context initial
    let ⟨term, ht⟩ ← expectType a (← check store event (.nat :: a :: context) body)
    pure ⟨a, .natFold n value term, by simp [Term.erase, hn, hv, ht]⟩
  | .roll description value => do
    let ⟨v, hv⟩ ← expectType (description.instantiate (.mu description)) (← check store event context value)
    pure ⟨.mu description, .roll v, by simp [Term.erase, hv]⟩
  | .unroll value => do
    match ← check store event context value with
    | ⟨.mu d, v, hv⟩ => pure ⟨d.instantiate (.mu d), .unroll v, by simp [Term.erase, hv]⟩
    | _ => .error .expectedRecursive
  | .fold result value body => do
    match ← check store event context value with
    | ⟨.mu d, v, hv⟩ =>
      let ⟨term, ht⟩ ← expectType result (← check store event (d.instantiate result :: context) body)
      pure ⟨result, .fold v term, by simp [Term.erase, hv, ht]⟩
    | _ => .error .expectedRecursive
  | .call parameter function argument => do
    let ⟨result, f, hf⟩ ← check store event [parameter] function
    let ⟨a, ha⟩ ← expectType parameter (← check store event context argument)
    pure ⟨result, .call f a, by simp [Term.erase, hf, ha]⟩
  | .get index =>
    match h : lookup store index with
    | none => .error (.unknownAddress index)
    | some ⟨type, address⟩ => .ok ⟨type, .get address, congrArg Raw.get (lookup_exact store index type address h)⟩
  | .put index value => do
    match h : lookup store index with
    | none => .error (.unknownAddress index)
    | some ⟨type, address⟩ =>
      let ⟨v, hv⟩ ← expectType type (← check store event context value)
      pure ⟨.unit, .put address v, by simp [Term.erase, hv, lookup_exact store index type address h]⟩
  | .emit value => do
    let ⟨v, hv⟩ ← expectType event (← check store event context value)
    pure ⟨.unit, .emit v, by simp [Term.erase, hv]⟩
  | .fail type code => .ok ⟨type, .fail code, rfl⟩

theorem admitted_source_exact (checked : CheckedSource store event context source) :
    checked.snd.val.erase = source := checked.snd.property

/- Raw typing is not a separate guessed checker: it is exactly inhabitation of
   the executable typed representation whose erasure is the input program. -/
def WellTyped (store : List Ty) (event : Ty) (context : List Ty) (source : Raw) (type : Ty) : Prop :=
  ∃ term : Term store event context type, term.erase = source

theorem check_sound (source : Raw) (checked : CheckedSource store event context source)
    (_accepted : check store event context source = .ok checked) :
    WellTyped store event context source checked.fst :=
  ⟨checked.snd.val, checked.snd.property⟩

end Ral
