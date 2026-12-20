import Ral.Data

namespace Ral

/- The executable object representation is intrinsically typed. Its indices
   are erased by Lean compilation, not trusted runtime assertions. -/
inductive Term (store : List Ty) (event : Ty) : List Ty → Ty → Type where
  | variable : Var context type → Term store event context type
  | literal : Checked type → Term store event context type
  | bind : Term store event context a → Term store event (a :: context) b → Term store event context b
  | successor : Term store event context .nat → Term store event context .nat
  | pair : Term store event context a → Term store event context b → Term store event context (.product a b)
  | first : Term store event context (.product a b) → Term store event context a
  | second : Term store event context (.product a b) → Term store event context b
  | left : Term store event context a → Term store event context (.sum a b)
  | right : Term store event context b → Term store event context (.sum a b)
  | cases : Term store event context (.sum a b) →
      Term store event (a :: context) c → Term store event (b :: context) c → Term store event context c
  | natFold : Term store event context .nat → Term store event context a →
      Term store event (.nat :: a :: context) a → Term store event context a
  | roll : Term store event context (d.instantiate (.mu d)) → Term store event context (.mu d)
  | unroll : Term store event context (.mu d) → Term store event context (d.instantiate (.mu d))
  | fold : Term store event context (.mu d) →
      Term store event (d.instantiate a :: context) a → Term store event context a
  | call : Term store event [a] b → Term store event context a → Term store event context b
  | get : Var store type → Term store event context type
  | put : Var store type → Term store event context type → Term store event context .unit
  | emit : Term store event context event → Term store event context .unit
  | fail (code : Nat) : Term store event context type

abbrev Renaming (source target : List Ty) := ∀ {type}, Var source type → Var target type

def Renaming.lift (rename : Renaming source target) : Renaming (a :: source) (a :: target)
  | _, .zero => .zero
  | _, .successor v => .successor (rename v)

def Term.rename (rename : Renaming source target) :
    Term store event source type → Term store event target type
  | .variable v => .variable (rename v)
  | .literal v => .literal v
  | .bind value body => .bind (value.rename rename) (body.rename rename.lift)
  | .successor value => .successor (value.rename rename)
  | .pair x y => .pair (x.rename rename) (y.rename rename)
  | .first value => .first (value.rename rename)
  | .second value => .second (value.rename rename)
  | .left value => .left (value.rename rename)
  | .right value => .right (value.rename rename)
  | .cases value lhs rhs => .cases (value.rename rename) (lhs.rename rename.lift) (rhs.rename rename.lift)
  | .natFold count initial body =>
    .natFold (count.rename rename) (initial.rename rename) (body.rename (Renaming.lift (Renaming.lift rename)))
  | .roll value => .roll (value.rename rename)
  | .unroll value => .unroll (value.rename rename)
  | .fold value body => .fold (value.rename rename) (body.rename rename.lift)
  | .call function argument => .call function (argument.rename rename)
  | .get address => .get address
  | .put address value => .put address (value.rename rename)
  | .emit value => .emit (value.rename rename)
  | .fail code => .fail code

abbrev Substitution (store : List Ty) (event : Ty) (source target : List Ty) :=
  ∀ {type}, Var source type → Term store event target type

def Substitution.lift (subst : Substitution store event source target) :
    Substitution store event (a :: source) (a :: target)
  | _, .zero => .variable .zero
  | _, .successor v => (subst v).rename Var.successor

def Term.substitute (subst : Substitution store event source target) :
    Term store event source type → Term store event target type
  | .variable v => subst v
  | .literal v => .literal v
  | .bind value body => .bind (value.substitute subst) (body.substitute subst.lift)
  | .successor value => .successor (value.substitute subst)
  | .pair x y => .pair (x.substitute subst) (y.substitute subst)
  | .first value => .first (value.substitute subst)
  | .second value => .second (value.substitute subst)
  | .left value => .left (value.substitute subst)
  | .right value => .right (value.substitute subst)
  | .cases value lhs rhs => .cases (value.substitute subst) (lhs.substitute subst.lift) (rhs.substitute subst.lift)
  | .natFold count initial body =>
    .natFold (count.substitute subst) (initial.substitute subst) (body.substitute (Substitution.lift (Substitution.lift subst)))
  | .roll value => .roll (value.substitute subst)
  | .unroll value => .unroll (value.substitute subst)
  | .fold value body => .fold (value.substitute subst) (body.substitute subst.lift)
  | .call function argument => .call function (argument.substitute subst)
  | .get address => .get address
  | .put address value => .put address (value.substitute subst)
  | .emit value => .emit (value.substitute subst)
  | .fail code => .fail code

@[simp] theorem Renaming.lift_identity :
    (Renaming.lift (fun {type} (v : Var context type) => v) : Renaming (a :: context) (a :: context)) =
      (fun {type} (v : Var (a :: context) type) => v) := by
  funext type v
  cases v <;> rfl

@[simp] theorem Term.rename_identity (term : Term store event context type) :
    term.rename (fun v => v) = term := by
  induction term <;> simp_all [Term.rename]

@[simp] theorem Substitution.lift_identity :
    (Substitution.lift (fun {type} (v : Var context type) => (Term.variable v : Term store event context type)) :
      Substitution store event (a :: context) (a :: context)) =
      (fun {type} (v : Var (a :: context) type) => (Term.variable v : Term store event (a :: context) type)) := by
  funext type v
  cases v <;> rfl

@[simp] theorem Term.substitute_identity (term : Term store event context type) :
    term.substitute (fun v => .variable v) = term := by
  induction term <;> simp_all [Term.substitute]

end Ral
