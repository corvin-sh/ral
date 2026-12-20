import Ral.Term

namespace Ral

def Renaming.compose (first : Renaming source middle) (second : Renaming middle target) :
    Renaming source target := fun v => second (first v)

@[simp] theorem Renaming.lift_compose (first : Renaming source middle) (second : Renaming middle target) :
    (Renaming.lift (first.compose second) : Renaming (a :: source) (a :: target)) =
      (Renaming.compose (Renaming.lift first) (Renaming.lift second) : Renaming (a :: source) (a :: target)) := by
  funext type v
  cases v <;> rfl

theorem Term.rename_compose (term : Term store event source type)
    (first : Renaming source middle) (second : Renaming middle target) :
    (term.rename first).rename second = term.rename (first.compose second) := by
  induction term generalizing middle target <;>
    simp_all [Term.rename, Renaming.lift_compose, Renaming.compose]

def Substitution.single (value : Term store event context a) : Substitution store event (a :: context) context
  | _, .zero => value
  | _, .successor v => .variable v

@[simp] theorem Substitution.lift_bound (subst : Substitution store event source target) :
    Substitution.lift subst (Var.zero (a := a)) = Term.variable Var.zero := rfl

@[simp] theorem Substitution.lift_free (subst : Substitution store event source target) (v : Var source type) :
    Substitution.lift (a := a) subst (.successor v) = (subst v).rename Var.successor := rfl

@[simp] theorem Term.substitute_single_bound (value : Term store event context a) :
    (Term.variable Var.zero).substitute (Substitution.single value) = value := rfl

@[simp] theorem Term.substitute_single_free (value : Term store event context a) (v : Var context type) :
    (Term.variable (.successor v)).substitute (Substitution.single value) = .variable v := rfl

/- Names are a boundary representation only. The first equal entry wins,
   implementing lexical shadowing; a successful result contains its typed
   de Bruijn witness, not an unchecked integer. -/
def resolveName : (context : List Ty) → (names : List String) → String → Option (Σ type, Var context type)
  | [], _, _ => none
  | _ :: _, [], _ => none
  | type :: rest, name :: names, requested =>
    if name = requested then some ⟨type, .zero⟩
    else do
      let ⟨found, v⟩ ← resolveName rest names requested
      pure ⟨found, .successor v⟩

theorem resolveName_shadow (context : List Ty) (names : List String) (name : String) (type : Ty) :
    resolveName (type :: context) (name :: names) name = some ⟨type, .zero⟩ := by
  simp [resolveName]

theorem resolveName_outer (context : List Ty) (names : List String) (name requested : String)
    (type found : Ty) (v : Var context found) (different : name ≠ requested)
    (h : resolveName context names requested = some ⟨found, v⟩) :
    resolveName (type :: context) (name :: names) requested = some ⟨found, .successor v⟩ := by
  simp [resolveName, different, h]

end Ral
