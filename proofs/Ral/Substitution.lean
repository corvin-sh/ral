import Ral.Binding

namespace Ral

@[simp] theorem Substitution.lift_renamed (subst : Substitution store event source middle)
    (rename : Renaming middle target) :
    (Substitution.lift (fun v => (subst v).rename rename) : Substitution store event (a :: source) (a :: target)) =
      (fun {type} (v : Var (a :: source) type) => (Substitution.lift subst v).rename (Renaming.lift rename)) := by
  funext type v
  cases v <;> simp [Substitution.lift, Term.rename, Term.rename_compose] <;> rfl

theorem Term.rename_substitute (term : Term store event source type)
    (subst : Substitution store event source middle) (rename : Renaming middle target) :
    (term.substitute subst).rename rename = term.substitute (fun v => (subst v).rename rename) := by
  induction term generalizing middle target <;>
    simp_all [Term.substitute, Term.rename, Substitution.lift_renamed]

@[simp] theorem Substitution.lift_after_renaming (rename : Renaming source middle)
    (subst : Substitution store event middle target) :
    (Substitution.lift (fun v => subst (rename v)) : Substitution store event (a :: source) (a :: target)) =
      (fun {type} (v : Var (a :: source) type) => Substitution.lift subst (Renaming.lift rename v)) := by
  funext type v
  cases v <;> rfl

theorem Term.substitute_rename (term : Term store event source type)
    (rename : Renaming source middle) (subst : Substitution store event middle target) :
    (term.rename rename).substitute subst = term.substitute (fun v => subst (rename v)) := by
  induction term generalizing middle target <;>
    simp_all [Term.rename, Term.substitute, Substitution.lift_after_renaming]

@[simp] theorem Substitution.lift_composed (first : Substitution store event source middle)
    (second : Substitution store event middle target) :
    (Substitution.lift (fun v => (first v).substitute second) : Substitution store event (a :: source) (a :: target)) =
      (fun {type} (v : Var (a :: source) type) => (Substitution.lift first v).substitute (Substitution.lift second)) := by
  funext type v
  cases v <;>
    simp [Substitution.lift, Term.substitute, Term.rename_substitute, Term.substitute_rename]

theorem Term.substitute_compose (term : Term store event source type)
    (first : Substitution store event source middle) (second : Substitution store event middle target) :
    (term.substitute first).substitute second = term.substitute (fun v => (first v).substitute second) := by
  induction term generalizing middle target <;>
    simp_all [Term.substitute, Substitution.lift_composed]

end Ral
