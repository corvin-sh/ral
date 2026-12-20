import Ral.Safety

namespace Ral

/- No claim about native bytes: these are the exact step and abstract-cell
   counters charged inside `execute`/`step`, with no credit recovery. -/
theorem execute_budget (steps cells : Nat) (control : Control store event result)
    (world : World store event) :
    (execute steps cells control world).budget.1 ≤ steps ∧
    (execute steps cells control world).budget.2 ≤ cells := by
  fun_induction execute steps cells control world <;> simp_all [Outcome.budget]
  all_goals try omega
  case case6 cells control world n next final cost transition less nonterminal =>
    simp [Nat.not_le.mpr less]

theorem evaluate_budget (steps cells : Nat) (term : Term store event context type)
    (env : Environment context) (world : World store event) :
    (evaluate steps cells term env world).budget.1 ≤ steps ∧
    (evaluate steps cells term env world).budget.2 ≤ cells :=
  execute_budget steps cells (.evaluate term env .done) world

end Ral
