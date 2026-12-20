import Ral.Composition

namespace Ral

/-- Constructive terminal discrimination; no termination premise or choice. -/
theorem terminal_cases (control : Control store event result) :
    (∃ value, control = .returning value .done) ∨
      (∀ value, control ≠ .returning value .done) := by
  cases control with
  | evaluate term env rest => right; intro value impossible; cases impossible
  | natLoop count index value env body rest => right; intro output impossible; cases impossible
  | map root description value env body rest => right; intro output impossible; cases impossible
  | returning value rest =>
    cases rest
    case done => exact .inl ⟨value, rfl⟩
    all_goals right; intro output impossible; cases impossible

theorem step_success_terminal (control : Control store event result) (world : World store event)
    (value : Checked result) (final : World store event)
    (observed : step control world = .success value final) :
    control = .returning value .done ∧ final = world := by
  cases control with
  | evaluate term env rest => cases term <;> simp [step] at observed
  | returning before rest =>
    cases rest <;> simp_all [step]
    all_goals split at observed <;> simp_all
  | natLoop count index before env body rest => cases count <;> simp [step] at observed
  | map root description before env body rest =>
    cases description <;> simp [step] at observed
    all_goals split at observed <;> simp_all

theorem execute_zero_nonterminal (control : Control store event result) (world : World store event)
    (notTerminal : ∀ value, control ≠ .returning value .done) :
    execute 0 cells control world = .resource .steps world 0 cells := by
  cases control with
  | evaluate term env rest => rfl
  | natLoop count index value env body rest => rfl
  | map root description value env body rest => rfl
  | returning value rest =>
    cases rest <;> try rfl
    exact False.elim (notTerminal value rfl)

theorem execute_succ_nonterminal (control : Control store event result) (world : World store event)
    (notTerminal : ∀ value, control ≠ .returning value .done) :
    execute (steps + 1) cells control world =
      match step control world with
      | .success value final => .success value final steps cells
      | .failure code final => .failure code final steps cells
      | .next next final cost =>
        if cost ≤ cells then execute steps (cells - cost) next final
        else .resource .cells world steps cells := by
  cases control with
  | evaluate term env rest => rfl
  | natLoop count index value env body rest => rfl
  | map root description value env body rest => rfl
  | returning value rest =>
    cases rest <;> try rfl
    exact False.elim (notTerminal value rfl)

/-- A successful bounded execution exposes its actual finite transition path and
exact consumed credits. This is not unbudgeted normalization. -/
theorem execute_success_path (steps cells : Nat) (control : Control store event result)
    (world : World store event) (value : Checked result) (final : World store event)
    (remainingSteps remainingCells : Nat)
    (observed : execute steps cells control world = .success value final remainingSteps remainingCells) :
    ∃ spentSteps spentCells,
      Reaches control world (.returning value .done) final spentSteps spentCells ∧
      steps = spentSteps + remainingSteps ∧ cells = spentCells + remainingCells := by
  induction steps generalizing cells control world with
  | zero =>
    rcases terminal_cases control with ⟨output, rfl⟩ | notTerminal
    · simp only [execute, Outcome.success.injEq] at observed
      rcases observed with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨0, 0, .refl, by omega, by omega⟩
    · rw [execute_zero_nonterminal control world notTerminal] at observed
      cases observed
  | succ steps ih =>
    rcases terminal_cases control with ⟨output, rfl⟩ | notTerminal
    · simp only [execute, Outcome.success.injEq] at observed
      rcases observed with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨0, 0, .refl, by omega, by omega⟩
    · rw [execute_succ_nonterminal control world notTerminal] at observed
      cases transition : step control world with
      | success output nextWorld =>
        exact False.elim (notTerminal output (step_success_terminal _ _ _ _ transition).1)
      | failure code nextWorld => simp [transition] at observed
      | next next nextWorld cost =>
        simp only [transition] at observed
        split at observed
        next admitted =>
          obtain ⟨spentSteps, spentCells, path, stepCount, cellCount⟩ :=
            ih (cells - cost) next nextWorld observed
          refine ⟨spentSteps + 1, spentCells + cost, .next transition path, ?_, ?_⟩ <;> omega
        next refused => cases observed

end Ral
