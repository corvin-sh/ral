namespace Ral.ProofNative

/-- A host opcode may only be entered after its operand registers are initialized. -/
def Ready (opcode : Nat) (machine : Machine) : Prop :=
  match opcode with
  | 4 | 6 => machine.registers.item.isSome = true
  | 5 => machine.registers.index.isSome = true ∧ machine.registers.item.isSome = true
  | _ => True

/-- The non-host opcodes, as well as a terminal error, never require an operand. -/
theorem step_error_absorbs (limits : Limits) (index item : Effect Int)
    (opcode : Nat) (machine : Machine) (err : Error)
    (failed : machine.result = .error err) :
    step limits index item opcode machine = machine := by
  simp [step, failed]

theorem steps_error_absorbs (limits : Limits) (index item : Effect Int)
    (suffix : List Nat) (machine : Machine) (err : Error)
    (failed : machine.result = .error err) :
    suffix.foldl (fun m opcode => step limits index item opcode m) machine = machine := by
  induction suffix generalizing machine with
  | nil => rfl
  | cons opcode rest ih =>
    simp only [List.foldl_cons]
    rw [step_error_absorbs limits index item opcode machine err failed]
    exact ih machine failed

private theorem step_frame_safe (limits : Limits) (index item : Effect Int)
    (opcode : Nat) (machine : Machine)
    (safe : CollectionSafe limits machine.world) :
    CollectionSafe limits (step limits index item opcode machine).world ∧
    (step limits index item opcode machine).world.frame = machine.world.frame ∧
    (step limits index item opcode machine).world.loan = machine.world.loan := by
  cases h : machine.result with
  | error err => simp [step, h, safe]
  | ok v =>
    cases opcode with
    | zero => simpa [step, h, advance, failure] using safe
    | succ n =>
      cases n with
      | zero => simpa [step, h, advance, success] using safe
      | succ n =>
        cases n with
        | zero =>
          cases he : index machine.world.aux with
          | mk value aux =>
            cases value <;> simp [step, h, eval, he, advance, success, failure,
              CollectionSafe] at * <;> exact safe
        | succ n =>
          cases n with
          | zero =>
            cases he : item machine.world.aux with
            | mk value aux =>
              cases value <;> simp [step, h, eval, he, advance, success, failure,
                CollectionSafe] at * <;> exact safe
          | succ n =>
            cases n with
            | zero =>
              cases hi : machine.registers.item with
              | none => simp [step, h, hi, advance, failure, safe]
              | some value =>
                simpa [step, h, hi, advance] using
                  ⟨append_safe limits machine.world value safe,
                    (append_frame limits machine.world value).1,
                    (append_frame limits machine.world value).2⟩
            | succ n =>
              cases n with
              | zero =>
                cases hi : machine.registers.index with
                | none =>
                  cases hv : machine.registers.item with
                  | none => simpa [step, h, hi, hv, advance, failure] using safe
                  | some value => simpa [step, h, hi, hv, advance, failure] using safe
                | some position =>
                  cases hv : machine.registers.item with
                  | none => simpa [step, h, hi, hv, advance, failure] using safe
                  | some value =>
                    simpa [step, h, hi, hv, advance] using
                      ⟨set_safe limits machine.world position value safe,
                        (set_frame limits machine.world position value).1,
                        (set_frame limits machine.world position value).2⟩
              | succ n =>
                cases n with
                | zero =>
                  cases hi : machine.registers.item with
                  | none => simp [step, h, hi, advance, failure, safe]
                  | some value =>
                    simpa [step, h, hi, advance] using
                      ⟨push_safe limits machine.world value safe,
                        (push_frame limits machine.world value).1,
                        (push_frame limits machine.world value).2⟩
                | succ n => simp [step, h, advance, failure, safe]

/-- Every intermediate state, including one stopped by its first error, preserves
its exclusive-loan identity, disjoint frame, and preflighted collection bounds. -/
theorem steps_preserve (limits : Limits) (index item : Effect Int)
    (pre : List Nat) (machine : Machine)
    (safe : CollectionSafe limits machine.world) :
    let reached := pre.foldl (fun m opcode => step limits index item opcode m) machine
    CollectionSafe limits reached.world ∧ reached.world.frame = machine.world.frame ∧
      reached.world.loan = machine.world.loan := by
  induction pre generalizing machine with
  | nil => exact ⟨safe, rfl, rfl⟩
  | cons opcode rest ih =>
    simp only [List.foldl_cons]
    have first := step_frame_safe limits index item opcode machine safe
    have tail := ih (step limits index item opcode machine) first.1
    exact ⟨tail.1, tail.2.1.trans first.2.1, tail.2.2.trans first.2.2⟩

private theorem short_prefixes (op : Nat) (pre rest : List Nat)
    (h : [1, 3, op] = pre ++ rest) :
    pre = [] ∨ pre = [1] ∨ pre = [1, 3] ∨ pre = [1, 3, op] := by
  have lengthBound : pre.length ≤ 3 := by
    have hl := congrArg List.length h
    simp only [List.length_append] at hl
    simp at hl
    omega
  cases pre with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp_all
    | cons b ys =>
      cases ys with
      | nil => simp_all
      | cons c zs =>
        cases zs with
        | nil => simp_all
        | cons d more => simp at lengthBound

private theorem set_prefixes (pre rest : List Nat)
    (h : [1, 2, 3, 5] = pre ++ rest) :
    pre = [] ∨ pre = [1] ∨ pre = [1, 2] ∨
      pre = [1, 2, 3] ∨ pre = [1, 2, 3, 5] := by
  have lengthBound : pre.length ≤ 4 := by
    have hl := congrArg List.length h
    simp only [List.length_append] at hl
    simp at hl
    omega
  cases pre with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp_all
    | cons b ys =>
      cases ys with
      | nil => simp_all
      | cons c zs =>
        cases zs with
        | nil => simp_all
        | cons d ws =>
          cases ws with
          | nil => simp_all
          | cons e more => simp at lengthBound

private theorem short_next (op : Nat) (pre rest : List Nat)
    (h : [1, 3, op] = pre ++ rest) :
    (pre = [] ∧ rest = [1, 3, op]) ∨
    (pre = [1] ∧ rest = [3, op]) ∨
    (pre = [1, 3] ∧ rest = [op]) ∨
    (pre = [1, 3, op] ∧ rest = []) := by
  rcases short_prefixes op pre rest h with hp | hp | hp | hp <;> subst pre <;>
    simp_all

private theorem set_next (pre rest : List Nat)
    (h : [1, 2, 3, 5] = pre ++ rest) :
    (pre = [] ∧ rest = [1, 2, 3, 5]) ∨
    (pre = [1] ∧ rest = [2, 3, 5]) ∨
    (pre = [1, 2] ∧ rest = [3, 5]) ∨
    (pre = [1, 2, 3] ∧ rest = [5]) ∨
    (pre = [1, 2, 3, 5] ∧ rest = []) := by
  rcases set_prefixes pre rest h with hp | hp | hp | hp | hp <;> subst pre <;>
    simp_all

private theorem step2_initializes_index (limits : Limits) (index item : Effect Int)
    (machine : Machine) (value : Int)
    (ok : (step limits index item 2 machine).result = .ok value) :
    (step limits index item 2 machine).registers.index.isSome = true := by
  cases h : machine.result with
  | error err => simp [step, h] at ok
  | ok previous =>
    cases he : index machine.world.aux with
    | mk outcome aux =>
      cases outcome <;> simp [step, h, eval, he, advance, success, failure] at *

private theorem step3_initializes_item (limits : Limits) (index item : Effect Int)
    (machine : Machine) (value : Int)
    (ok : (step limits index item 3 machine).result = .ok value) :
    (step limits index item 3 machine).registers.item.isSome = true := by
  cases h : machine.result with
  | error err => simp [step, h] at ok
  | ok previous =>
    cases he : item machine.world.aux with
    | mk outcome aux =>
      cases outcome <;> simp [step, h, eval, he, advance, success, failure] at *

private theorem step3_keeps_index (limits : Limits) (index item : Effect Int)
    (machine : Machine) :
    (step limits index item 3 machine).registers.index = machine.registers.index := by
  cases h : machine.result with
  | error err => simp [step, h]
  | ok previous =>
    cases he : item machine.world.aux with
    | mk outcome aux =>
      cases outcome <;> simp [step, h, eval, he, advance, success, failure]

private theorem step3_success_preceded (limits : Limits) (index item : Effect Int)
    (machine : Machine) (value : Int)
    (ok : (step limits index item 3 machine).result = .ok value) :
    ∃ previous, machine.result = .ok previous := by
  cases h : machine.result with
  | ok previous => exact ⟨previous, rfl⟩
  | error err => simp [step, h] at ok

private theorem next_trace (limits : Limits) (index item : Effect Int)
    (opcode : Nat) (machine : Machine) (value : Int)
    (ok : machine.result = .ok value) :
    (step limits index item opcode machine).trace = machine.trace ++ [opcode] := by
  simp only [step, ok]
  split <;> simp [advance]
  all_goals split <;> simp

/-- Operand readiness excludes the VM's synthetic missing-register failures:
a live host opcode dispatches to the actual primitive with its saved values.
Primitive or expression effects may themselves report the same error variant;
this statement concerns the dispatch path, not the spelling of an error. -/
theorem ready_host_dispatch (limits : Limits) (index item : Effect Int)
    (opcode : Nat) (machine : Machine) (result : Int)
    (live : machine.result = .ok result) (ready : Ready opcode machine) :
    (opcode = 4 → ∃ value, machine.registers.item = some value ∧
      step limits index item opcode machine =
        advance machine opcode (appendPrimitive limits machine.world value)
          machine.registers) ∧
    (opcode = 5 → ∃ position value,
      machine.registers.index = some position ∧ machine.registers.item = some value ∧
      step limits index item opcode machine =
        advance machine opcode (setPrimitive limits machine.world position value)
          machine.registers) ∧
    (opcode = 6 → ∃ value, machine.registers.item = some value ∧
      step limits index item opcode machine =
        advance machine opcode (pushPrimitive limits machine.world value)
          machine.registers) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hop
    subst opcode
    cases hv : machine.registers.item with
    | none => simp [Ready, hv] at ready
    | some value => exact ⟨value, rfl, by simp [step, live, hv]⟩
  · intro hop
    subst opcode
    cases hi : machine.registers.index with
    | none => simp [Ready, hi] at ready
    | some position =>
      cases hv : machine.registers.item with
      | none => simp [Ready, hv] at ready
      | some value => exact ⟨position, value, rfl, rfl, by simp [step, live, hi, hv]⟩
  · intro hop
    subst opcode
    cases hv : machine.registers.item with
    | none => simp [Ready, hv] at ready
    | some value => exact ⟨value, rfl, by simp [step, live, hv]⟩

/-- The suffix boundary is either terminal or has an operand-ready next opcode.
In particular, an unfailing host call cannot take either missing-register
fallback branch. This is a property of *each* prefix, not merely the final run. -/
def PrefixProgress (limits : Limits) (index item : Effect Int)
    (pre rest : List Nat) (world : World) : Prop :=
  let reached := pre.foldl (fun m opcode => step limits index item opcode m) { world := world }
  (∀ err : Error, reached.result = .error err →
    rest.foldl (fun m opcode => step limits index item opcode m) reached = reached) ∧
  (rest = [] ∨ ∃ next tail, rest = next :: tail ∧
    next ∈ [1, 2, 3, 4, 5, 6] ∧
    (∀ result : Int, reached.result = .ok result →
      Ready next reached ∧
      (step limits index item next reached).trace = reached.trace ++ [next]))

private theorem short_progress (op : Nat) (host : op = 4 ∨ op = 6)
    (limits : Limits) (index item : Effect Int) (world : World)
    (pre rest : List Nat) (h : [1, 3, op] = pre ++ rest) :
    PrefixProgress limits index item pre rest world := by
  dsimp [PrefixProgress]
  constructor
  · intro err failed
    exact steps_error_absorbs limits index item rest _ err failed
  · rcases short_next op pre rest h with ⟨hp, hr⟩ | ⟨hp, hr⟩ |
      ⟨hp, hr⟩ | ⟨hp, hr⟩
    · subst pre
      subst rest
      right
      refine ⟨1, [3, op], rfl, by simp, ?_⟩
      intro value ok
      exact ⟨trivial, next_trace limits index item 1 _ value ok⟩
    · subst pre
      subst rest
      right
      refine ⟨3, [op], rfl, by simp, ?_⟩
      intro value ok
      exact ⟨trivial, next_trace limits index item 3 _ value ok⟩
    · subst pre
      subst rest
      right
      refine ⟨op, [], rfl, ?_, ?_⟩
      · rcases host with rfl | rfl <;> simp
      · intro value ok
        constructor
        · have ready := step3_initializes_item limits index item
            (step limits index item 1 { world := world }) value
            (by simpa only [List.foldl_cons, List.foldl_nil] using ok)
          rcases host with rfl | rfl <;>
            simpa only [List.foldl_cons, List.foldl_nil, Ready] using ready
        · exact next_trace limits index item op _ value ok
    · subst pre
      subst rest
      exact Or.inl rfl

private theorem set_progress (limits : Limits) (index item : Effect Int)
    (world : World) (pre rest : List Nat)
    (h : [1, 2, 3, 5] = pre ++ rest) :
    PrefixProgress limits index item pre rest world := by
  dsimp [PrefixProgress]
  constructor
  · intro err failed
    exact steps_error_absorbs limits index item rest _ err failed
  · rcases set_next pre rest h with ⟨hp, hr⟩ | ⟨hp, hr⟩ |
      ⟨hp, hr⟩ | ⟨hp, hr⟩ | ⟨hp, hr⟩
    · subst pre
      subst rest
      right
      refine ⟨1, [2, 3, 5], rfl, by simp, ?_⟩
      intro value ok
      exact ⟨trivial, next_trace limits index item 1 _ value ok⟩
    · subst pre
      subst rest
      right
      refine ⟨2, [3, 5], rfl, by simp, ?_⟩
      intro value ok
      exact ⟨trivial, next_trace limits index item 2 _ value ok⟩
    · subst pre
      subst rest
      right
      refine ⟨3, [5], rfl, by simp, ?_⟩
      intro value ok
      exact ⟨trivial, next_trace limits index item 3 _ value ok⟩
    · subst pre
      subst rest
      right
      refine ⟨5, [], rfl, by simp, ?_⟩
      intro value ok
      constructor
      · let m1 : Machine := step limits index item 1 { world := world }
        let m2 : Machine := step limits index item 2 m1
        have h3 : (step limits index item 3 m2).result = .ok value := by
          simpa only [List.foldl_cons, List.foldl_nil] using ok
        obtain ⟨before, h2⟩ := step3_success_preceded limits index item m2 value h3
        change Ready 5 (step limits index item 3 m2)
        change (step limits index item 3 m2).registers.index.isSome = true ∧
          (step limits index item 3 m2).registers.item.isSome = true
        constructor
        · rw [step3_keeps_index]
          exact step2_initializes_index limits index item m1 before h2
        · exact step3_initializes_item limits index item m2 value h3
      · exact next_trace limits index item 5 _ value ok
    · subst pre
      subst rest
      exact Or.inl rfl

/-- Prefix preservation and progress for the existing `step` interpreter.
The roots are `append_safe`/`set_safe`/`push_safe` and their frame lemmas,
register-initialization lemmas for opcodes 2 and 3, and the explicit `valid`
schedule. Effects are arbitrary functions on `Aux`; the exclusive token and
`CollectionSafe` are premises. Every split `steps = pre ++ rest` is covered,
including partial runs stopped by a first error. On a live host opcode,
`ready_host_dispatch` excludes the VM's missing-register fallback. This does
not prove actual Rust borrowing, source extraction, host-code correspondence,
or absence of primitive/effect errors. -/
theorem valid_steps (op : Nat) (steps : List Nat) (h : valid op steps = true)
    (limits : Limits) (index item : Effect Int) (world : World)
    (initial : CollectionSafe limits world) (pre rest : List Nat)
    (boundary : steps = pre ++ rest) :
    let reached := pre.foldl (fun m opcode => step limits index item opcode m) { world := world }
    CollectionSafe limits reached.world ∧ reached.world.frame = world.frame ∧
      reached.world.loan = world.loan ∧
      PrefixProgress limits index item pre rest world := by
  have invariant := steps_preserve limits index item pre { world := world } initial
  dsimp at invariant ⊢
  refine ⟨invariant.1, invariant.2.1, invariant.2.2, ?_⟩
  match op with
  | 4 =>
    have hs : steps = [1, 3, 4] := by simpa [valid] using h
    exact short_progress 4 (Or.inl rfl) limits index item world pre rest
      (by simpa only [hs] using boundary)
  | 5 =>
    have hs : steps = [1, 2, 3, 5] := by simpa [valid] using h
    exact set_progress limits index item world pre rest (by simpa only [hs] using boundary)
  | 6 =>
    have hs : steps = [1, 3, 6] := by simpa [valid] using h
    exact short_progress 6 (Or.inr rfl) limits index item world pre rest
      (by simpa only [hs] using boundary)
  | other =>
    simp only [valid] at h
    split at h <;> simp_all
    · exact short_progress 4 (Or.inl rfl) limits index item world pre rest
        (by simp_all)
    · exact set_progress limits index item world pre rest (by simp_all)
    · exact short_progress 6 (Or.inr rfl) limits index item world pre rest
        (by simp_all)

end Ral.ProofNative
