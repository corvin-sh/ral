namespace Ral.ProofNative.Source

/-- Observable accesses retain the premises of the certified instruction. A
read may coexist with shared loans; moves and writes require complete freedom. -/
inductive LoanAccess where
  | read (c : LoanContext) (s : LoanState) (p : Path)
      (path : validPath p) (alive : live s p)
      (compatible : allowedAcquire c.held false p)
  | consume (c : LoanContext) (s : LoanState) (p : Path)
      (path : validPath p) (alive : live s p) (free : noLoan c.held p)
  | write (c : LoanContext) (s : LoanState) (p : Path)
      (path : validPath p) (alive : live s p) (free : noLoan c.held p)
  | reset (c : LoanContext) (s : LoanState) (r : String)
      (nonempty : r ≠ "") (free : noLoan c.held [r])

/-- A continuing selected arm contributes all of its moves to the joined
abstract state. Exiting arms contribute no continuing state. -/
theorem loan_join_contains (initial : LoanState) (results : List (Option LoanState))
    (selected : LoanState) (hs : some selected ∈ results) :
    ∃ merged, join initial results = some merged ∧
      ∀ p ∈ selected.moved, p ∈ merged.moved := by
  have hany : results.any Option.isSome = true := by
    induction results with
    | nil => simp at hs
    | cons x xs ih =>
      simp only [List.mem_cons] at hs
      rcases hs with hx | hx
      · subst x
        simp
      · simp [ih hx]
  refine ⟨{ initial with moved :=
    (results.flatMap (fun x => x.toList.flatMap LoanState.moved)).eraseDups },
    by simp [join, hany], ?_⟩
  intro p hp
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  exact ⟨some selected, hs, by simp [hp]⟩

/-- On a loop back edge, an outer-root move must already have been present at
entry; hence no new overlap of such a move with an entry-live access appears. -/
theorem loan_loop_outer_live (entry after : LoanState)
    (edge : safeEdge entry after) (p : Path) (alive : live entry p) :
    ∀ q ∈ after.moved,
      (root q ∈ entry.locals ∨ root q ∉ after.locals) → ¬ overlaps p q := by
  intro q hq houter
  exact alive q (edge q hq houter)

/-- `earlyExit` is an exit from a selected arm despite a *continuing* join.
It must not enter the remaining sequence. Loop jumps repeat or end the
bounded-loop abstraction; returns escape even though `LoanRun.loop` admits a
continuing zero-iteration path. -/
inductive LoanExitKind where
  | returned
  | jumped
  deriving DecidableEq

inductive LoanMachine : Option LoanState → Type where
  | run {f : Flow} {c : LoanContext} {s : LoanState} {out : Option LoanState}
      (certificate : LoanRun f c s out) : LoanMachine out
  | done (s : LoanState) : LoanMachine (some s)
  | exit (kind : LoanExitKind) : LoanMachine none
  | earlyExit {out : Option LoanState} (kind : LoanExitKind) : LoanMachine out
  | thenRun {c : LoanContext} {next : LoanState} {out : Option LoanState}
      (first : LoanMachine (some next))
      (tail : LoanRun (.seq rest) c next out) : LoanMachine out
  | held {out : Option LoanState} (body : LoanMachine out) : LoanMachine out
  | scoped {result : Option LoanState} (names : List String)
      (body : LoanMachine result) :
      LoanMachine (result.map (fun x => dropLocals x names))
  | selected {result : Option LoanState} (body : LoanMachine result)
      (joined : Option LoanState) : LoanMachine joined
  | iterating {result : Option LoanState} (entry : LoanState)
      (cert : LoanRun body c entry result)
      (edge : ∀ after, result = some after → safeEdge entry after)
      (current : LoanMachine result) : LoanMachine (some entry)

/-- One step emits at most one actual access. Structural steps emit `none`.
The selected arm is nondeterministic; its *own* exit is not converted into
continuation by a join. The join widens only a continuing arm (see
`loan_join_contains`). A loop takes
any finite number of iterations; its back edge forgets iteration-local state
only after `safeEdge` has been certified by `LoanRun.loop`. -/
inductive LoanStep : LoanMachine out → Option LoanAccess → LoanMachine out → Prop where
  | read (hp : validPath p) (hl : live s p)
      (hf : allowedAcquire c.held false p) :
      LoanStep (.run (LoanRun.read hp hl hf))
        (some (.read c s p hp hl hf)) (.done s)
  | consume (hp : validPath p) (hl : live s p) (hf : noLoan c.held p) :
      LoanStep (.run (LoanRun.consume hp hl hf))
        (some (.consume c s p hp hl hf)) (.done { s with moved := p :: s.moved })
  | write (hp : validPath p) (hl : live s p) (hf : noLoan c.held p) :
      LoanStep (.run (LoanRun.write hp hl hf))
        (some (.write c s p hp hl hf)) (.done s)
  | reset (hr : r ≠ "") (hf : noLoan c.held [r]) :
      LoanStep (.run (LoanRun.reset hr hf))
        (some (.reset c s r hr hf)) (.done (removeRoot s r))
  | enterHold (c : LoanContext) (hp : validPath p) (hl : live s p)
      (hc : allowedAcquire c.held exclusive p)
      (hb : LoanRun body { c with held := { exclusive, path := p } :: c.held } s result) :
      LoanStep (.run (LoanRun.hold hp hl hc hb)) none (.held (.run hb))
  | emptySeq : LoanStep (.run (LoanRun.seq (SeriesShape.nil (s := s)) hs hf))
      none (.done s)
  | lastSeq (hstep : LoanRun step c s none)
      (hs : ∀ entry ∈ [(step, s, none)], LoanRun entry.1 c entry.2.1 entry.2.2)
      (hf : [(step, s, none)].map Prod.fst = steps) :
      LoanStep (.run (LoanRun.seq (SeriesShape.terminated (step := step) (s := s)) hs hf))
        none (.run hstep)
  | moreSeq (shape : SeriesShape next rest out)
      (hs : ∀ entry ∈ (step, s, some next) :: rest,
        LoanRun entry.1 c entry.2.1 entry.2.2)
      (hf : ((step, s, some next) :: rest).map Prod.fst = steps)
      (head : LoanRun step c s (some next))
      (tail : ∀ entry ∈ rest, LoanRun entry.1 c entry.2.1 entry.2.2) :
      LoanStep (.run (LoanRun.seq (SeriesShape.cons shape) hs hf)) none
        (.thenRun (.run head) (.seq shape tail rfl))
  | choose (hn : arms ≠ []) (hl : arms.length = results.length)
      (hs : ∀ entry ∈ arms.zip results, LoanRun entry.1 c s entry.2)
      (hentry : (arm, result) ∈ arms.zip results)
      (h : LoanRun arm c s result) :
      LoanStep (.run (LoanRun.choice hn hl hs)) none
        (.selected (.run h) (join s results))
  | enterScope (s : LoanState) (hf : ∀ n ∈ names, n ≠ "" ∧ n ∉ s.locals)
      (hd : names.Nodup)
      (hb : LoanRun body c { s with locals := names ++ s.locals } result) :
      LoanStep (.run (LoanRun.scoped hf hd hb)) none (.scoped names (.run hb))
  | zeroLoop (c : LoanContext) (hb : LoanRun body { c with loopEntry := some s } s result)
      (he : ∀ after, result = some after → safeEdge s after) :
      LoanStep (.run (LoanRun.loop hb he)) none (.done s)
  | enterLoop (c : LoanContext) (hb : LoanRun body { c with loopEntry := some s } s result)
      (he : ∀ after, result = some after → safeEdge s after) :
      LoanStep (.run (LoanRun.loop hb he)) none (.iterating s hb he (.run hb))
  | stop : LoanStep (.run (LoanRun.stop (c := c) (s := s))) none (.exit .returned)
  | jump (c : LoanContext) (he : c.loopEntry = some entry) (hs : safeEdge entry s) :
      LoanStep (.run (LoanRun.jump he hs)) none (.exit .jumped)
  | underThen (h : LoanStep current event next) :
      LoanStep (.thenRun current tail) event (.thenRun next tail)
  | thenContinue : LoanStep (.thenRun (.done next) tail) none (.run tail)
  | thenExit : LoanStep (.thenRun (LoanMachine.earlyExit (out := some next) kind) tail)
      none (.earlyExit kind)
  | underHold (h : LoanStep current event next) :
      LoanStep (.held current) event (.held next)
  | holdContinue : LoanStep (.held (.done s)) none (.done s)
  | holdExit : LoanStep (.held (LoanMachine.exit kind)) none (.exit kind)
  | holdEarly : LoanStep (.held (LoanMachine.earlyExit (out := out) kind))
      none (.earlyExit kind)
  | underScope (h : LoanStep current event next) :
      LoanStep (.scoped names current) event (.scoped names next)
  | scopeContinue : LoanStep (.scoped names (.done s)) none
      (.done (dropLocals s names))
  | scopeExit : LoanStep (.scoped names (LoanMachine.exit kind)) none (.exit kind)
  | scopeEarly : LoanStep (.scoped names (LoanMachine.earlyExit (out := result) kind))
      none (.earlyExit kind)
  | underChoice (h : LoanStep current event next) :
      LoanStep (.selected current joined) event (.selected next joined)
  | choiceContinue : LoanStep (.selected (.done s) joined) none
      (match joined with | some t => .done t | none => .exit .returned)
  | choiceExit : LoanStep (.selected (LoanMachine.exit kind) joined) none
      (match joined with | some _ => .earlyExit kind | none => .exit kind)
  | choiceEarly : LoanStep (.selected (LoanMachine.earlyExit (out := result) kind) joined)
      none (.earlyExit kind)
  | underLoop (h : LoanStep current event next) :
      LoanStep (.iterating entry cert edge current) event
        (.iterating entry cert edge next)
  | loopContinue (cert : LoanRun body c entry (some s))
      (edge : ∀ after, some s = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge (.done s)) none (.done entry)
  | loopRepeat (cert : LoanRun body c entry (some s))
      (edge : ∀ after, some s = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge (.done s))
        none (.iterating entry cert edge (.run cert))
  | loopExit (cert : LoanRun body c entry none)
      (edge : ∀ after, none = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge (.exit .jumped)) none (.done entry)
  | loopJump (cert : LoanRun body c entry none)
      (edge : ∀ after, none = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge (.exit .jumped))
        none (.iterating entry cert edge (.run cert))
  | loopReturn (cert : LoanRun body c entry none)
      (edge : ∀ after, none = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge (.exit .returned))
        none (.earlyExit .returned)
  | loopEarlyJump (cert : LoanRun body c entry result)
      (edge : ∀ after, result = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge
        (LoanMachine.earlyExit (out := result) .jumped)) none (.done entry)
  | loopEarlyReturn (cert : LoanRun body c entry result)
      (edge : ∀ after, result = some after → safeEdge entry after) :
      LoanStep (.iterating entry cert edge
        (LoanMachine.earlyExit (out := result) .returned))
        none (.earlyExit .returned)

/-- A typed continuation is terminal only after normal continuation or an
explicit exit; the latter remains distinct at branch and sequence boundaries. -/
inductive LoanFinal : LoanMachine out → Prop where
  | done (s : LoanState) : LoanFinal (.done s)
  | exit (kind : LoanExitKind) : LoanFinal (LoanMachine.exit kind)
  | early {out : Option LoanState} (kind : LoanExitKind) :
      LoanFinal (LoanMachine.earlyExit (out := out) kind)

theorem loan_progress {out : Option LoanState} (m : LoanMachine out) :
    LoanFinal m ∨ ∃ event next, LoanStep m event next := by
  induction m with
  | run certificate =>
    right
    cases certificate with
    | read hp hl hf => exact ⟨_, _, .read hp hl hf⟩
    | consume hp hl hf => exact ⟨_, _, .consume hp hl hf⟩
    | write hp hl hf => exact ⟨_, _, .write hp hl hf⟩
    | reset hr hf => exact ⟨_, _, .reset hr hf⟩
    | hold hp hl hc hb => exact ⟨_, _, .enterHold _ hp hl hc hb⟩
    | seq shape hs hf =>
      cases shape with
      | nil => exact ⟨_, _, .emptySeq (hs := hs) (hf := hf)⟩
      | terminated =>
        rename_i c₀ s₀ steps₀ first
        have head := hs (first, s₀, none) (by simp)
        exact ⟨_, _, .lastSeq head hs hf⟩
      | cons shape =>
        rename_i c₀ s₀ out₀ steps₀ nextState suffix first
        have head := hs (first, s₀, some nextState) (by simp)
        have tail : ∀ item ∈ suffix, LoanRun item.1 c₀ item.2.1 item.2.2 := by
          intro item he
          exact hs item (by simp [he])
        exact ⟨_, _, .moreSeq shape hs hf head tail⟩
    | choice hn hl hs =>
      rename_i c₀ s₀ arms results
      obtain ⟨arm, result, he⟩ : ∃ arm result, (arm, result) ∈ arms.zip results := by
        cases arms with
        | nil => exact False.elim (hn rfl)
        | cons a rest =>
          cases results with
          | nil => simp at hl
          | cons r rs => exact ⟨a, r, by simp⟩
      exact ⟨_, _, .choose hn hl hs he (hs _ he)⟩
    | «scoped» hf hd hb => exact ⟨_, _, .enterScope _ hf hd hb⟩
    | loop hb he => exact ⟨_, _, .zeroLoop _ hb he⟩
    | stop => exact ⟨_, _, .stop⟩
    | jump he hs => exact ⟨_, _, .jump _ he hs⟩
  | done s => exact .inl (.done s)
  | exit kind => exact .inl (.exit kind)
  | earlyExit kind => exact .inl (.early kind)
  | thenRun first tail ih =>
    rcases ih with final | ⟨event, next, step⟩
    · cases final with
      | done _ => exact .inr ⟨_, _, .thenContinue⟩
      | early kind => exact .inr ⟨none, LoanMachine.earlyExit kind, .thenExit⟩
    · exact .inr ⟨_, _, .underThen step⟩
  | held body ih =>
    rcases ih with final | ⟨event, next, step⟩
    · cases final with
      | done _ => exact .inr ⟨_, _, .holdContinue⟩
      | exit kind => exact .inr ⟨_, _, .holdExit⟩
      | early kind => exact .inr ⟨_, _, .holdEarly⟩
    · exact .inr ⟨_, _, .underHold step⟩
  | «scoped» names body ih =>
    rcases ih with final | ⟨event, next, step⟩
    · cases final with
      | done _ => exact .inr ⟨_, _, .scopeContinue⟩
      | exit kind => exact .inr ⟨_, _, .scopeExit⟩
      | early kind => exact .inr ⟨_, _, .scopeEarly⟩
    · exact .inr ⟨_, _, .underScope step⟩
  | selected body joined ih =>
    rcases ih with final | ⟨event, next, step⟩
    · cases final with
      | done _ => exact .inr ⟨_, _, .choiceContinue⟩
      | exit kind => exact .inr ⟨_, _, .choiceExit⟩
      | early kind => exact .inr ⟨_, _, .choiceEarly⟩
    · exact .inr ⟨_, _, .underChoice step⟩
  | iterating entry cert edge body ih =>
    rcases ih with final | ⟨event, next, step⟩
    · cases final with
      | done _ => exact .inr ⟨_, _, .loopContinue cert edge⟩
      | exit kind =>
        cases kind with
        | returned => exact .inr ⟨_, _, .loopReturn cert edge⟩
        | jumped => exact .inr ⟨_, _, .loopExit cert edge⟩
      | early kind =>
        cases kind with
        | returned => exact .inr ⟨_, _, .loopEarlyReturn cert edge⟩
        | jumped => exact .inr ⟨_, _, .loopEarlyJump cert edge⟩
    · exact .inr ⟨_, _, .underLoop step⟩

/-- Finite small-step executions preserve the expected ownership state in the
type index, including join-widened states and loop entry states. -/
inductive LoanSteps : LoanMachine out → List (Option LoanAccess) →
    LoanMachine out → Prop where
  | refl : LoanSteps m [] m
  | cons (first : LoanStep m event next) (rest : LoanSteps next events last) :
      LoanSteps m (event :: events) last

/-- Every observable read is live and excludes an overlapping exclusive loan;
every move and write is live and excludes *all* overlapping loans. Reset is
an unheld reinitialization and deliberately does not require the old value live. -/
def LoanAccess.Safe : LoanAccess → Prop
  | .read c s p _ _ _ =>
      live s p ∧ ∀ l ∈ c.held, overlaps p l.path → l.exclusive = false
  | .consume c s p _ _ _ =>
      live s p ∧ noLoan c.held p
  | .write c s p _ _ _ =>
      live s p ∧ noLoan c.held p
  | .reset c _ r _ _ => noLoan c.held [r]

theorem loan_access_safe (a : LoanAccess) : a.Safe := by
  cases a with
  | read c s p hp hl hc =>
    constructor
    · exact hl
    · intro l he ho
      rcases hc l he with hd | shared
      · exact False.elim (hd ho)
      · cases hx : l.exclusive <;> simp_all
  | consume c s p hp hl hf => exact ⟨hl, hf⟩
  | write c s p hp hl hf => exact ⟨hl, hf⟩
  | reset c s r hr hf => exact hf

/-- Subject reduction for finite traces: every emitted action retains its
live-path and held-loan premises, even across nested continuation frames.
`LoanSteps` itself indexes both endpoints by the *same* abstract ownership
result; an exit is a separate constructor from a continuing `done` state. -/
theorem loan_steps_preservation {out : Option LoanState}
    {start last : LoanMachine out} {events : List (Option LoanAccess)}
    (h : LoanSteps start events last) (a : LoanAccess)
    (ha : some a ∈ events) : a.Safe := by
  induction h with
  | refl => simp at ha
  | cons first rest ih =>
    simp only [List.mem_cons] at ha
    rcases ha with here | later
    · cases here
      exact loan_access_safe a
    · exact ih later


/-- A certified function starts in the empty ownership context, never reaches
an error state, and at every finite prefix either has explicitly exited or
can take another step. An ordinary continuing final state is impossible because
`Owned` has result `none`. The per-event theorem above applies to its traces. -/
theorem owned_safe (f : Flow) (h : Owned f) :
    ∀ events (m : LoanMachine none), LoanSteps (.run h) events m →
      ((∃ kind, m = .exit kind ∨ m = .earlyExit kind) ∨
        ∃ event next, LoanStep m event next) ∧
      (∀ a, some a ∈ events → a.Safe) := by
  intro events m trace
  constructor
  · rcases loan_progress m with terminal | step
    · cases terminal with
      | exit kind => exact .inl ⟨kind, .inl rfl⟩
      | early kind => exact .inl ⟨kind, .inr rfl⟩
    · exact .inr step
  · intro a ha
    exact loan_steps_preservation trace a ha

end Ral.ProofNative.Source
