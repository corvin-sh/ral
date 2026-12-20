namespace Ral.ProofNative.Source

private abbrev Path := List String

private def overlaps (a b : Path) : Prop :=
  (a.isPrefixOf b || b.isPrefixOf a) = true

private instance (a b : Path) : Decidable (overlaps a b) :=
  inferInstanceAs (Decidable ((a.isPrefixOf b || b.isPrefixOf a) = true))

private structure Loan where
  exclusive : Bool
  path : Path
  deriving DecidableEq

private structure LoanState where
  /-- Roots declared inside the current lexical scopes. Initial roots are parameters. -/
  locals : List String := []
  /-- A whole-root move is the singleton path; fields retain their full path. -/
  moved : List Path := []
  deriving DecidableEq

private structure LoanContext where
  held : List Loan := []
  /-- The snapshot at the innermost bounded loop entrance. -/
  loopEntry : Option LoanState := none

private def root (p : Path) : String := p.headD ""

private def validPath (p : Path) : Prop := p ≠ [] ∧ p.all (· != "") = true

private instance (p : Path) : Decidable (validPath p) :=
  inferInstanceAs (Decidable (p ≠ [] ∧ p.all (· != "") = true))

private def live (s : LoanState) (p : Path) : Prop :=
  ∀ q ∈ s.moved, ¬ overlaps p q

private instance (s : LoanState) (p : Path) : Decidable (live s p) :=
  inferInstanceAs (Decidable (∀ q ∈ s.moved, ¬ overlaps p q))

private def allowedAcquire (held : List Loan) (exclusive : Bool) (p : Path) : Prop :=
  ∀ l ∈ held, ¬ overlaps p l.path ∨ (!exclusive && !l.exclusive) = true

private instance (held : List Loan) (exclusive : Bool) (p : Path) :
    Decidable (allowedAcquire held exclusive p) :=
  inferInstanceAs (Decidable (∀ l ∈ held, ¬ overlaps p l.path ∨ (!exclusive && !l.exclusive) = true))

private def noLoan (held : List Loan) (p : Path) : Prop :=
  ∀ l ∈ held, ¬ overlaps p l.path

private instance (held : List Loan) (p : Path) : Decidable (noLoan held p) :=
  inferInstanceAs (Decidable (∀ l ∈ held, ¬ overlaps p l.path))

private def removeRoot (s : LoanState) (r : String) : LoanState :=
  { s with moved := s.moved.filter (fun p => root p != r) }

private def dropLocals (s : LoanState) (names : List String) : LoanState :=
  { locals := s.locals.filter (fun n => !names.contains n),
    moved := s.moved.filter (fun p => !names.contains (root p)) }

/-- An iteration cannot introduce a move to an outer root that was not moved
at loop entry. This includes jumps and ordinary back edges. -/
private def safeEdge (entry after : LoanState) : Prop :=
  ∀ p ∈ after.moved, (root p ∈ entry.locals ∨ root p ∉ after.locals) → p ∈ entry.moved

private instance (entry after : LoanState) : Decidable (safeEdge entry after) :=
  inferInstanceAs (Decidable
    (∀ p ∈ after.moved, (root p ∈ entry.locals ∨ root p ∉ after.locals) → p ∈ entry.moved))

private def join (initial : LoanState) (outcomes : List (Option LoanState)) : Option LoanState :=
  if outcomes.any Option.isSome then
    some { initial with moved := (outcomes.flatMap (fun x => x.toList.flatMap LoanState.moved)).eraseDups }
  else none

/-- The order and reachability constraints for a sequential execution. -/
private inductive SeriesShape : LoanState → List (Flow × LoanState × Option LoanState) →
    Option LoanState → Prop where
  | nil : SeriesShape s [] (some s)
  | terminated : SeriesShape s [(step, s, none)] none
  | cons (htail : SeriesShape next rest out) :
      SeriesShape s ((step, s, some next) :: rest) out

/-- A proof-indexed big-step semantics: the output is absent on a return or
jump. The loop entry is threaded through nested branches and scopes. -/
inductive LoanRun : Flow → LoanContext → LoanState → Option LoanState → Prop where
  | read (hpath : validPath p) (hlive : live s p)
      (hfree : allowedAcquire c.held false p)
      : LoanRun (.read p) c s (some s)
  | consume (hpath : validPath p) (hlive : live s p)
      (hfree : noLoan c.held p)
      : LoanRun (.consume p) c s (some { s with moved := p :: s.moved })
  | write (hpath : validPath p) (hlive : live s p)
      (hfree : noLoan c.held p)
      : LoanRun (.write p) c s (some s)
  | reset (hroot : r ≠ "") (hfree : noLoan c.held [r])
      : LoanRun (.reset r) c s (some (removeRoot s r))
  | hold (hpath : validPath p) (hlive : live s p)
      (hcompatible : allowedAcquire c.held exclusive p)
      (hbody : LoanRun body { c with held := { exclusive, path := p } :: c.held } s result)
      : LoanRun (.hold exclusive p body) c s result
  | seq (hshape : SeriesShape s transitions result)
      (hsteps : ∀ entry ∈ transitions, LoanRun entry.1 c entry.2.1 entry.2.2)
      (hflows : transitions.map Prod.fst = steps)
      : LoanRun (.seq steps) c s result
  | choice (hne : arms ≠ []) (hlength : arms.length = results.length)
      (harms : ∀ entry ∈ arms.zip results, LoanRun entry.1 c s entry.2)
      : LoanRun (.choice arms) c s (join s results)
  | scoped (hfresh : ∀ n ∈ names, n ≠ "" ∧ n ∉ s.locals)
      (hnodup : names.Nodup)
      (hbody : LoanRun body c { s with locals := names ++ s.locals } result)
      : LoanRun (.scoped names body) c s (result.map (fun x => dropLocals x names))
  | loop (hbody : LoanRun body { c with loopEntry := some s } s result)
      (hedge : ∀ after, result = some after → safeEdge s after)
      : LoanRun (.loop body) c s (some s)
  | stop : LoanRun .stop c s none
  | jump (hentry : c.loopEntry = some entry) (hedge : safeEdge entry s)
      : LoanRun .jump c s none

/-- Only fully returning bodies are admissible as complete functions. A loop
always has a continuing path (zero iterations), even when its body returns. -/
def Owned (f : Flow) : Prop := LoanRun f {} {} none

private def fail {α : Type} (msg : String) : Except String α := .error msg

private def require (p : Prop) [Decidable p] (msg : String) : Except String { _x : Unit // p } :=
  if h : p then .ok ⟨(), h⟩ else .error msg

private def checkPath (p : Path) : Except String { _x : Unit // validPath p } :=
  require (validPath p) "empty ownership path"

private def checkLive (s : LoanState) (p : Path) : Except String { _x : Unit // live s p } :=
  require (live s p) "use after move or overlapping field move"

private def checkAcquire (c : LoanContext) (exclusive : Bool) (p : Path) :
    Except String { _x : Unit // allowedAcquire c.held exclusive p } :=
  require (allowedAcquire c.held exclusive p) "overlapping exclusive loan"

private def checkFree (c : LoanContext) (p : Path) : Except String { _x : Unit // noLoan c.held p } :=
  require (noLoan c.held p) "cannot move a held path"

private def checkWrite (c : LoanContext) (p : Path) : Except String { _x : Unit // noLoan c.held p } :=
  require (noLoan c.held p) "cannot write a held path"

private def checkEdge (entry after : LoanState) : Except String { _x : Unit // safeEdge entry after } :=
  require (safeEdge entry after) "bounded loop consumes an outer path"

private def check (fuel : Nat) (f : Flow) (c : LoanContext) (s : LoanState) :
    Except String (Σ' result : Option LoanState, LoanRun f c s result) :=
  match fuel with
  | 0 => fail "ownership analysis exhausted fuel"
  | fuel + 1 =>
    match f with
    | .read p => do
      let hp ← checkPath p
      let hl ← checkLive s p
      let hf ← checkAcquire c false p
      return ⟨some s, .read hp.2 hl.2 hf.2⟩
    | .consume p => do
      let hp ← checkPath p
      let hl ← checkLive s p
      let hf ← checkFree c p
      return ⟨some { s with moved := p :: s.moved }, .consume hp.2 hl.2 hf.2⟩
    | .write p => do
      let hp ← checkPath p
      let hl ← checkLive s p
      let hf ← checkWrite c p
      return ⟨some s, .write hp.2 hl.2 hf.2⟩
    | .reset r => do
      let hr ← require (r ≠ "") "empty reset root"
      let hf ← checkWrite c [r]
      return ⟨some (removeRoot s r), .reset hr.2 hf.2⟩
    | .hold exclusive p body => do
      let hp ← checkPath p
      let hl ← checkLive s p
      let ha ← checkAcquire c exclusive p
      let ⟨result, derivation⟩ ← check fuel body { c with held := { exclusive, path := p } :: c.held } s
      return ⟨result, .hold hp.2 hl.2 ha.2 derivation⟩
    | .seq steps => do
      let rec walkSeq (s : LoanState) (steps : List Flow) :
          Except String (Σ' out : Option LoanState,
            Σ' transitions : List (Flow × LoanState × Option LoanState),
              SeriesShape s transitions out ∧
              (∀ entry ∈ transitions, LoanRun entry.1 c entry.2.1 entry.2.2) ∧
              transitions.map Prod.fst = steps) :=
        match steps with
        | [] => .ok ⟨some s, [], .nil, by simp, rfl⟩
        | step :: rest => do
          let output ← check fuel step c s
          match output with
          | ⟨none, hstep⟩ =>
            if h : rest = [] then
              return ⟨none, [(step, s, none)], .terminated,
                by intro entry he; simp only [List.mem_singleton] at he; subst entry; exact hstep,
                by simp [h]⟩
            else fail "unreachable statement after return or jump"
          | ⟨some next, hstep⟩ => do
            let ⟨out, transitions, hshape, hsteps, hflows⟩ ← walkSeq next rest
            return ⟨out, (step, s, some next) :: transitions,
              .cons hshape,
              by
                intro entry he
                simp only [List.mem_cons] at he
                rcases he with he | he
                · subst entry; exact hstep
                · exact hsteps entry he,
              by simp [hflows]⟩
      termination_by (fuel, steps.length + 1)
      let ⟨out, transitions, hshape, hsteps, hflows⟩ ← walkSeq s steps
      return ⟨out, .seq hshape hsteps hflows⟩
    | .choice arms => do
      let hn ← require (arms ≠ []) "empty ownership choice"
      let rec walkChoice (arms : List Flow) :
          Except String (Σ' results : List (Option LoanState),
            arms.length = results.length ∧
            (∀ entry ∈ arms.zip results, LoanRun entry.1 c s entry.2)) :=
        match arms with
        | [] => .ok ⟨[], rfl, by simp⟩
        | arm :: rest => do
          let ⟨result, hhead⟩ ← check fuel arm c s
          let ⟨results, hlength, htail⟩ ← walkChoice rest
          return ⟨result :: results, by simp [hlength],
            by
              intro entry he
              simp only [List.zip_cons_cons, List.mem_cons] at he
              rcases he with he | he
              · subst entry; exact hhead
              · exact htail entry he⟩
      termination_by (fuel, arms.length + 1)
      let ⟨results, hlength, harms⟩ ← walkChoice arms
      return ⟨join s results, .choice hn.2 hlength harms⟩
    | .scoped names body => do
      let hf ← require (∀ n ∈ names, n ≠ "" ∧ n ∉ s.locals) "duplicate scoped local"
      let hd ← require names.Nodup "duplicate scoped local"
      let ⟨result, hbody⟩ ← check fuel body c { s with locals := names ++ s.locals }
      return ⟨result.map (fun x => dropLocals x names), .scoped hf.2 hd.2 hbody⟩
    | .loop body => do
      let output ← check fuel body { c with loopEntry := some s } s
      match output with
      | ⟨none, hbody⟩ =>
        return ⟨some s, .loop hbody (by intro after h; cases h)⟩
      | ⟨some after, hbody⟩ =>
        let he ← checkEdge s after
        return ⟨some s, .loop hbody (by intro x hx; cases Option.some.inj hx; exact he.2)⟩
    | .stop => .ok ⟨none, .stop⟩
    | .jump =>
      match h : c.loopEntry with
      | none => fail "jump outside bounded loop"
      | some entry => do
        let hedge ← checkEdge entry s
        return ⟨none, .jump h hedge.2⟩
termination_by (fuel, 0)

/-- A successful certificate carries an independently constructed derivation,
not an equality asserting that the checker returned success. -/
def certifyFlow (f : Flow) : Except String (PLift (Owned f)) := do
  let output ← check 4096 f {} {}
  match output with
  | ⟨none, derivation⟩ => return ⟨derivation⟩
  | ⟨some _, _⟩ => fail "function can fall through without return"

/-- Acquisition is compatible with *every* earlier held path, not only the
most recent one. Prefix overlap, in either direction, forces both to be shared. -/
theorem loan_disjoint {c : LoanContext} {s : LoanState} {out : Option LoanState}
    {exclusive : Bool} {p : Path} {body : Flow}
    (h : LoanRun (.hold exclusive p body) c s out)
    (l : Loan) (hl : l ∈ c.held) (ho : overlaps p l.path) :
    exclusive = false ∧ l.exclusive = false := by
  cases h with
  | hold _ _ hcompatible _ =>
    rcases hcompatible l hl with bad | compatible
    · exact False.elim (bad ho)
    · cases exclusive <;> cases he : l.exclusive <;> simp_all

/-- A read overlapping an existing loan can only coexist with a shared loan. -/
theorem held_read_shared {c : LoanContext} {s : LoanState} {p : Path}
    (h : LoanRun (.read p) c s (some s))
    (l : Loan) (hl : l ∈ c.held) (ho : overlaps p l.path) :
    l.exclusive = false := by
  cases h with
  | read _ _ hfree =>
    rcases hfree l hl with bad | shared
    · exact False.elim (bad ho)
    · cases he : l.exclusive <;> simp_all

/-- Neither a move nor a write may overlap *any* existing loan. -/
theorem held_mutation_disjoint {c : LoanContext} {s t : LoanState} {p : Path}
    (h : LoanRun (.consume p) c s (some t) ∨ LoanRun (.write p) c s (some t))
    (l : Loan) (hl : l ∈ c.held) : ¬ overlaps p l.path := by
  rcases h with h | h
  · cases h with
    | consume _ _ hfree => exact hfree l hl
  · cases h with
    | write _ _ hfree => exact hfree l hl

/-- Whole-root reinitialization is a write and likewise excludes held roots
and their fields. It is permitted after a whole or partial move when unheld. -/
theorem held_reset_disjoint {c : LoanContext} {s t : LoanState} {r : String}
    (h : LoanRun (.reset r) c s (some t))
    (l : Loan) (hl : l ∈ c.held) : ¬ overlaps [r] l.path := by
  cases h with
  | reset _ hfree => exact hfree l hl

theorem certifyFlow_sound {f : Flow} {proof : PLift (Owned f)}
    (_h : certifyFlow f = .ok proof) : Owned f := proof.down

end Ral.ProofNative.Source
