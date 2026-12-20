namespace Ral.ProofNative.Source.Control

/- The control machine is open over expression evaluation and host effects.
The store may include locals, heap, output and resource counters. An effect
returns the state *at failure*, not the state before operand evaluation. -/
inductive Request where
  | tick
  | statement (t : Tree)
  | test (expr : Tree)
  | result (expr : Tree)
  | count (limit : Tree)
  | index (name : String) (i : Nat)
  | select (expr : Tree) (arms : List Tree)
  | enterScope
  | leaveScope

/-- `select` includes binding the chosen payload, not executing its body.
`count` includes the signed bound and resource checks in host::count. -/
def Reply (R : Type) : Request → Type
  | .test _ => Bool
  | .result _ => R
  | .count _ => Nat
  | .select _ arms => Fin arms.length
  | _ => Unit

inductive Exit (R : Type) where
  | normal
  | returned (v : R)
  | brk
  | again

inductive Script (R : Type) where
  | done (signal : Exit R)
  | fail (reason : String)
  | ask (op : Request) (next : Reply R op → Script R)
  | bind (first : Script R) (next : Exit R → Script R)

variable {R W : Type}

private def after (s t : Script R) : Script R :=
  .bind s fun e => match e with | .normal => t | other => .done other

private def withScope (s : Script R) : Script R :=
  .ask .enterScope fun _ => .bind s fun e => .ask .leaveScope fun _ => .done e

/-- A for-loop may run zero times. A bounded loop without `break` instead
fails on exhaustion. A return unwinds both kinds of loop. -/
def iterations (binder : Option String) (body : Script R) (i : Nat) : Nat → Script R
  | 0 => if binder.isSome then .done .normal else .fail "resource: loop iteration limit exhausted"
  | n+1 =>
    let one := match binder with
      | none => body
      | some name => Script.ask (.index name i) fun _ => body
    .ask .tick fun _ => .bind (withScope one) fun e => match e with
      | .returned v => .done (.returned v)
      | .brk => .done .normal
      | .again | .normal => iterations binder body (i+1) n

abbrev Host (R W : Type) := (op : Request) → W → Except String (Reply R op) × W
abbrev Output (R W : Type) := Except String (Exit R) × W

/-- Direct structured evaluation. Only a successful subexpression resumes
its caller. In particular a failed return expression does not run cleanup
requests that would alter the visible error or roll back effects. -/
def eval (host : Host R W) : Script R → W → Output R W
  | .done e, w => (.ok e, w)
  | .fail msg, w => (.error msg, w)
  | .ask op next, w =>
    match host op w with
    | (.ok x, w') => eval host (next x) w'
    | (.error msg, w') => (.error msg, w')
  | .bind first next, w =>
    match eval host first w with
    | (.ok e, w') => eval host (next e) w'
    | (.error msg, w') => (.error msg, w')

/-- An open-world assumption for individual expressions only. It does not
assume that branches, continuations, loops or error propagation are correct. -/
def Preserves (host : Host R W) (inv : W → Prop) : Prop :=
  ∀ op w, inv w → inv (host op w).2

structure State (R W : Type) where
  code : Script R
  stack : List (Exit R → Script R)
  store : W

inductive Step (host : Host R W) : State R W → State R W → Prop where
  | push : Step host ⟨.bind a k, ks, w⟩ ⟨a, k :: ks, w⟩
  | pop : Step host ⟨.done e, k :: ks, w⟩ ⟨k e, ks, w⟩
  | resume (answer : host op w = (.ok x,w')) : Step host ⟨.ask op k,ks,w⟩ ⟨k x,ks,w'⟩
  | abort (answer : host op w = (.error reason,w')) : Step host ⟨.ask op k,ks,w⟩ ⟨.fail reason,[],w'⟩

inductive Terminal : State R W → Output R W → Prop where
  | value : Terminal ⟨.done e, [], w⟩ (.ok e,w)
  | failure : Terminal ⟨.fail msg, ks, w⟩ (.error msg,w)

/-- The result index is unchanged. For example, an Int64 return cannot be
installed in a Bool continuation. Store validity survives failed steps too. -/
theorem preservation {host : Host R W} {inv : W → Prop} (contract : Preserves host inv)
    {s t : State R W} (ok : inv s.store) (h : Step host s t) : inv t.store := by
  cases h with
  | push | pop => exact ok
  | @resume op w _ _ _ _ answer | @abort op w _ _ _ _ answer =>
    have hp := contract op w ok
    rw [answer] at hp
    exact hp

theorem progress (host : Host R W) (s : State R W) :
    (∃ o, Terminal s o) ∨ ∃ t, Step host s t := by
  obtain ⟨p,ks,w⟩ := s
  cases p with
  | done e =>
    cases ks with
    | nil => exact .inl ⟨_, .value⟩
    | cons => exact .inr ⟨_, .pop⟩
  | fail => exact .inl ⟨_, .failure⟩
  | bind => exact .inr ⟨_, .push⟩
  | ask op k =>
    cases h : host op w with
    | mk r w' =>
      cases r with
      | ok => exact .inr ⟨_, .resume h⟩
      | error => exact .inr ⟨_, .abort h⟩

/-- Denotation of a suspended stack. It may not resume after an error. -/
def resumeStack (host : Host R W) : List (Exit R → Script R) → Output R W → Output R W
  | [], out => out
  | _ :: _, (.error msg,w) => (.error msg,w)
  | k :: ks, (.ok e,w) => resumeStack host ks (eval host (k e) w)

def observe (host : Host R W) (s : State R W) : Output R W :=
  resumeStack host s.stack (eval host s.code s.store)

/-- Every target transition preserves the direct source result, including
all effects before the first error. This is stronger than end-state equality
for one chosen test execution. -/
theorem step_refines {host : Host R W} {s t : State R W} (h : Step host s t) :
    observe host s = observe host t := by
  cases h with
  | push =>
    simp only [observe, eval]
    split <;> rename_i eq <;> rw [eq] <;> cases ‹List (Exit R → Script R)› <;> rfl
  | pop => rfl
  | resume answer => simp [observe,eval,answer]
  | abort answer =>
    simp [observe,eval,answer,resumeStack]
    cases ‹List (Exit R → Script R)› <;> rfl

inductive Steps (host : Host R W) : State R W → State R W → Prop where
  | refl : Steps host s s
  | cons : Step host a b → Steps host b c → Steps host a c

theorem refinement {host : Host R W} {p : Script R} {w : W} {t : State R W} {out : Output R W}
    (run : Steps host ⟨p,[],w⟩ t) (halt : Terminal t out) : eval host p w = out := by
  have same {a b : State R W} (h : Steps host a b) : observe host a = observe host b := by
    induction h with
    | refl => rfl
    | cons head _ tail => exact (step_refines head).trans tail
  have finish : observe host t = out := by
    cases halt with
    | value => rfl
    | failure => cases ‹List (Exit R → Script R)› <;> rfl
  exact (same run).trans finish

private theorem appendSteps {host : Host R W} {a b c : State R W}
    (h : Steps host a b) (k : Steps host b c) : Steps host a c := by
  induction h with
  | refl => exact k
  | cons first _ ih => exact .cons first (ih k)

/-- Evaluation of a script under an arbitrary target continuation either
delivers one result to that continuation, or cancels the entire stack. -/
private theorem drive (host : Host R W) (p : Script R) (w : W) (ks : List (Exit R → Script R)) :
    ∃ t, Steps host ⟨p,ks,w⟩ t ∧
      match eval host p w with
      | (.ok e,w') => t = ⟨.done e,ks,w'⟩
      | (.error msg,w') => Terminal t (.error msg,w') := by
  induction p generalizing w ks with
  | done => exact ⟨_, .refl, rfl⟩
  | fail => exact ⟨_, .refl, .failure⟩
  | ask op k ih =>
    cases h : host op w with
    | mk r w' =>
      cases r with
      | error msg => exact ⟨_, .cons (.abort h) .refl, by simp only [eval,h]; exact .failure⟩
      | ok x =>
        obtain ⟨t,run,post⟩ := ih x w' ks
        exact ⟨t, .cons (.resume h) run, by simpa only [eval,h] using post⟩
  | bind a k ia ik =>
    obtain ⟨t,run,post⟩ := ia w (k :: ks)
    cases h : eval host a w with
    | mk r w' =>
      cases r with
      | error msg =>
        exact ⟨t, .cons .push run, by simpa only [eval,h] using post⟩
      | ok e =>
        simp only [h] at post
        subst t
        obtain ⟨last,rest,out⟩ := ik e w' ks
        exact ⟨last,.cons .push (appendSteps run (.cons .pop rest)),by simpa only [eval,h] using out⟩

def Allows (insideLoop falls : Bool) : Exit R → Prop
  | .normal => falls = true
  | .returned _ => True
  | .brk | .again => insideLoop = true

private def Ensures (p : Script R) (post : Exit R → Prop) : Prop :=
  ∀ (S : Type) (host : Host R S) w e w', eval host p w = (.ok e,w') → post e

private theorem asked {op : Request} {k : Reply R op → Script R} {post}
    (h : ∀ x, Ensures (k x) post) : Ensures (.ask op k) post := by
  intro S host w e w' he
  simp only [eval] at he
  split at he
  · exact h _ S host _ _ _ he
  · cases he

private theorem finished {e : Exit R} {post : Exit R → Prop} (h : post e) :
    Ensures (.done e) post := by
  intro S host w x w' he
  cases he
  exact h

private theorem chained {a : Script R} {k : Exit R → Script R} {post mid}
    (h : Ensures a mid) (more : ∀ e, mid e → Ensures (k e) post) : Ensures (.bind a k) post := by
  intro S host w e w' he
  simp only [eval] at he
  split at he
  · exact more _ (h S host _ _ _ ‹_›) S host _ _ _ he
  · cases he

private theorem inScope {p : Script R} {post} (h : Ensures p post) : Ensures (withScope p) post :=
  asked fun _ => chained h fun _ he => asked fun _ => finished he

private theorem iterations_exit (binder : Option String) (body : Script R) (i n : Nat)
    (j : Bool) : Ensures (iterations binder body i n) (Allows j true) := by
  induction n generalizing i with
  | zero =>
    simp only [iterations]
    split
    · apply finished; rfl
    · intro S host w e w' h; cases h
  | succ n ih =>
    simp only [iterations]
    apply asked
    intro _
    refine chained (mid := fun _ => True) ?_ ?_
    · intro _ _ _ _ _ _; trivial
    intro e _
    cases e with
    | returned => apply finished; trivial
    | brk => apply finished; rfl
    | normal | again => exact ih _

structure Part (R : Type) (j : Bool) where
  code : Script R
  falls : Bool
  exits : Ensures code (Allows j falls)

private def combine {j} (a b : Part R j) : Part R j :=
  ⟨after a.code b.code, a.falls && b.falls, by
    refine chained a.exits ?_
    intro e he
    cases e with
    | normal =>
      change a.falls = true at he
      simp only [he,Bool.true_and]
      exact b.exits
    | returned => apply finished; trivial
    | brk | again => apply finished; exact he⟩

private def choose {j} (test : Tree) (yes no : Part R j) : Part R j :=
  ⟨.ask (.test test) (fun b => withScope (cond b yes.code no.code)), yes.falls || no.falls, by
    refine asked fun b => inScope ?_
    intro S host w e w' h
    change Bool at b
    cases b
    · have he := no.exits S host w e w' h
      cases e <;> simp_all [Allows]
    · have he := yes.exits S host w e w' h
      cases e <;> simp_all [Allows]⟩

private def selectArm {j} (test : Tree) (arms : List Tree) (code : List (Part R j))
    (h : code.length = arms.length) : Part R j :=
  let arm := fun i : Fin arms.length => code[i.val]'(by rw [h]; exact i.isLt)
  ⟨withScope (.ask (.select test arms) (fun i => (arm i).code)),code.any (·.falls),by
    refine inScope (asked fun i => ?_)
    intro S host w e w' he
    have possible := (arm i).exits S host w e w' he
    cases e with
    | normal => exact List.any_eq_true.mpr ⟨arm i,List.getElem_mem _,possible⟩
    | returned => trivial
    | brk | again => exact possible⟩

/-- Only the chosen branch is evaluated. Loop limits are evaluated once,
not on each iteration. A function without a guaranteed exit is rejected. -/
def lower (R : Type) : Nat → (j : Bool) → Tree → Except String (Part R j)
  | 0, _, _ => .error "control nesting depth"
  | n+1, j, t => do
    match t with
    | .block stmts =>
      let code ← stmts.mapM (lower R n j)
      return code.foldr combine ⟨.done .normal,true,finished rfl⟩
    | .decl .. | .discard .. | .assign .. =>
      return ⟨.ask (.statement t) (fun _ => .done .normal),true,asked fun _ => finished rfl⟩
    | .ret expr =>
      return ⟨.ask (.result expr) (fun v => .done (.returned v)),false,asked fun _ => finished trivial⟩
    | .jump kind =>
      if hj : j = true then
        if kind == "break" then return ⟨.done .brk,false,finished hj⟩
        if kind == "continue" then return ⟨.done .again,false,finished hj⟩
      throw "invalid jump"
    | .cond test yes no => return choose test (← lower R n j yes) (← lower R n j no)
    | .bounded binder limit body =>
      let iter ← lower R n true body
      return ⟨.ask (.count limit) (fun count => iterations binder iter.code 0 count),
        true,by apply asked; intro count; exact iterations_exit binder iter.code 0 count j⟩
    | .branch test arms =>
      if arms.isEmpty then throw "empty control match"
      let code ← arms.mapM (lower R n j)
      if h : code.length = arms.length then return selectArm test arms code h
      throw "incomplete match lowering"
    | .arm _ _ body => lower R n j body
    | _ => throw "expression outside statement"

def Value (other : String → Type) (ty : String) : Type :=
  match ty with
  | "Int" => Int64
  | "Bool" => Bool
  | "Bytes" => ByteArray
  | _ => other ty

def entry (R : Type) (body : Tree) : Except String {p : Script R // Ensures p (Allows false false)} := do
  let part ← lower R 4096 false body
  if h : part.falls = false then
    return ⟨.ask .tick (fun _ => part.code),by apply asked; intro _; simpa only [h] using part.exits⟩
  throw "function can fall through"

def Complete (out : Output R W) : Prop :=
  match out.1 with
  | .ok (.returned _) | .error _ => True
  | _ => False

/-- No reachable final `break`, `continue` or silent fall-through. Existence
does not require assuming termination of the continuation machine. -/
theorem finishes (host : Host R W) (w : W) (p : Script R) (safe : Ensures p (Allows false false)) :
    ∃ t out, Steps host ⟨p,[],w⟩ t ∧ Terminal t out ∧ Complete out ∧ eval host p w = out := by
  obtain ⟨t,run,post⟩ := drive host p w []
  refine ⟨t,eval host p w,run,?_,?_,rfl⟩
  · cases h : eval host p w with
    | mk r w' =>
      cases r with
      | ok => simp only [h] at post; subst t; exact .value
      | error => simpa only [h] using post
  · cases h : eval host p w with
    | mk r w' =>
      cases r with
      | error => trivial
      | ok e =>
        have he := safe W host w e w' h
        cases e <;> simp_all [Allows,Complete]

/-- Each pair of *atomic* operations has the same typed reply or first
error and preserves the store relation, including on failure. The two
stores may have different representations and allocation strategies. -/
def Correspond {V : Type} (src : Host R W) (target : Host R V) (rel : W → V → Prop) : Prop :=
  ∀ op w v, rel w v →
    (src op w).1 = (target op v).1 ∧ rel (src op w).2 (target op v).2

theorem simulate {V : Type} {src : Host R W} {target : Host R V} {rel : W → V → Prop}
    (agree : Correspond src target rel) (p : Script R) (w : W) (v : V) (h : rel w v) :
    (eval src p w).1 = (eval target p v).1 ∧ rel (eval src p w).2 (eval target p v).2 := by
  induction p generalizing w v with
  | done | fail => exact ⟨rfl,h⟩
  | ask op k ih =>
    obtain ⟨same,ok⟩ := agree op w v h
    cases hs : src op w with
    | mk x w' =>
      cases ht : target op v with
      | mk y v' =>
        simp only [hs,ht] at same ok
        subst y
        cases x with
        | error => simp only [eval,hs,ht]; exact ⟨trivial,ok⟩
        | ok arg => simpa only [eval,hs,ht] using ih arg w' v' ok
  | bind a k ia ik =>
    obtain ⟨same,ok⟩ := ia w v h
    cases hs : eval src a w with
    | mk x w' =>
      cases ht : eval target a v with
      | mk y v' =>
        simp only [hs,ht] at same ok
        subst y
        cases x with
        | error => simp only [eval,hs,ht]; exact ⟨trivial,ok⟩
        | ok arg => simpa only [eval,hs,ht] using ik arg w' v' ok

/-- Each non-scalar type has its own abstract representation. No conversion
of a Buffer, record or variant to a scalar is implicit in this interface. -/
structure Opaque (ty : String) where
  handle : Nat

abbrev ResultOf (d : Decl) := Value Opaque d.result

def Executable (d : Decl) : Prop := ∃ program, entry (ResultOf d) d.body = .ok program

theorem entry_refines {d : Decl} (ok : Executable d) {V : Type}
    {src : Host (ResultOf d) W} {target : Host (ResultOf d) V} {rel : W → V → Prop}
    (agree : Correspond src target rel) (w : W) (v : V) (h : rel w v) :
    ∃ p, entry (ResultOf d) d.body = .ok p ∧
      (∃ t out, Steps target ⟨p.val,[],v⟩ t ∧ Terminal t out ∧ Complete out) ∧
      ∀ t out, Steps target ⟨p.val,[],v⟩ t → Terminal t out →
        (eval src p.val w).1 = out.1 ∧ rel (eval src p.val w).2 out.2 := by
  obtain ⟨p,hp⟩ := ok
  obtain ⟨last,out,run,halt,complete,_⟩ := finishes target v p.val p.property
  refine ⟨p,hp,⟨last,out,run,halt,complete⟩,?_⟩
  intro t o steps terminal
  rw [← refinement steps terminal]
  exact simulate agree _ w v h

end Ral.ProofNative.Source.Control
