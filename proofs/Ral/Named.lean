import Ral.Template

namespace Ral.Surface.Named

/- Anonymous slots occupy positions but cannot capture a source name. -/
inductive Reference : Names → String → Nat → Prop where
  | here : Reference (some name :: rest) name 0
  | there (different : entry ≠ some name) : Reference rest name index →
      Reference (entry :: rest) name (index + 1)

def resolve (names : Names) (name : String) : Option { index : Nat // Reference names name index } :=
  match names with
  | [] => none
  | entry :: rest =>
    if h : entry = some name then
      some ⟨0, by rw [h]; exact .here⟩
    else do
      let ⟨index, found⟩ ← resolve rest name
      pure ⟨index + 1, .there h found⟩

theorem Reference.unique (first : Reference names name i) (second : Reference names name j) : i = j := by
  induction first generalizing j with
  | here =>
    cases second with
    | here => rfl
    | there different _ => exact False.elim (different rfl)
  | there different previous ih =>
    cases second with
    | here => exact False.elim (different rfl)
    | there _ previous => exact congrArg Nat.succ (ih previous)

theorem Reference.lookup (found : Reference names name index) : names[index]? = some (some name) := by
  induction found with
  | here => rfl
  | there _ _ ih => simpa using ih

theorem Reference.anonymous_not_named : ¬ Reference (none :: names) name 0 := by
  intro found
  cases found

theorem resolve_complete (found : Reference names name index) :
    resolve names name = some ⟨index, found⟩ := by
  induction found with
  | here => simp [resolve]
  | there different previous ih => simp [resolve, different, ih]

theorem Reference.in_range (found : Reference names name index) : index < names.length := by
  induction found with
  | here => simp
  | there _ _ ih => simpa using Nat.succ_lt_succ ih

structure Rule where
  identity : Module.Identity
  arity : Nat
  scopes : Fin arity → Scope
  template : Template scopes (.inherit [])
  expand : (Fin arity → Raw) → Raw
  correct : ∀ arguments, expand arguments = template.fill arguments

def Rule.meaning (rule : Rule) (arguments : Fin rule.arity → Raw) : Raw := rule.template.fill arguments

theorem Rule.meaning_scoped (rule : Rule) (outer : Nat) (arguments : Fin rule.arity → Raw)
    (wellScoped : ∀ i, Scoped ((rule.scopes i).depth outer) (arguments i)) :
    Scoped outer (rule.meaning arguments) := by
  simpa [Rule.meaning, Scope.depth] using rule.template.fill_scoped outer arguments wellScoped

inductive Syntax where
  | reference (name : String)
  | application (rule : Rule) (children : Fin rule.arity → Syntax)

/- Declarative lexical meaning is independent of the elaborator below.
   A module supplies its expansion definition; the compiler must realize that
   definition and the stated scopes, including closed static function bodies. -/
inductive Meaning : Names → Syntax → Raw → Prop where
  | reference : Reference names name index → Meaning names (.reference name) (.variable index)
  | application {rule : Rule} {children : Fin rule.arity → Syntax} (arguments : Fin rule.arity → Raw)
      (childrenMeaning : ∀ i, Meaning ((rule.scopes i).apply names) (children i) (arguments i)) :
      Meaning names (.application rule children) (rule.meaning arguments)

theorem Meaning.unique (first : Meaning names source lhs) (second : Meaning names source rhs) : lhs = rhs := by
  induction first generalizing rhs with
  | reference found =>
    cases second with
    | reference other => exact congrArg Raw.variable (found.unique other)
  | application arguments childrenMeaning ih =>
    cases second with
    | application other otherMeaning =>
      exact congrArg _ (funext (fun i => ih i (otherMeaning i)))

theorem Meaning.scoped (meaning : Meaning names source raw) : Scoped names.length raw := by
  induction meaning with
  | reference found => exact found.in_range
  | application arguments childrenMeaning ih =>
    apply Rule.meaning_scoped
    intro i
    simpa using ih i

inductive Error where
  | unboundName (name : String)
  | core (reason : CheckError)
  deriving Repr

/- Fallible sequencing keeps argument order explicit and returns the witnesses
   for the exact collected values, not just a successful list traversal. -/
def collect {α : Type} {ε : Type} {P : Fin n → α → Prop} (items : ∀ i, Except ε { value : α // P i value }) :
    Except ε { values : Fin n → α // ∀ i, P i (values i) } :=
  match n with
  | 0 => pure ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | n + 1 => do
    let first ← items 0
    let rest ← collect (fun i : Fin n => items i.succ)
    pure ⟨Fin.cases first.val (fun i => rest.val i),
      Fin.cases first.property (fun i => rest.property i)⟩

theorem collect_success {α : Type} {ε : Type} {P : Fin n → α → Prop}
    (items : ∀ i, Except ε { value : α // P i value })
    (success : ∀ i, ∃ value, items i = .ok value) :
    ∃ values, collect items = .ok values := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨first, hf⟩ := success 0
    obtain ⟨rest, hr⟩ := ih (fun i => items i.succ) (fun i => success i.succ)
    simp only [collect, hf, Except.bind, hr]
    exact ⟨_, rfl⟩

def lower (names : Names) (source : Syntax) : Except Error { code : Raw // Meaning names source code } :=
  match source with
  | .reference name =>
    match resolve names name with
    | none => .error (.unboundName name)
    | some found => .ok ⟨.variable found.val, .reference found.property⟩
  | .application rule children => do
    let arguments ← collect (fun i => lower ((rule.scopes i).apply names) (children i))
    pure ⟨rule.expand arguments.val, by rw [rule.correct]; exact .application arguments.val arguments.property⟩

theorem lower_sound (code : { raw : Raw // Meaning names source raw }) : Meaning names source code.val :=
  code.property

theorem lower_complete (meaning : Meaning names source raw) :
    ∃ code, lower names source = .ok code := by
  induction meaning with
  | reference found =>
    simp only [lower, resolve_complete found]
    exact ⟨_, rfl⟩
  | application arguments childrenMeaning ih =>
    obtain ⟨collected, hc⟩ := collect_success _ ih
    simp only [lower, hc, Except.bind]
    exact ⟨_, rfl⟩

structure Admitted (store : List Ty) (event : Ty) (source : Syntax) where
  raw : Raw
  meaning : Meaning [] source raw
  checked : CheckedSource store event [] raw

def admit (store : List Ty) (event : Ty) (source : Syntax) : Except Error (Admitted store event source) := do
  let resolved ← lower [] source
  match check store event [] resolved.val with
  | .error reason => .error (.core reason)
  | .ok checked => pure ⟨resolved.val, resolved.property, checked⟩

def Admitted.form (program : Admitted store event source) : Expr store event [] program.checked.fst :=
  quote program.checked.snd.val

theorem Admitted.source_exact (program : Admitted store event source) :
    (elaborate program.form).code.erase = program.raw := by
  change (quote program.checked.snd.val).lower.erase = program.raw
  rw [quote_lower]
  exact program.checked.snd.property

def Admitted.execute (program : Admitted store event source) (steps cells : Nat) (world : World store event) :
    Outcome store event program.checked.fst :=
  (elaborate program.form).execute steps cells Environment.empty world

theorem Admitted.execution_preserved (program : Admitted store event source) (steps cells : Nat)
    (world : World store event) :
    program.execute steps cells world = evaluate steps cells program.checked.snd.val Environment.empty world := by
  exact quote_execution _ _ _ _ _

end Ral.Surface.Named
