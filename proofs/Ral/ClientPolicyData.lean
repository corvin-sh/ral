import Ral.DomainAuthority

namespace Ral.PolicyConstruction

open PureTerm Library DomainAuthority

/-- A compositional construction witness, not a new machine primitive. The model
    is evaluated with ordinary mathematical operations; code uses only P0. -/
structure Calculation (context : List Ty) (result : Ty) where
  term : PureTerm context result
  model : Environment context → Checked result
  agrees : ∀ env, (term.run env).value = model env

namespace Calculation

def inputVar (v : Var context a) : Calculation context a :=
  ⟨ref v, fun env => env v, fun _ => rfl⟩
def constant (v : Checked a) : Calculation context a :=
  ⟨literal v, fun _ => v, fun _ => rfl⟩
def natural (n : Nat) : Calculation context .nat := constant (.nat n)
def flag (b : Bool) : Calculation context .boolean := constant (boolean b)
def tuple (x : Calculation context a) (y : Calculation context b) :
    Calculation context (.product a b) :=
  ⟨pair x.term y.term, fun env => .pair (x.model env) (y.model env), by
    intro env; simp only [pair_value, x.agrees, y.agrees]⟩
def fst (x : Calculation context (.product a b)) : Calculation context a :=
  ⟨first x.term, fun env => (x.model env).parts.1, by
    intro env; simp only [first_value, x.agrees]⟩
def snd (x : Calculation context (.product a b)) : Calculation context b :=
  ⟨second x.term, fun env => (x.model env).parts.2, by
    intro env; simp only [second_value, x.agrees]⟩
def letValue (x : Calculation context a) (body : Calculation (a :: context) b) :
    Calculation context b :=
  ⟨bind x.term body.term, fun env => body.model (env.cons (x.model env)), by
    intro env; simp only [bind_value, x.agrees, body.agrees]⟩
def conjunction (x y : Calculation context .boolean) : Calculation context .boolean :=
  ⟨call DomainAuthority.conjunction (pair x.term y.term),
    fun env => boolean (truth (x.model env) && truth (y.model env)), by
    intro env; simp only [call_value, pair_value, x.agrees, y.agrees,
      DomainAuthority.conjunction_spec]⟩

namespace ChooseContext

/-- Renaming preserves the actual machine path and both exact costs. The
    relation permits calls to reset their lexical environment, as P0 requires. -/
private def EnvRelated (rename : Renaming source target)
    (env : Environment source) (other : Environment target) : Prop :=
  ∀ {type} (v : Var source type), other (rename v) = env v

private theorem env_refl (env : Environment context) :
    EnvRelated (fun v => v) env env := by intro type v; rfl

private theorem env_cons {source target : List Ty} {rename : Renaming source target}
    {env : Environment source} {other : Environment target}
    (h : EnvRelated rename env other) (value : Checked a) :
    EnvRelated (Renaming.lift rename) (env.cons value) (other.cons value) := by
  intro type v
  cases v with
  | zero => rfl
  | successor v => exact h v

private inductive KontRelated :
    {a b : Ty} → Continuation [] .unit a b → Continuation [] .unit a b → Prop where
  | done : KontRelated .done .done
  | bind {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.bind env body rest) (.bind other (body.rename rename.lift) next)
  | successor : KontRelated rest next → KontRelated (.successor rest) (.successor next)
  | pairFirst {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.pairFirst env body rest) (.pairFirst other (body.rename rename) next)
  | pairSecond : KontRelated rest next →
      KontRelated (.pairSecond value rest) (.pairSecond value next)
  | first : KontRelated rest next → KontRelated (.first rest) (.first next)
  | second : KontRelated rest next → KontRelated (.second rest) (.second next)
  | left : KontRelated rest next → KontRelated (.left rest) (.left next)
  | right : KontRelated rest next → KontRelated (.right rest) (.right next)
  | cases {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.cases env lhs rhs rest)
        (.cases other (lhs.rename rename.lift) (rhs.rename rename.lift) next)
  | natCount {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.natCount env initial body rest)
        (.natCount other (initial.rename rename)
          (body.rename (Renaming.lift (Renaming.lift rename))) next)
  | natInitial {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.natInitial count env body rest)
        (.natInitial count other (body.rename (Renaming.lift (Renaming.lift rename))) next)
  | natNext {rename : Renaming source target} {env : Environment source}
      {other : Environment target} {count index : Nat} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.natNext count index env body rest)
        (.natNext count index other (body.rename (Renaming.lift (Renaming.lift rename))) next)
  | roll : KontRelated rest next → KontRelated (.roll rest) (.roll next)
  | unroll : KontRelated rest next → KontRelated (.unroll rest) (.unroll next)
  | fold {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.fold env body rest) (.fold other (body.rename rename.lift) next)
  | foldApply {rename : Renaming source target} {env : Environment source}
      {other : Environment target} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.foldApply env body rest)
        (.foldApply other (body.rename rename.lift) next)
  | mapPair {source target : List Ty} {rename : Renaming source target}
      {env : Environment source} {other : Environment target}
      {root rhs : Desc} {a lhs result : Ty}
      {value : Checked (rhs.instantiate (.mu root))}
      {body : Term [] .unit (root.instantiate a :: source) a}
      {rest next : Continuation [] .unit (.product lhs (rhs.instantiate a)) result} :
      EnvRelated rename env other → KontRelated rest next →
      KontRelated (.mapPair root rhs value env body rest)
        (.mapPair root rhs value other (body.rename (Renaming.lift rename)) next)
  | call : KontRelated rest next → KontRelated (.call body rest) (.call body next)
  | put : KontRelated rest next → KontRelated (.put address rest) (.put address next)
  | emit : KontRelated rest next → KontRelated (.emit rest) (.emit next)

private inductive ControlRelated :
    Control [] .unit result → Control [] .unit result → Prop where
  | evaluate {rename : Renaming source target} {env : Environment source}
      {other : Environment target} (term : Term [] .unit source type) :
      EnvRelated rename env other → KontRelated rest next →
      ControlRelated (.evaluate term env rest) (.evaluate (term.rename rename) other next)
  | returning (value : Checked type) : KontRelated rest next →
      ControlRelated (.returning value rest) (.returning value next)
  | natLoop {source target : List Ty} {rename : Renaming source target}
      {env : Environment source} {other : Environment target} {a : Ty}
      {value : Checked a} {body : Term [] .unit (.nat :: a :: source) a}
      {rest next : Continuation [] .unit a result} (count index : Nat) :
      EnvRelated rename env other → KontRelated rest next →
      ControlRelated (.natLoop count index value env body rest)
        (.natLoop count index value other (body.rename (Renaming.lift (Renaming.lift rename))) next)
  | map {source target : List Ty} {rename : Renaming source target}
      {env : Environment source} {other : Environment target} (root description : Desc)
      {a : Ty} {value : Checked (description.instantiate (.mu root))}
      {body : Term [] .unit (root.instantiate a :: source) a}
      {rest next : Continuation [] .unit (description.instantiate a) result} :
      EnvRelated rename env other → KontRelated rest next →
      ControlRelated (.map root description value env body rest)
        (.map root description value other (body.rename (Renaming.lift rename)) next)

private theorem same_evaluation (term : Term [] .unit context type)
    (env : Environment context) {first last : Continuation [] .unit type result}
    (rest : KontRelated first last) :
    ControlRelated (.evaluate term env first) (.evaluate term env last) := by
  simpa only [Term.rename_identity] using
    (ControlRelated.evaluate term (env_refl env) rest)

private theorem related_step (related : ControlRelated state other)
    (transition : step state world = .next target final cost) :
    ∃ target', step other world = .next target' final cost ∧ ControlRelated target target' := by
  cases related with
  | evaluate term environments continuations =>
    cases term <;> simp only [step] at transition <;> cases transition
    all_goals
      simp only [step, Term.rename]
      try simp only [EnvRelated] at environments
      try rw [environments]
      refine ⟨_, rfl, ?_⟩
      solve_by_elim [ControlRelated.evaluate, ControlRelated.returning,
        KontRelated.bind, KontRelated.successor, KontRelated.pairFirst,
        KontRelated.first, KontRelated.second, KontRelated.left, KontRelated.right,
        KontRelated.cases, KontRelated.natCount, KontRelated.roll, KontRelated.unroll,
        KontRelated.fold, KontRelated.call, KontRelated.put, KontRelated.emit]
  | returning value continuations =>
    cases continuations <;> simp only [step] at transition <;> try (split at transition)
    all_goals cases transition
    all_goals
      simp_all only [step]
      refine ⟨_, rfl, ?_⟩
      solve_by_elim [same_evaluation, ControlRelated.evaluate, ControlRelated.returning,
        ControlRelated.natLoop, ControlRelated.map, env_cons, env_refl,
        KontRelated.pairSecond, KontRelated.foldApply, KontRelated.done]
  | natLoop count index environments continuations =>
    cases count with
    | zero =>
      simp only [step] at transition
      cases transition
      exact ⟨_, rfl, ControlRelated.returning _ continuations⟩
    | succ count =>
      simp only [step] at transition
      cases transition
      exact ⟨_, rfl, ControlRelated.evaluate _
        (env_cons (env_cons environments _) _) (KontRelated.natNext environments continuations)⟩
  | map root description environments continuations =>
    cases description <;> simp only [step] at transition <;> try (split at transition)
    all_goals cases transition
    all_goals
      simp_all only [step]
      refine ⟨_, rfl, ?_⟩
      solve_by_elim [ControlRelated.returning, ControlRelated.map,
        KontRelated.fold, KontRelated.left, KontRelated.right, KontRelated.mapPair]

private theorem related_reaches {result : Ty} {start finish : Control [] .unit result}
    {world final : World [] .unit} {steps cells : Nat}
    (path : Reaches start world finish final steps cells)
    {other : Control [] .unit result} (related : ControlRelated start other) :
    ∃ finish', Reaches other world finish' final steps cells ∧ ControlRelated finish finish' := by
  induction path generalizing other with
  | refl => exact ⟨other, .refl, related⟩
  | next transition path ih =>
    obtain ⟨next, transition', related'⟩ := related_step related transition
    obtain ⟨finish', path', related''⟩ := ih related'
    exact ⟨finish', .next transition' path', related''⟩

/-- Ignore the unit payload introduced by a boolean case, without evaluating
    the branch or adding any operations to its machine path. -/
private def weaken (term : PureTerm context a) : PureTerm (.unit :: context) a where
  code := term.code.rename Var.successor
  run env := term.run (fun v => env (.successor v))
  correct := by
    intro env world
    let original : Environment context := fun v => env (.successor v)
    have environments : EnvRelated Var.successor original env := by intro type v; rfl
    obtain ⟨finish, path, related⟩ :=
      related_reaches (term.correct original world)
        (ControlRelated.evaluate term.code environments KontRelated.done)
    cases related with
    | returning value rest => cases rest; exact path

end ChooseContext

/-- Actual P0 branching: evaluate the condition once and only the selected pure
    arm. The model is unchanged; exact costs now exclude the unselected arm. -/
def choose (b : Calculation context .boolean) (x y : Calculation context a) :
    Calculation context a :=
  ⟨cases b.term (ChooseContext.weaken x.term) (ChooseContext.weaken y.term),
    fun env => if truth (b.model env) then x.model env else y.model env, by
    intro env
    have condition : (b.term.run env).value = boolean (truth (b.model env)) :=
      (b.agrees env).trans (boolean_truth (b.model env)).symm
    dsimp only [PureTerm.cases]
    rw [condition]
    cases h : truth (b.model env) with
    | false =>
      simpa [h, boolean, ChooseContext.weaken, Checked.branch_right, Environment.cons] using y.agrees env
    | true =>
      simpa [h, boolean, ChooseContext.weaken, Checked.branch_left, Environment.cons] using x.agrees env⟩

/-- These are the unchanged CEK rules, not a replacement cost oracle. -/
theorem choose_run (b : Calculation context .boolean) (x y : Calculation context a)
    (env : Environment context) :
    (choose b x y).term.run env =
      let selected := if truth (b.model env) then x.term.run env else y.term.run env
      ⟨selected.value, (b.term.run env).steps + selected.steps + 2,
        (b.term.run env).cells + selected.cells + 2⟩ := by
  have condition : (b.term.run env).value = boolean (truth (b.model env)) :=
    (b.agrees env).trans (boolean_truth (b.model env)).symm
  dsimp only [choose, PureTerm.cases]
  rw [condition]
  cases h : truth (b.model env) <;>
    simp [boolean, ChooseContext.weaken, Checked.branch_left, Checked.branch_right, Environment.cons]

/-- The previous eager pair/call selector charged both arms plus 18 steps and
    13 cells. Lazy selection cannot exceed either of those totals. -/
theorem choose_cost_le_eager (b : Calculation context .boolean)
    (x y : Calculation context a) (env : Environment context) :
    ((choose b x y).term.run env).steps ≤
        (b.term.run env).steps + (x.term.run env).steps + (y.term.run env).steps + 18 ∧
    ((choose b x y).term.run env).cells ≤
        (b.term.run env).cells + (x.term.run env).cells + (y.term.run env).cells + 13 := by
  cases h : truth (b.model env) <;>
    simp only [choose_run, h, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> omega

def negation (x : Calculation context .boolean) : Calculation context .boolean :=
  ⟨(choose x (flag false) (flag true)).term,
    fun env => boolean (!truth (x.model env)), by
    intro env
    rw [(choose x (flag false) (flag true)).agrees]
    dsimp only [choose, flag, constant]
    cases truth (x.model env) <;> rfl⟩
def disjunction (x y : Calculation context .boolean) : Calculation context .boolean :=
  ⟨(choose x (flag true) y).term,
    fun env => boolean (truth (x.model env) || truth (y.model env)), by
    intro env
    rw [(choose x (flag true) y).agrees]
    dsimp only [choose, flag, constant]
    cases truth (x.model env) <;> simp [boolean_truth] <;> rfl⟩

def equalNat (x y : Calculation context .nat) : Calculation context .boolean :=
  ⟨call equal (pair x.term y.term),
    fun env => boolean ((x.model env).asNat == (y.model env).asNat), by
    intro env; simp only [call_value, pair_value, x.agrees, y.agrees, nat_equal_spec]⟩
def atMost (x y : Calculation context .nat) : Calculation context .boolean :=
  ⟨call lessEqual (pair x.term y.term),
    fun env => boolean (decide ((x.model env).asNat ≤ (y.model env).asNat)), by
    intro env; simp only [call_value, pair_value, x.agrees, y.agrees, lessEqual_checked_spec]⟩

theorem add_checked (x y : Checked .nat) :
    add.meaning (.pair x y) = .nat (x.asNat + y.asNat) := by
  obtain ⟨_, hx⟩ := x; obtain ⟨_, hy⟩ := y
  cases hx; cases hy; exact add_spec _ _
theorem subtract_checked (x y : Checked .nat) :
    subtract.meaning (.pair x y) = .nat (x.asNat - y.asNat) := by
  obtain ⟨_, hx⟩ := x; obtain ⟨_, hy⟩ := y
  cases hx; cases hy; exact subtract_spec _ _

def plus (x y : Calculation context .nat) : Calculation context .nat :=
  ⟨call add (pair x.term y.term),
    fun env => .nat ((x.model env).asNat + (y.model env).asNat), by
    intro env; simp only [call_value, pair_value, x.agrees, y.agrees, add_checked]⟩
def minus (x y : Calculation context .nat) : Calculation context .nat :=
  ⟨call subtract (pair x.term y.term),
    fun env => .nat ((x.model env).asNat - (y.model env).asNat), by
    intro env; simp only [call_value, pair_value, x.agrees, y.agrees, subtract_checked]⟩
def minimum (x y : Calculation context .nat) : Calculation context .nat :=
  choose (atMost x y) x y

def currentAuthority (x : Calculation context DomainAuthority.Facts) :
    Calculation context .boolean :=
  ⟨call authority x.term, fun env => boolean (permitted (x.model env)), by
    intro env; simp only [call_value, x.agrees, authority_spec]⟩

def function (x : Calculation [a] b) : PureFunction a b := x.term.toFunction

theorem function_spec (x : Calculation [a] b) (input : Checked a) :
    x.function.meaning input = x.model (Environment.empty.cons input) := x.agrees _

end Calculation
end Ral.PolicyConstruction

namespace Ral.ClientPolicyData

/-- Identities encode the complete origin (scheme, TLS host, port, pinned IP
    configuration) and exact configured path injectively. They are not hashes. -/
abbrev Route := Ty.product (.product .nat .nat)
  (.product (.product .nat .nat) (.product .nat .nat))
/-- Absolute parent deadline, current clock, local timeout, cancellation. -/
abbrev Timing := Ty.product .nat (.product .nat (.product .nat .boolean))
/-- In-flight count, waiting count, circuit-open/probe-unavailable. -/
abbrev Admission := Ty.product .nat (.product .nat .boolean)
abbrev Request := Ty.product DomainAuthority.Facts
  (.product Route (.product Timing Admission))
/-- Method GET=0, HEAD=1, POST=2; maximum attempts, dispatched attempts, event.
    Events: dispatch=0, response=1, unknown=2, cancel=3, deadline=4,
    invalid-response=5, status=6, denial=7, redirect=8, oversized=9. -/
abbrev Retry := Ty.product .nat (.product .nat (.product .nat .nat))
/-- State phase and persistent possible-effect bit. Phases: not-dispatched=0,
    dispatched-unknown=1, response-received=2, retry-permitted=3, exhausted=4. -/
abbrev State := Ty.product .nat .boolean
abbrev Transition := Ty.product State Retry

/-- Same-origin syntax validation, native transport behavior, identity encoding,
    trusted current auth/clock/admission state and actual dispatch ordering are
    adapter obligations, not conclusions of arithmetic on these records. -/
structure AdapterPremises (ValidatedConfiguration InjectiveIdentityEncoding
    CurrentAuthenticatedFacts TrustworthyClock SerializedAdmission
    AuthorizationBeforeSend PinnedTLSNoRedirectNoProxy FaithfulEventReporting : Prop) : Prop where
  configuration : ValidatedConfiguration
  identities : InjectiveIdentityEncoding
  authority : CurrentAuthenticatedFacts
  clock : TrustworthyClock
  admission : SerializedAdmission
  ordering : AuthorizationBeforeSend
  transport : PinnedTLSNoRedirectNoProxy
  events : FaithfulEventReporting

end Ral.ClientPolicyData
