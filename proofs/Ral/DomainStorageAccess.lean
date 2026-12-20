import Ral.StorageAccessData

namespace Ral.DomainStorageAccess
open DomainStorage (Verified Slots slot slots Bytes)
open DomainStorage.Verified
open Library hiding add length append drop

private def old : Verified CoreInput State := fst
private def req : Verified CoreInput Request := snd.andThen fst
private def s (i : Nat) : Verified CoreInput BinaryNatural.type := old.andThen (fst.andThen (select 18 i))
private def r (i : Nat) : Verified CoreInput BinaryNatural.type := req.andThen (fst.andThen (select 14 i))
def textAt : (n i : Nat) → Verified (Texts n) Bytes
  | 0, _ => constant (Library.sequence [])
  | _ + 1, 0 => fst
  | n + 1, i + 1 => snd.andThen (textAt n i)

theorem textAt_model (n i : Nat) (x : Checked (Texts n)) :
    (textAt n i).model x = text x i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i x.parts.2

def textRecord (n : Nat) (fields : Nat → Verified a Bytes) : Verified a (Texts n) :=
  match n with
  | 0 => constant .unit
  | n + 1 => pair (fields 0) (textRecord n (fun i => fields (i + 1)))
private def st (i : Nat) : Verified CoreInput Bytes := old.andThen (snd.andThen (textAt 6 i))
private def rt (i : Nat) : Verified CoreInput Bytes := req.andThen (snd.andThen (textAt 8 i))
private def lt (a b : Verified t BinaryNatural.type) := le (add a (nat 1)) b
private def yes : Verified a .boolean := constant (Library.boolean true)
private def all (tests : List (Verified a .boolean)) : Verified a .boolean :=
  tests.foldr both yes
private def textEq (left right : Verified a Bytes) : Verified a .boolean := bytesEq left right
private def update (fields : Nat → Option (Verified CoreInput BinaryNatural.type))
    (value : Option (Verified CoreInput Bytes) := none) : Verified CoreInput State :=
  pair (record 18 (fun i => (fields i).getD (s i)))
    (textRecord 6 (fun i => if i = 5 then value.getD (st i) else st i))
private def emit (code : Nat) (next : Verified CoreInput State := old)
    (receipt : Verified CoreInput BinaryNatural.type := nat 0) : Verified CoreInput CoreResult :=
  pair (constant (.nat code)) (pair receipt next)
private def reject (code : Nat) := emit code
private def require (test : Verified CoreInput .boolean) (code : Nat)
    (next : Verified CoreInput CoreResult) := choose test next (reject code)
private def namespaceMatch : Verified CoreInput .boolean :=
  both (textEq (st 0) (rt 0)) (textEq (st 1) (rt 1))
private def fresh : Verified CoreInput .boolean :=
  all [eq (s 7) (nat 1), eq (s 8) (s 4), lt (r 0) (s 10), lt (r 0) (s 9)]
private def cacheLive : Verified CoreInput .boolean :=
  all [eq (s 7) (nat 1), eq (s 8) (s 4), lt (r 0) (s 10)]
private def flightLive : Verified CoreInput .boolean :=
  all [eq (s 11) (nat 1), eq (s 12) (s 4), lt (r 0) (s 14)]
private def flightOwned : Verified CoreInput .boolean := both flightLive (eq (s 13) (r 10))
private def leaseValid : Verified CoreInput .boolean := both (le (nat 1) (r 12)) (le (r 12) (nat 60))
private def cacheRead : Verified CoreInput CoreResult :=
  choose cacheLive (choose fresh (emit Code.fresh) (emit Code.stale)) (emit Code.miss)
private def claim : Verified CoreInput CoreResult :=
  require leaseValid Code.invalid <|
  choose flightLive (emit Code.follower old (s 14)) <|
  require (either (eq (s 11) (nat 0)) (lt (s 13) (nat maximum))) Code.exhausted <|
  require (le (add (r 0) (r 12)) (nat maximum)) Code.invalid <|
  emit Code.leader (update (fun i =>
    if i = 11 then some (nat 1) else if i = 12 then some (s 4)
    else if i = 13 then some (choose (eq (s 11) (nat 1)) (add (s 13) (nat 1)) (nat 1))
    else if i = 14 then some (add (r 0) (r 12)) else none))
    (choose (eq (s 11) (nat 1)) (add (s 13) (nat 1)) (nat 1))
private def newFresh := add (r 0) (r 8)
private def newStale := add newFresh (r 9)
private def cacheWrite (cas : Bool) : Verified CoreInput CoreResult :=
  require (all [le (nat 1) (r 8), le (r 8) (nat 86400), le (r 9) (nat 86400)]) Code.invalid <|
  require (eq (r 1) (s 4)) Code.generation <|
  require (le newStale (nat maximum)) Code.invalid <|
  require (choose (eq (r 11) (nat 0)) yes flightOwned) Code.flight <|
  require (if cas then both cacheLive (textEq (st 5) (rt 6)) else yes) Code.cas <|
  emit Code.ok (update (fun i =>
    if i = 7 then some (nat 1) else if i = 8 then some (s 4)
    else if i = 9 then some newFresh else if i = 10 then some newStale
    else if i = 14 then some (choose (eq (r 11) (nat 0)) (s 14) (nat 0)) else none)
    (some (rt 5))) newStale

/-- Full current-issuer binding in addition to the externally checked MAC.
History and both optional issuer digests are compared as complete byte strings. -/
def linkBinding : Verified CoreInput .boolean := all [
  eq (r 4) (s 0), eq (r 5) (s 1), eq (r 6) (s 2), eq (r 7) (s 3),
  textEq (rt 0) (st 0), textEq (rt 1) (st 1), textEq (rt 2) (st 2),
  textEq (rt 3) (st 3), textEq (rt 4) (st 4)]
def linkCurrent : Verified CoreInput .boolean :=
  all [eq (r 7) (s 3), eq (r 1) (s 4), lt (r 0) (r 3),
    eq (length (rt 7)) (nat 32)]
def linkOpen : Verified CoreInput CoreResult :=
  require linkCurrent Code.link <|
  require (both (eq (r 2) (s 5)) (eq (s 6) (nat 1))) Code.link <|
  require linkBinding Code.signature <|
  require (snd.andThen snd) Code.signature (emit Code.ok)

private def window : Verified CoreInput BinaryNatural.type :=
  (pair (r 0) (r 12)).andThen (divide.andThen fst)
private def count : Verified CoreInput BinaryNatural.type :=
  choose (both (eq (s 15) (nat 1)) (eq (s 16) window)) (s 17) (nat 0)
private def rateProgram : Verified CoreInput CoreResult :=
  require (all [le (nat 1) (r 13), le (r 13) (nat 1000000),
    le (nat 1) (r 12), le (r 12) (nat 86400)]) Code.invalid <|
  require (lt count (r 13)) Code.limited <|
  emit Code.ok (update (fun i =>
    if i = 15 then some (nat 1) else if i = 16 then some window
    else if i = 17 then some (add count (nat 1)) else none)) window

/-- Validation and conflict precedence follows storage.rs after canonical input
parsing and current authorization. Cache fetch validates its lease even on a hit.
Rate failure leaves the old state, matching transaction rollback. -/
def protocol (op : Operation) : Verified CoreInput CoreResult :=
  require namespaceMatch Code.identity <|
  match op with
  | .linkOpen => linkOpen
  | .linkIssue =>
    require (eq (s 6) (nat 1)) Code.link <|
    require (both (le (nat 1) (r 12)) (le (r 12) (nat 3600))) Code.invalid <|
    require (le (add (r 0) (r 12)) (nat maximum)) Code.invalid <|
    emit Code.ok old (add (r 0) (r 12))
  | .cacheGet => cacheRead
  | .cacheFetch => require leaseValid Code.invalid (choose fresh (emit Code.fresh) claim)
  | .cachePut => cacheWrite false
  | .cacheCas => cacheWrite true
  | .cacheDelete => emit Code.ok (update (fun i => if i = 7 then some (nat 0) else none)
      (some (constant (Library.sequence []))))
  | .cacheInvalidate => require (lt (s 4) (nat maximum)) Code.exhausted
      (emit Code.ok (update (fun i => if i = 4 then some (add (s 4) (nat 1)) else none))
        (add (s 4) (nat 1)))
  | .flightClaim => claim
  | .flightRelease =>
    choose (all [eq (s 11) (nat 1), eq (s 12) (s 4), eq (s 13) (r 10)])
      (emit Code.released (update (fun i => if i = 11 then some (nat 0) else none)))
      (emit Code.notReleased)
  | .rate => rateProgram

private def rightValue (f : Verified a b) : Verified a (.sum .unit b) where
  code := (PureTerm.right (PureTerm.call f.code (PureTerm.ref .zero))).toFunction
  model x := .right (f.model x)
  correct x := by change Checked.right (f.code.meaning x) = _; rw [f.correct]

private def current : Verified Input .boolean :=
  both (fst.andThen ⟨DomainAuthority.authority,
    fun x => Library.boolean (DomainAuthority.permitted x), DomainAuthority.authority_spec⟩)
    (both
      (eq ((fst.andThen (snd.andThen (fst.andThen (fst.andThen (snd.andThen fst))))).andThen authorityNatural)
        (snd.andThen (s 0)))
      (eq ((fst.andThen (snd.andThen (fst.andThen (fst.andThen (snd.andThen snd))))).andThen authorityNatural)
        (snd.andThen (s 1))))

def currentlyAllowed (x : Checked Input) : Bool :=
  DomainAuthority.permitted x.parts.1 &&
    ((x.parts.1.parts.2.parts.1.parts.1.parts.2.parts.1.asNat == number x.parts.2.parts.1 0) &&
     (x.parts.1.parts.2.parts.1.parts.1.parts.2.parts.2.asNat == number x.parts.2.parts.1 1))

theorem current_model (x : Checked Input) :
    current.model x = Library.boolean (currentlyAllowed x) := by
  simp only [current, both, eq, Verified.andThen, Verified.pair, Verified.fst,
    Verified.snd, authorityNatural, s, old, select_model, Checked.parts_pair,
    BinaryNatural.value_encode, DomainAuthority.truth_boolean, currentlyAllowed, number]

def coreTransition (op : Operation) (x : Checked CoreInput) : Checked CoreResult :=
  (protocol op).model x
def transition (op : Operation) (x : Checked Input) : Checked Result :=
  if currentlyAllowed x then .right (coreTransition op x.parts.2) else .left .unit
def guarded (op : Operation) : Verified Input Result :=
  choose current (rightValue (snd.andThen (protocol op))) (constant (.left .unit))
def implementation (op : Operation) : PureFunction Input Result := (guarded op).code

set_option backward.isDefEq.respectTransparency.types false in
theorem implementation_spec (op : Operation) (x : Checked Input) :
    (implementation op).meaning x = transition op x := by
  unfold implementation
  erw [(guarded op).correct]
  simp only [guarded, choose, rightValue, Verified.andThen, snd, constant,
    current_model, DomainAuthority.truth_boolean, transition, coreTransition]

abbrev Implementation := Operation → PureFunction Input Result
def definition : Module.Definition Implementation := ⟨⟨"domain.storage_access", 1⟩, implementation⟩
def specification : Module.Specification Implementation :=
  ⟨definition.identity, fun f => ∀ op x, (f op).meaning x = transition op x⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => implementation_spec⟩
def client : Implementation :=
  (Module.importDefinition definition specification certificate True.intro).val
theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = transition op x :=
  Module.import_sound definition specification certificate True.intro op x
theorem client_executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((client op).steps x + extraSteps) ((client op).cells x + extraCells)
      (client op).code (Environment.empty.cons x) world =
      .success (transition op x) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client op).executes x world

theorem current_denial (op : Operation) (x : Checked Input)
    (denied : DomainAuthority.permitted x.parts.1 = false) :
    (client op).meaning x = .left .unit := by
  rw [client_spec]
  simp [transition, currentlyAllowed, denied]

theorem stale_authority_subject (op : Operation) (x : Checked Input)
    (stale : x.parts.1.parts.2.parts.1.parts.1.parts.2.parts.1.asNat ≠
      number x.parts.2.parts.1 0) :
    (client op).meaning x = .left .unit := by
  rw [client_spec]
  simp [transition, currentlyAllowed, stale]

private theorem choose_state (test : Verified CoreInput .boolean)
    (a b : Verified CoreInput CoreResult) (x : Checked CoreInput) :
    ((choose test a b).model x).parts.2.parts.2 =
      if DomainAuthority.truth (test.model x) then
        (a.model x).parts.2.parts.2 else (b.model x).parts.2.parts.2 := by
  cases h : DomainAuthority.truth (test.model x) <;> simp [choose, h]

/-- Every rejection retains the full state, not merely the count or generation. -/
theorem rejection_unchanged (reason : Nat) (x : Checked CoreInput) :
    ((reject reason).model x).parts.2.parts.2 = x.parts.1 := rfl

/-- Link decisions never mutate any cache, flight, quota or authority observation. -/
theorem linkOpen_preserves (x : Checked CoreInput) :
    (coreTransition .linkOpen x).parts.2.parts.2 = x.parts.1 := by
  simp only [coreTransition, protocol, linkOpen, require, reject, choose_state,
    emit, Verified.pair, constant, old, fst, Checked.parts_pair, ite_self]

private theorem s_model (x : Checked CoreInput) (i : Nat) :
    (s i).model x = BinaryNatural.encode (number x.parts.1 i) := by
  simp only [s, old, Verified.andThen, fst, select_model, number]
private theorem r_model (x : Checked CoreInput) (i : Nat) :
    (r i).model x = BinaryNatural.encode (slot x.parts.2.parts.1.parts.1 i) := by
  simp only [r, req, Verified.andThen, fst, snd, select_model]

attribute [local simp] Checked.parts_pair Checked.asNat_nat

theorem expired_link_rejects (x : Checked CoreInput)
    (expired : slot x.parts.2.parts.1.parts.1 3 ≤ slot x.parts.2.parts.1.parts.1 0) :
    (linkOpen.model x).parts.1.asNat = Code.link := by
  have failed : DomainAuthority.truth (linkCurrent.model x) = false := by
    simp [linkCurrent, all, both, eq, lt, le, add, Verified.andThen,
      Verified.pair, r_model, s_model, nat, constant,
      DomainAuthority.truth_boolean, BinaryNatural.value_encode]
    omega
  simp [linkOpen, require, choose, failed, reject, emit, constant, Verified.pair]

theorem stale_link_generation_rejects (x : Checked CoreInput)
    (stale : slot x.parts.2.parts.1.parts.1 1 ≠ number x.parts.1 4) :
    (linkOpen.model x).parts.1.asNat = Code.link := by
  have failed : DomainAuthority.truth (linkCurrent.model x) = false := by
    simp [linkCurrent, all, both, eq, Verified.andThen, Verified.pair,
      r_model, s_model, nat, constant, DomainAuthority.truth_boolean,
      BinaryNatural.value_encode, stale]
  simp [linkOpen, require, choose, failed, reject, emit, constant, Verified.pair]

theorem wrong_epoch_binding (x : Checked CoreInput)
    (stale : slot x.parts.2.parts.1.parts.1 6 ≠ number x.parts.1 2) :
    DomainAuthority.truth (linkBinding.model x) = false := by
  simp [linkBinding, all, both, eq, Verified.andThen, Verified.pair,
    r_model, s_model, nat, constant, DomainAuthority.truth_boolean,
    BinaryNatural.value_encode, stale]

/-- A stale issuer binding cannot be rescued by an authentic MAC. -/
theorem stale_binding_rejects (x : Checked CoreInput)
    (stale : DomainAuthority.truth (linkBinding.model x) = false) :
    (linkOpen.model x).parts.1.asNat ≠ Code.ok := by
  by_cases h1 : DomainAuthority.truth (linkCurrent.model x) = true <;>
    by_cases h2 : DomainAuthority.truth
      ((both (eq (r 2) (s 5)) (eq (s 6) (nat 1))).model x) = true <;>
    simp [linkOpen, require, choose, h1, h2, stale, reject, emit,
      Verified.pair, constant, Code.ok, Code.link, Code.signature]

theorem rate_window_computed (x : Checked CoreInput) :
    BinaryNatural.value (window.model x) =
      slot x.parts.2.parts.1.parts.1 0 / slot x.parts.2.parts.1.parts.1 12 := by
  change BinaryNatural.value
    (divide.model (.pair ((r 0).model x) ((r 12).model x))).parts.1 = _
  rw [← divide.correct, divide_spec, Checked.parts_pair, BinaryNatural.value_encode]
  simp only [r_model, BinaryNatural.value_encode]

private theorem require_success (test : Verified CoreInput .boolean) (reason : Nat)
    (next : Verified CoreInput CoreResult) (x : Checked CoreInput)
    (nonzero : reason ≠ Code.ok)
    (accepted : ((require test reason next).model x).parts.1.asNat = Code.ok) :
    DomainAuthority.truth (test.model x) = true ∧
      (require test reason next).model x = next.model x := by
  by_cases good : DomainAuthority.truth (test.model x) = true
  · exact ⟨good, by simp [require, choose, good]⟩
  · simp [require, choose, good, reject, emit, Verified.pair, constant] at accepted
    exact False.elim (nonzero accepted)

theorem cache_expired_misses (x : Checked CoreInput)
    (expired : number x.parts.1 10 ≤ slot x.parts.2.parts.1.parts.1 0) :
    (cacheRead.model x).parts.1.asNat = Code.miss := by
  have failed : DomainAuthority.truth (cacheLive.model x) = false := by
    simp [cacheLive, all, both, eq, lt, le, add, Verified.andThen,
      Verified.pair, r_model, s_model, nat, constant,
      DomainAuthority.truth_boolean, BinaryNatural.value_encode]
    omega
  simp [cacheRead, choose, failed, emit, Verified.pair, constant]

theorem stale_cache_generation_misses (x : Checked CoreInput)
    (stale : number x.parts.1 8 ≠ number x.parts.1 4) :
    (cacheRead.model x).parts.1.asNat = Code.miss := by
  have failed : DomainAuthority.truth (cacheLive.model x) = false := by
    simp [cacheLive, all, both, eq, Verified.andThen, Verified.pair,
      r_model, s_model, nat, constant, DomainAuthority.truth_boolean,
      BinaryNatural.value_encode, stale]
  simp [cacheRead, choose, failed, emit, Verified.pair, constant]

theorem expired_flight_not_owned (x : Checked CoreInput)
    (expired : number x.parts.1 14 ≤ slot x.parts.2.parts.1.parts.1 0) :
    DomainAuthority.truth (flightOwned.model x) = false := by
  simp [flightOwned, flightLive, all, both, eq, lt, le, add, Verified.andThen,
    Verified.pair, r_model, s_model, nat, constant,
    DomainAuthority.truth_boolean, BinaryNatural.value_encode]
  omega

theorem wrong_flight_token_not_owned (x : Checked CoreInput)
    (wrong : number x.parts.1 13 ≠ slot x.parts.2.parts.1.parts.1 10) :
    DomainAuthority.truth (flightOwned.model x) = false := by
  simp [flightOwned, both, eq, Verified.andThen, Verified.pair, r_model, s_model,
    DomainAuthority.truth_boolean, BinaryNatural.value_encode, wrong]

/-- Rate success proves both the request bound and the incremented count bound,
including window rollover. The window itself is computed by binary division. -/
theorem rate_success_bounded (x : Checked CoreInput)
    (accepted : (rateProgram.model x).parts.1.asNat = Code.ok) :
    number (rateProgram.model x).parts.2.parts.2 17 ≤ slot x.parts.2.parts.1.parts.1 13 ∧
      slot x.parts.2.parts.1.parts.1 13 ≤ 1000000 := by
  unfold rateProgram at accepted ⊢
  obtain ⟨valid, outer⟩ := require_success _ Code.invalid _ x (by decide) accepted
  have acceptedInner := accepted
  rw [outer] at acceptedInner
  obtain ⟨bounded, inner⟩ := require_success _ Code.limited _ x (by decide) acceptedInner
  have limitBound : slot x.parts.2.parts.1.parts.1 13 ≤ 1000000 := by
    have bounds := valid
    simp [all, yes, both, le, Verified.andThen, Verified.pair, r_model, nat, constant,
      DomainAuthority.truth_boolean, BinaryNatural.value_encode] at bounds
    exact bounds.2.1
  have countBound : BinaryNatural.value (count.model x) + 1 ≤ slot x.parts.2.parts.1.parts.1 13 := by
    simpa [lt, le, add, Verified.andThen, Verified.pair, r_model, nat, constant,
      DomainAuthority.truth_boolean, BinaryNatural.value_encode] using bounded
  constructor
  · rw [outer, inner]
    change BinaryNatural.value ((add count (nat 1)).model x) ≤
      slot x.parts.2.parts.1.parts.1 13
    simpa only [add, Verified.andThen, Verified.pair, Checked.parts_pair,
      nat, constant, BinaryNatural.value_encode] using countBound
  · exact limitBound

private theorem all_model (tests : List (Verified a .boolean)) (x : Checked a) :
    DomainAuthority.truth ((all tests).model x) =
      tests.all (fun test => DomainAuthority.truth (test.model x)) := by
  induction tests with
  | nil => rfl
  | cons head tail ih =>
    change DomainAuthority.truth ((both head (all tail)).model x) =
      (DomainAuthority.truth (head.model x) &&
        tail.all (fun test => DomainAuthority.truth (test.model x)))
    simp only [both, Verified.andThen, Verified.pair, Checked.parts_pair,
      DomainAuthority.truth_boolean]
    rw [ih]

/-- Admission entails exact equality of every numeric and byte issuer field.
In particular, changing only the last byte of a bearer/capability/history fails. -/
theorem admitted_full_binding (x : Checked CoreInput)
    (accepted : (linkOpen.model x).parts.1.asNat = Code.ok) :
    slot x.parts.2.parts.1.parts.1 4 = number x.parts.1 0 ∧
    slot x.parts.2.parts.1.parts.1 5 = number x.parts.1 1 ∧
    slot x.parts.2.parts.1.parts.1 6 = number x.parts.1 2 ∧
    slot x.parts.2.parts.1.parts.1 7 = number x.parts.1 3 ∧
    text x.parts.2.parts.1.parts.2 0 = text x.parts.1.parts.2 0 ∧
    text x.parts.2.parts.1.parts.2 1 = text x.parts.1.parts.2 1 ∧
    text x.parts.2.parts.1.parts.2 2 = text x.parts.1.parts.2 2 ∧
    text x.parts.2.parts.1.parts.2 3 = text x.parts.1.parts.2 3 ∧
    text x.parts.2.parts.1.parts.2 4 = text x.parts.1.parts.2 4 := by
  unfold linkOpen at accepted
  obtain ⟨_, firstGuard⟩ := require_success _ Code.link _ x (by decide) accepted
  rw [firstGuard] at accepted
  obtain ⟨_, secondGuard⟩ := require_success _ Code.link _ x (by decide) accepted
  rw [secondGuard] at accepted
  obtain ⟨binding, _⟩ := require_success _ Code.signature _ x (by decide) accepted
  simp only [linkBinding, all_model, List.all_cons, List.all_nil] at binding
  simpa [eq, textEq, bytesEq,
    Verified.andThen, Verified.pair, r_model, s_model, st, rt, old, req,
    fst, snd, textAt_model, constant, DomainAuthority.truth_boolean,
    BinaryNatural.value_encode] using binding

/-- The original seven-field law follows from actual admission. The supplied
history encoding may be any deterministic encoding: full byte equality was
already proved, and no converse/injectivity shortcut is used in this projection. -/
theorem admitted_original_link (x : Checked CoreInput)
    (historyEncoding : Checked Bytes → Nat)
    (accepted : (linkOpen.model x).parts.1.asNat = Code.ok) :
    Storage.linkAllowed
      ⟨slot x.parts.2.parts.1.parts.1 4, slot x.parts.2.parts.1.parts.1 5,
       slot x.parts.2.parts.1.parts.1 6, slot x.parts.2.parts.1.parts.1 2,
       slot x.parts.2.parts.1.parts.1 1,
       historyEncoding (text x.parts.2.parts.1.parts.2 2),
       slot x.parts.2.parts.1.parts.1 3⟩
      (number x.parts.1 0) (number x.parts.1 1) (number x.parts.1 2)
      (number x.parts.1 5) (number x.parts.1 4)
      (historyEncoding (text x.parts.1.parts.2 2)) (slot x.parts.2.parts.1.parts.1 0) := by
  have binding := admitted_full_binding x accepted
  unfold linkOpen at accepted
  obtain ⟨live, firstGuard⟩ := require_success _ Code.link _ x (by decide) accepted
  rw [firstGuard] at accepted
  obtain ⟨version, _⟩ := require_success _ Code.link _ x (by decide) accepted
  simp [linkCurrent, all, yes, both, eq, lt, le, add, Verified.andThen,
    Verified.pair, r_model, s_model, nat, constant,
    DomainAuthority.truth_boolean, BinaryNatural.value_encode] at live
  simp [both, eq, Verified.andThen, Verified.pair, r_model, s_model,
    nat, constant, DomainAuthority.truth_boolean, BinaryNatural.value_encode] at version
  refine ⟨binding.1, binding.2.1, binding.2.2.1, version.1, live.2.1,
    congrArg historyEncoding binding.2.2.2.2.2.2.1, ?_⟩
  change slot x.parts.2.parts.1.parts.1 0 < slot x.parts.2.parts.1.parts.1 3
  omega

end Ral.DomainStorageAccess
