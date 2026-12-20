import Ral.ResourceOwnershipData
import Ral.EffectPermissions
import Ral.PureWorld
import Ral.RuntimeEffectContracts
import Ral.AtomicPreparation

namespace Ral.ResourceOwnership
open Library PolicyConstruction PolicyConstruction.Calculation ProtocolData
set_option backward.isDefEq.respectTransparency.types false

private def addB (x y : Calculation context Number) : Calculation context Number :=
  ⟨PureTerm.call BinaryNaturalAdd.add (PureTerm.pair x.term y.term),
    fun e => BinaryNatural.encode (BinaryNatural.value (x.model e) + BinaryNatural.value (y.model e)), by
      intro e
      simp only [PureTerm.call_value, PureTerm.pair_value, x.agrees, y.agrees,
        BinaryNaturalAdd.add_checked]⟩
private def subB (x y : Calculation context Number) : Calculation context Number :=
  ⟨PureTerm.call BinaryNaturalSubtract.subtract (PureTerm.pair x.term y.term),
    fun e => BinaryNatural.encode (BinaryNatural.value (x.model e) - BinaryNatural.value (y.model e)), by
      intro e
      simp only [PureTerm.call_value, PureTerm.pair_value, x.agrees, y.agrees,
        BinaryNaturalSubtract.subtract_checked]⟩
private def eqB (x y : Calculation context Number) : Calculation context .boolean :=
  ⟨(conjunction (le x y) (le y x)).term,
    fun e => boolean (decide (BinaryNatural.value (x.model e) = BinaryNatural.value (y.model e))), by
      intro e
      rw [(conjunction (le x y) (le y x)).agrees]
      simp only [conjunction, le, DomainAuthority.truth_boolean]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega⟩
private def different : Calculation [.product Number Number] .boolean :=
  let x := inputVar (a := .product Number Number) .zero
  negation (eqB x.fst x.snd)
private theorem different_spec (a b : Checked Number) :
    different.function.meaning (.pair a b) =
      boolean (decide (BinaryNatural.value a ≠ BinaryNatural.value b)) := by
  simp [function_spec, different, negation, eqB, conjunction, le, fst, snd,
    inputVar, Environment.cons, DomainAuthority.truth_boolean, Checked.parts_pair]
private def removeLoans := RetentionData.filterWith different.function
private def absentLoans := RetentionData.allWith different.function
private theorem removeLoans_spec (token : Nat) (loans : List Nat) :
    removeLoans.meaning (.pair (BinaryNatural.encode token)
      (sequence (loans.map BinaryNatural.encode))) =
    sequence ((loans.filter (fun t => t != token)).map BinaryNatural.encode) := by
  rw [removeLoans, RetentionData.filterWith_spec _ _ different_spec]
  simp only [Checked.parts_pair, sequenceValues_sequence, BinaryNatural.value_encode]
  congr 1
  induction loans with
  | nil => rfl
  | cons a rest ih =>
    have comparison : decide (token ≠ a) = (a != token) := by
      by_cases h : token = a
      · subst a; simp
      · have reverse : a ≠ token := Ne.symm h
        simp [h, reverse]
    simp only [List.map_cons, List.filter_cons, BinaryNatural.value_encode, comparison]
    cases h : (a != token) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, List.map_cons, ih]
private theorem absentLoans_spec (token : Nat) (loans : List Nat) :
    absentLoans.meaning (.pair (BinaryNatural.encode token)
      (sequence (loans.map BinaryNatural.encode))) = boolean (decide (token ∉ loans)) := by
  rw [absentLoans, RetentionData.allWith_spec _ _ different_spec]
  simp only [Checked.parts_pair, sequenceValues_sequence, BinaryNatural.value_encode]
  congr 1
  induction loans with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.all_cons, BinaryNatural.value_encode, ih]
    by_cases h : token = a <;> simp [h]
private def consLoan (x : Calculation context Number) (xs : Calculation context (.list Number)) :
    Calculation context (.list Number) :=
  ⟨Library.sequenceCons x.term xs.term,
    fun env => sequence (x.model env :: sequenceValues (xs.model env)), by
      intro env
      simp only [Library.sequenceCons_value, x.agrees, xs.agrees, sequence, sequence_sequenceValues]⟩
private def pack (owner epoch : Calculation context Number) (loan : Calculation context (.list Number))
    (mode : Calculation context .nat)
    (cap read pending accepted : Calculation context Number) (status : Calculation context .nat) :=
  tuple owner (tuple epoch (tuple loan (tuple mode (tuple cap
    (tuple read (tuple pending (tuple accepted status)))))))

/- Rewrite only semantic projections. Unfolding entire Calculation structures
   also traverses binary arithmetic code/proof fields and is unnecessary. -/
private theorem m_input (v : Var context a) (e : Environment context) :
    (inputVar v).model e = e v := rfl
private theorem m_constant (v : Checked a) (e : Environment context) :
    (constant v).model e = v := rfl
private theorem m_natural (n : Nat) (e : Environment context) :
    (natural n).model e = Checked.nat n := rfl
private theorem m_binary (n : Nat) (e : Environment context) :
    (binary n).model e = BinaryNatural.encode n := rfl
private theorem m_flag (b : Bool) (e : Environment context) :
    (flag b).model e = boolean b := rfl
private theorem m_tuple (x : Calculation context a) (y : Calculation context b) (e : Environment context) :
    (tuple x y).model e = Checked.pair (x.model e) (y.model e) := rfl
private theorem m_fst (x : Calculation context (.product a b)) (e : Environment context) :
    x.fst.model e = (x.model e).parts.1 := rfl
private theorem m_snd (x : Calculation context (.product a b)) (e : Environment context) :
    x.snd.model e = (x.model e).parts.2 := rfl
private theorem m_choose (b : Calculation context .boolean) (x y : Calculation context a)
    (e : Environment context) :
    (choose b x y).model e = if DomainAuthority.truth (b.model e) then x.model e else y.model e := rfl
private theorem m_and (x y : Calculation context .boolean) (e : Environment context) :
    (conjunction x y).model e =
      boolean (DomainAuthority.truth (x.model e) && DomainAuthority.truth (y.model e)) := rfl
private theorem m_or (x y : Calculation context .boolean) (e : Environment context) :
    (disjunction x y).model e =
      boolean (DomainAuthority.truth (x.model e) || DomainAuthority.truth (y.model e)) := rfl
private theorem m_not (x : Calculation context .boolean) (e : Environment context) :
    (negation x).model e = boolean (!DomainAuthority.truth (x.model e)) := rfl
private theorem m_equal (x y : Calculation context .nat) (e : Environment context) :
    (equalNat x y).model e = boolean ((x.model e).asNat == (y.model e).asNat) := rfl
private theorem m_atMost (x y : Calculation context .nat) (e : Environment context) :
    (atMost x y).model e = boolean (decide ((x.model e).asNat ≤ (y.model e).asNat)) := rfl
private theorem m_eqB (x y : Calculation context Number) (e : Environment context) :
    (eqB x y).model e =
      boolean (decide (BinaryNatural.value (x.model e) = BinaryNatural.value (y.model e))) := rfl
private theorem m_le (x y : Calculation context Number) (e : Environment context) :
    (le x y).model e =
      boolean (decide (BinaryNatural.value (x.model e) ≤ BinaryNatural.value (y.model e))) := rfl
private theorem m_add (x y : Calculation context Number) (e : Environment context) :
    (addB x y).model e =
      BinaryNatural.encode (BinaryNatural.value (x.model e) + BinaryNatural.value (y.model e)) := rfl
private theorem m_sub (x y : Calculation context Number) (e : Environment context) :
    (subB x y).model e =
      BinaryNatural.encode (BinaryNatural.value (x.model e) - BinaryNatural.value (y.model e)) := rfl
private theorem m_invoke (f : PureFunction a b) (x : Calculation context a) (e : Environment context) :
    (invoke f x).model e = f.meaning (x.model e) := rfl
private theorem m_size (x : Calculation context (.list a)) (e : Environment context) :
    (size x).model e = BinaryNatural.encode (sequenceValues (x.model e)).length := rfl
private theorem m_cons (x : Calculation context Number) (xs : Calculation context (.list Number))
    (e : Environment context) :
    (consLoan x xs).model e = sequence (x.model e :: sequenceValues (xs.model e)) := rfl
private theorem m_pack (o ep : Calculation context Number) (loans : Calculation context (.list Number))
    (mode : Calculation context .nat) (cap r p a : Calculation context Number)
    (status : Calculation context .nat) (e : Environment context) :
    (pack o ep loans mode cap r p a status).model e =
      Checked.pair (o.model e) (.pair (ep.model e) (.pair (loans.model e) (.pair (mode.model e)
        (.pair (cap.model e) (.pair (r.model e) (.pair (p.model e) (.pair (a.model e) (status.model e)))))))) := rfl

def calculation (op : Operation) : Calculation [Input] Result :=
  let x := inputVar (a := Input) .zero
  let s := x.fst
  let token := x.snd.fst
  let amount := x.snd.snd
  let owner := s.fst
  let epoch := s.snd.fst
  let loan := s.snd.snd.fst
  let mode := s.snd.snd.snd.fst
  let p := s.snd.snd.snd.snd
  let cap := p.fst
  let read := p.snd.fst
  let pending := p.snd.snd.fst
  let accepted := p.snd.snd.snd.fst
  let status := p.snd.snd.snd.snd
  let fresh := addB epoch (binary 1)
  let original := pack owner epoch loan mode cap read pending accepted status
  let fail := fun n => tuple (natural n) original
  let ok := fun next => tuple (natural 0) next
  let owned := conjunction (eqB token owner) (equalNat mode (natural 0))
  let borrowed := conjunction (negation (invoke absentLoans (tuple token loan)))
    (disjunction (equalNat mode (natural 1)) (equalNat mode (natural 2)))
  let setStatus := fun tag => ok (pack owner epoch loan mode cap read pending accepted (natural tag))
  let active := disjunction (equalNat status (natural 1)) (equalNat status (natural 2))
  let finish := fun tag => choose (equalNat status (natural 2))
    (choose (eqB pending (binary 0)) (setStatus tag) (fail 8)) (fail 7)
  let terminate := fun tag => choose active (setStatus tag) (fail 9)
  let body := match op with
  | .move => choose owned (ok (pack fresh fresh loan mode cap read pending accepted status)) (fail 20)
  | .shared => choose (conjunction (eqB token owner)
      (disjunction (equalNat mode (natural 0)) (equalNat mode (natural 1))))
      (ok (pack owner fresh (consLoan fresh loan) (natural 1) cap read pending accepted status)) (fail 20)
  | .mutable => choose owned
      (ok (pack owner fresh (consLoan fresh (constant (sequence [])))
        (natural 2) cap read pending accepted status)) (fail 20)
  | .release =>
    let remaining := invoke removeLoans (tuple token loan)
    choose borrowed
      (choose (eqB (size remaining) (binary 0))
        (ok (pack fresh fresh (constant (sequence [])) (natural 0) cap read pending accepted status))
        (ok (pack owner epoch remaining mode cap read pending accepted status))) (fail 20)
  | .inspect => choose (disjunction borrowed (conjunction (eqB token owner)
      (disjunction (equalNat mode (natural 0)) (equalNat mode (natural 1))))) (ok original) (fail 20)
  | .stream operation =>
    let writable := disjunction owned (conjunction (negation (invoke absentLoans (tuple token loan)))
      (conjunction (equalNat mode (natural 2)) (flag (decide (mutableOperation operation)))))
    let body := match operation with
      | .open => choose (equalNat status (natural 0)) (setStatus 1) (fail 1)
      | .read => choose (equalNat status (natural 1))
          (choose (eqB pending (binary 0))
            (choose (eqB amount (binary 0)) (setStatus 2)
              (ok (pack owner epoch loan mode cap (addB read amount)
                (addB pending amount) accepted status))) (fail 3)) (fail 2)
      | .accept => choose active
          (choose (eqB pending (binary 0)) (fail 5)
            (choose (eqB amount (binary 0)) (setStatus 8)
              (choose (le amount pending)
                (ok (pack owner epoch loan mode cap read (subB pending amount)
                  (addB accepted amount) status)) (fail 6)))) (fail 4)
      | .flushSuccess => finish 3
      | .flushFailure => finish 5
      | .cancel => terminate 4
      | .sourceFailure | .sinkFailure => terminate 5
      | .sinkUnknown | .transportClosed => terminate 6
      | .close => choose (disjunction (equalNat status (natural 0)) active) (setStatus 7) (fail 9)
    choose writable
      (choose (conjunction (flag (decide (operation = .read))) (negation (le amount cap))) (fail 22) body)
      (fail 20)
  choose (atMost (natural 3) status) (fail 23) body

def implementation (op : Operation) : PureFunction Input Result := (calculation op).function

private theorem streamResult_ite (s : StateModel) (p : Prop) [Decidable p]
    (yes no : DomainStream.Outcome) :
    streamResult s (if p then yes else no) =
      if p then streamResult s yes else streamResult s no := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]
private theorem streamResult_rejected (s : StateModel) (reason : Nat)
    (stream : DomainStream.Snapshot) :
    streamResult s (.rejected reason stream) = (reason + 1, s) := rfl
private theorem streamResult_advanced (s : StateModel) (stream : DomainStream.Snapshot) :
    streamResult s (.advanced stream) = (0, {s with stream}) := rfl
private theorem encodeResult_ite (p : Prop) [Decidable p] (yes no : Nat × StateModel) :
    encodeResult (if p then yes else no) =
      if p then encodeResult yes else encodeResult no := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]
private theorem encodeResult_pair (reason : Nat) (s : StateModel) :
    encodeResult (reason, s) = Checked.pair (.nat reason) (encode s) := rfl

/-- Binary accounting refines exactly the preexisting stream transition, including
    WriteZero, cancellation, EOF-before-flush, BrokenPipe failure and UNKNOWN. -/
theorem implementation_spec (op : Operation) (s : StateModel) (token amount : Nat) :
    (implementation op).meaning (.pair (encode s)
      (.pair (BinaryNatural.encode token) (BinaryNatural.encode amount))) =
    encodeResult (transition op s token amount) := by
  rw [implementation, function_spec]
  cases op with
  | stream operation =>
    cases operation <;>
      simp only [calculation, m_input, m_constant, m_natural, m_binary, m_flag, m_tuple,
        m_fst, m_snd, m_choose, m_and, m_or, m_not, m_equal, m_atMost, m_eqB, m_le,
        m_add, m_sub, m_invoke, m_size, m_cons, m_pack, encode,
        DomainAuthority.truth_boolean, BinaryNatural.value_encode, Environment.cons,
        Checked.parts_pair, Checked.asNat_nat, absentLoans_spec]
    all_goals simp only [transition, mutableOperation, DomainStream.transition, DomainStream.terminate,
      DomainStream.active, DomainStream.live, streamResult_ite, streamResult_rejected,
      streamResult_advanced, encodeResult_ite, encodeResult_pair]
    all_goals simp [encode, DomainStream.notAcquired, DomainStream.notOpen,
      DomainStream.pendingInput, DomainStream.notWritable, DomainStream.noPending,
      DomainStream.overAcceptance, DomainStream.notEOF, DomainStream.notDrained, DomainStream.notLive]
  | _ =>
    simp only [calculation, m_input, m_constant, m_natural, m_binary, m_flag, m_tuple,
      m_fst, m_snd, m_choose, m_and, m_or, m_not, m_equal, m_atMost, m_eqB, m_le,
      m_add, m_sub, m_invoke, m_size, m_cons, m_pack, encode,
      DomainAuthority.truth_boolean, BinaryNatural.value_encode, Environment.cons,
      Checked.parts_pair, Checked.asNat_nat, absentLoans_spec, removeLoans_spec, sequenceValues_sequence]
    all_goals simp only [transition, encodeResult_ite, encodeResult_pair]
    all_goals simp [encode, fresh, or_comm]

theorem terminal_refuses (op : Operation) (s : StateModel) (t n : Nat)
    (terminal : 3 ≤ s.stream.status) : transition op s t n = (23, s) := by
  simp [transition, terminal]

theorem stale_refuses (op : Operation) (s : StateModel) (t n : Nat)
    (owner : t ≠ s.owner) (loan : t ∉ s.loans) :
    (transition op s t n).2 = s := by
  cases op <;> simp [transition, owner, loan] <;> split <;> rfl

theorem move_invalidates (s : StateModel) (n : Nat) (valid : Valid s)
    (live : ¬ 3 ≤ s.stream.status) (free : s.mode = 0) :
    transition .move s s.owner n = (0, {s with owner := fresh s, epoch := fresh s}) ∧
    s.owner ≠ fresh s := by
  constructor
  · simp [transition, live, free]
  · unfold Valid at valid; unfold fresh; omega

theorem shared_blocks_mutation (s : StateModel) (op : DomainStream.Operation) (t n : Nat)
    (shared : s.mode = 1) : (transition (.stream op) s t n).2 = s := by
  simp [transition, shared]; split <;> rfl

theorem loan_blocks_move (s : StateModel) (t n : Nat) (loan : s.mode ≠ 0) :
    (transition .move s t n).2 = s := by
  simp [transition, loan]; split <;> rfl

theorem release_restores (s : StateModel) (t n : Nat) (live : ¬ 3 ≤ s.stream.status)
    (loan : s.mode = 1 ∨ s.mode = 2) (present : t ∈ s.loans)
    (last : s.loans.filter (fun x => x != t) = []) :
    transition .release s t n =
      (0, {s with owner := fresh s, epoch := fresh s, loans := [], mode := 0}) := by
  simp [transition, live, loan, present, last]

theorem release_preserves_other (s : StateModel) (t other n : Nat)
    (live : ¬ 3 ≤ s.stream.status) (shared : s.mode = 1)
    (present : t ∈ s.loans) (remaining : other ∈ s.loans) (distinct : other ≠ t) :
    other ∈ (transition .release s t n).2.loans ∧
      (transition .release s t n).2.mode = 1 := by
  have member : other ∈ s.loans.filter (fun x => x != t) := by simp [remaining, distinct]
  have nonempty : s.loans.filter (fun x => x != t) ≠ [] := by
    intro h; rw [h] at member; simp at member
  simp [transition, live, shared, present, nonempty, member]

private theorem stream_pending_bound (op : DomainStream.Operation)
    (s : DomainStream.Snapshot) (n cap : Nat)
    (old : s.pending ≤ cap) (incoming : op = .read → n ≤ cap) :
    (DomainStream.transition op s n).snapshot.pending ≤ cap := by
  cases op <;> dsimp only [DomainStream.transition, DomainStream.terminate]
  all_goals repeat' split
  all_goals simp_all [DomainStream.Outcome.snapshot]
  all_goals omega

theorem transition_valid (op : Operation) (s : StateModel) (t n : Nat) (valid : Valid s) :
    Valid (transition op s t n).2 := by
  by_cases terminal : 3 ≤ s.stream.status
  · rw [terminal_refuses op s t n terminal]
    exact valid
  rcases valid with ⟨ho, hl, hc, hs⟩
  have old : Valid s := ⟨ho, hl, hc, hs⟩
  have ho' : s.owner ≤ fresh s := Nat.le_trans ho (by unfold fresh; omega)
  have hl' : ∀ x ∈ s.loans, x ≤ fresh s :=
    fun x h => Nat.le_trans (hl x h) (by unfold fresh; omega)
  cases op with
  | move =>
    simp only [transition, terminal, ite_false]
    split
    · exact ⟨Nat.le_refl _, hl', hc, hs⟩
    · exact old
  | shared =>
    simp only [transition, terminal, ite_false]
    split
    · refine ⟨ho', ?_, hc, hs⟩
      intro x member
      rcases List.mem_cons.mp member with same | member
      · subst x; exact Nat.le_refl _
      · exact hl' x member
    · exact old
  | mutable =>
    simp only [transition, terminal, ite_false]
    split
    · refine ⟨ho', ?_, hc, hs⟩
      intro x member
      have same : x = fresh s := by simpa using member
      subst x; exact Nat.le_refl _
    · exact old
  | release =>
    simp only [transition, terminal, ite_false]
    split
    · split
      · exact ⟨Nat.le_refl _, (fun _ h => by cases h), hc, hs⟩
      · exact ⟨ho, fun x h => hl x (List.mem_filter.mp h).1, hc, hs⟩
    · exact old
  | inspect =>
    simp only [transition, terminal, ite_false]
    split <;> exact old
  | stream operation =>
    simp only [transition, terminal, ite_false]
    split
    · split
      · exact old
      · rename_i permitted room
        have incoming : operation = .read → n ≤ s.capacity := by
          intro same
          have bound : ¬ s.capacity < n := fun h => room ⟨same, h⟩
          omega
        have bound := stream_pending_bound operation s.stream n s.capacity hc incoming
        have conserved := DomainStream.conservation operation s.stream n hs
        cases result : DomainStream.transition operation s.stream n with
        | rejected reason unchanged =>
          exact old
        | advanced next =>
          rw [result] at bound conserved
          exact ⟨ho, hl, bound, conserved⟩
    · exact old

/-- Releasing one token cannot leave an escaped alias authorized. -/
theorem released_token_absent (s : StateModel) (t n : Nat)
    (live : ¬ 3 ≤ s.stream.status) (present : t ∈ s.loans)
    (mode : s.mode = 1 ∨ s.mode = 2) :
    t ∉ (transition .release s t n).2.loans := by
  simp only [transition, live, ite_false, present, mode, and_self, ite_true]
  split <;> simp

/-- Lifetime identifiers are never reused, including after the final borrower ends. -/
theorem epoch_monotone (op : Operation) (s : StateModel) (t n : Nat) :
    s.epoch ≤ (transition op s t n).2.epoch := by
  cases op with
  | stream operation =>
    simp only [transition]
    repeat' split
    all_goals try omega
    all_goals cases DomainStream.transition operation s.stream n <;> exact Nat.le_refl _
  | _ =>
    simp only [transition]
    all_goals repeat' split
    all_goals simp [fresh]

def packet (op : Operation) : PureFunction Input (.product State .nat) :=
  (PureTerm.bind (PureTerm.call (implementation op) (PureTerm.ref .zero))
    (PureTerm.pair (PureTerm.second (PureTerm.ref .zero))
      (PureTerm.first (PureTerm.ref .zero)))).toFunction

theorem packet_spec (op : Operation) (s : StateModel) (t n : Nat) :
    (packet op).meaning (.pair (encode s) (.pair (BinaryNatural.encode t) (BinaryNatural.encode n))) =
    .pair (encode (transition op s t n).2) (.nat (transition op s t n).1) := by
  simp only [packet, PureTerm.toFunction_meaning, PureTerm.bind_value,
    PureTerm.call_value, PureTerm.ref_value, Environment.cons, implementation_spec,
    PureTerm.pair_value, PureTerm.first_value, PureTerm.second_value, encodeResult, Checked.parts_pair]

/-- Actual state and effects publication updates one authority slot after complete preparation.
    The CLI checks the syntactic effect predicate, not a caller validity bit. -/
def publication (op : Operation)
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (packet op).code) = true) :
    Term [State, .product Number Number] event [] .nat :=
  AtomicPreparation.code (packet op) allowed

theorem publication_executes (op : Operation)
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (packet op).code) = true)
    (world : World [State, .product Number Number] event) (extraSteps extraCells : Nat) :
    evaluate ((packet op).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((packet op).cells (AtomicPreparation.input world) + 14 + extraCells)
      (publication op allowed) Environment.empty world =
      .success ((packet op).meaning (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world ((packet op).meaning (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells :=
  AtomicPreparation.executes _ allowed world extraSteps extraCells

theorem publication_before_put (op : Operation)
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (packet op).code) = true)
    (world : World [State, .product Number Number] event) :
    evaluate ((packet op).steps (AtomicPreparation.input world) + 14)
      ((packet op).cells (AtomicPreparation.input world) + 14)
      (publication op allowed) Environment.empty world = .resource .steps world 0 4 :=
  AtomicPreparation.before_put_exhaustion _ allowed world

theorem publication_after_put (op : Operation)
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (packet op).code) = true)
    (world : World [State, .product Number Number] event) :
    evaluate ((packet op).steps (AtomicPreparation.input world) + 15)
      ((packet op).cells (AtomicPreparation.input world) + 14)
      (publication op allowed) Environment.empty world = .resource .steps
        (AtomicPreparation.commit world ((packet op).meaning (AtomicPreparation.input world)).parts.1) 0 2 :=
  AtomicPreparation.after_put_exhaustion _ allowed world

theorem publication_credit_refusal (op : Operation)
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (packet op).code) = true)
    (world : World [State, .product Number Number] event) :
    evaluate ((packet op).steps (AtomicPreparation.input world) + 19)
      ((packet op).cells (AtomicPreparation.input world) + 11)
      (publication op allowed) Environment.empty world = .resource .cells world 4 1 :=
  AtomicPreparation.publication_credit_refusal _ allowed world

/-- Supported traces use one authentic, serialized authority slot. Lean values
    themselves are duplicable: independently executing two histories for the same
    address violates that explicit premise. No reset operation is admitted.
    The production compiler migration must enforce construction and complete active-role accounting at source. -/
inductive Trace (capacity : Nat) : StateModel → Prop where
  | start (bounded : capacity ≤ 67108864) : Trace capacity (initial capacity)
  | step {s} (prior : Trace capacity s) (op : Operation) (token amount : Nat) :
      Trace capacity (transition op s token amount).2

theorem trace_valid {capacity : Nat} {s : StateModel} (trace : Trace capacity s) : Valid s := by
  induction trace with
  | start bounded => simp [initial, Valid, DomainStream.acquired, DomainStream.conserved]
  | step prior op token amount ih => exact transition_valid op _ token amount ih

theorem trace_capacity {capacity : Nat} {s : StateModel} (trace : Trace capacity s) :
    s.stream.pending ≤ s.capacity := (trace_valid trace).2.2.1

theorem trace_conservation {capacity : Nat} {s : StateModel} (trace : Trace capacity s) :
    s.stream.read = s.stream.pending + s.stream.accepted := (trace_valid trace).2.2.2

theorem capacity_unchanged (op : Operation) (s : StateModel) (t n : Nat) :
    (transition op s t n).2.capacity = s.capacity := by
  cases op with
  | stream operation =>
    simp only [transition]
    repeat' split
    all_goals try rfl
    all_goals cases DomainStream.transition operation s.stream n <;> rfl
  | _ =>
    simp only [transition]
    all_goals repeat' split
    all_goals rfl

theorem trace_production_capacity {capacity : Nat} {s : StateModel} (trace : Trace capacity s) :
    s.capacity = capacity ∧ capacity ≤ 67108864 := by
  induction trace with
  | start bounded => exact ⟨rfl, bounded⟩
  | step prior op token amount ih => exact ⟨(capacity_unchanged _ _ _ _).trans ih.1, ih.2⟩

theorem trace_buffer_bound {capacity : Nat} {s : StateModel} (trace : Trace capacity s) :
    s.stream.pending ≤ 67108864 := by
  have a := trace_capacity trace
  have b := trace_production_capacity trace
  omega

theorem fresh_not_active (s : StateModel) (valid : Valid s) :
    fresh s ≠ s.owner ∧ fresh s ∉ s.loans := by
  constructor
  · have h := valid.1; unfold fresh; omega
  · intro h
    have bound := valid.2.1 (fresh s) h
    unfold fresh at bound
    omega

theorem no_hidden_loans_step (op : Operation) (s : StateModel) (t n : Nat)
    (coherent : s.mode = 0 → s.loans = []) :
    (transition op s t n).2.mode = 0 → (transition op s t n).2.loans = [] := by
  cases op with
  | stream operation =>
    simp only [transition]
    repeat' split
    all_goals try exact coherent
    all_goals cases DomainStream.transition operation s.stream n <;> exact coherent
  | _ =>
    simp only [transition]
    all_goals repeat' split
    all_goals simp_all

theorem trace_no_hidden_loans {capacity : Nat} {s : StateModel} (trace : Trace capacity s) :
    s.mode = 0 → s.loans = [] := by
  induction trace with
  | start bounded => simp [initial]
  | step prior op token amount ih => exact no_hidden_loans_step op _ token amount ih

/-- An exclusive loan in a traced resource is the only outstanding loan.
    Nested calls transfer its token; they do not run another mutable entry. -/
theorem exclusive_singleton_step (op : Operation) (s : StateModel) (t n : Nat)
    (coherent : s.mode = 2 → ∃ token, s.loans = [token]) :
    (transition op s t n).2.mode = 2 →
      ∃ token, (transition op s t n).2.loans = [token] := by
  cases op with
  | stream operation =>
      simp only [transition]
      repeat' split
      all_goals try exact coherent
      all_goals cases DomainStream.transition operation s.stream n <;> exact coherent
  | _ =>
      simp only [transition]
      all_goals repeat' split
      all_goals simp_all [coherent]
      all_goals
        intro exclusive
        obtain ⟨token, sole⟩ := coherent exclusive
        simp_all [sole]

theorem trace_exclusive_singleton {capacity : Nat} {s : StateModel}
    (trace : Trace capacity s) (exclusive : s.mode = 2) :
    ∃ token, s.loans = [token] := by
  induction trace with
  | start bounded => simp [initial] at exclusive
  | step prior op token amount ih =>
      exact exclusive_singleton_step op _ token amount ih exclusive

theorem trace_active_loan_blocks_owner {capacity : Nat} {s : StateModel}
    (trace : Trace capacity s) (active : s.loans ≠ []) :
    (transition .move s s.owner 0).2 = s := by
  apply loan_blocks_move
  intro free
  exact active (trace_no_hidden_loans trace free)

theorem move_stale_owner_refused {capacity : Nat} {s : StateModel}
    (trace : Trace capacity s) (free : s.mode = 0)
    (op : Operation) (amount : Nat) :
    (transition op {s with owner := fresh s, epoch := fresh s} s.owner amount).2 =
      {s with owner := fresh s, epoch := fresh s} := by
  apply stale_refuses
  · exact (fresh_not_active s (trace_valid trace)).1.symm
  · simp [trace_no_hidden_loans trace free]

/-- Fixed domain stream declarations have a stricter bound than core Bytes.
    Their source-only single-borrow/worker-name grammar is not generalized here. -/
def StreamTrace (capacity : Nat) (s : StateModel) : Prop :=
  0 < capacity ∧ capacity ≤ 65536 ∧ Trace capacity s

theorem stream_buffer_bound {capacity : Nat} {s : StateModel} (h : StreamTrace capacity s) :
    s.stream.pending ≤ 65536 := by
  have bound := trace_capacity h.2.2
  have fixed := (trace_production_capacity h.2.2).1
  rcases h with ⟨_, limit, _⟩
  omega

/-- Scope completion consumes every token, including on uncertain I/O failure.
    Source construction must demand this judgement instead of returning a loan. -/
def CompleteScope (capacity : Nat) (s : StateModel) : Prop :=
  Trace capacity s ∧ 3 ≤ s.stream.status
theorem complete_scope_no_use {capacity : Nat} {s : StateModel}
    (complete : CompleteScope capacity s) (op : Operation) (token amount : Nat) :
    transition op s token amount = (23, s) :=
  terminal_refuses op s token amount complete.2

/-- State-and-effects permission interpretation: a suspended exclusive owner has no write
    permission; shared scopes grant two read roles, mutable scopes only one writer.
    Copies of a token do not create additional independently compatible writers. -/
def ownerPermission (address : Nat) (mode : Nat) : Native.Effects.Permissions :=
  if mode = 0 then ⟨[], [address], false⟩ else
  if mode = 1 then ⟨[address], [], false⟩ else ⟨[], [], false⟩
def borrowerPermission (address : Nat) (mode : Nat) : Native.Effects.Permissions :=
  if mode = 1 then ⟨[address], [], false⟩ else
  if mode = 2 then ⟨[], [address], false⟩ else ⟨[], [], false⟩

theorem scope_compatible (address mode : Nat) :
    Native.Effects.compatible (ownerPermission address mode) (borrowerPermission address mode) = true := by
  by_cases h0 : mode = 0 <;> by_cases h1 : mode = 1 <;> by_cases h2 : mode = 2 <;>
    simp_all [ownerPermission, borrowerPermission, Native.Effects.compatible, Native.Effects.readAllowed]

theorem aliases_not_independent_writers (address : Nat) :
    Native.Effects.compatible (ownerPermission address 0) (ownerPermission address 0) = false := by
  simp [ownerPermission, Native.Effects.compatible, Native.Effects.readAllowed]

theorem scoped_execution_frame (address mode steps cells : Nat) (code : Native.Code)
    (env : List Value) (world : Native.World)
    (allowed : Native.Effects.codeAllowed (borrowerPermission address mode) code = true) :
    Native.Effects.WorldSafe (borrowerPermission address mode) world
      (Native.Effects.outcomeWorld (Native.evaluate steps cells code env world)) :=
  Native.Effects.evaluate_safe _ _ _ _ _ _ allowed

abbrev Implementation := Operation → PureFunction Input Result
def definition : Module.Definition Implementation := ⟨⟨"resource-ownership", 1⟩, implementation⟩
def specification : Module.Specification Implementation :=
  ⟨⟨"resource-ownership-exact", 1⟩, fun f => ∀ op s t n,
    (f op).meaning (.pair (encode s) (.pair (BinaryNatural.encode t) (BinaryNatural.encode n))) =
      encodeResult (transition op s t n)⟩
theorem certificate : Module.Certificate True specification definition := ⟨fun _ => implementation_spec⟩
def client := Module.importDefinition definition specification certificate True.intro

end Ral.ResourceOwnership
