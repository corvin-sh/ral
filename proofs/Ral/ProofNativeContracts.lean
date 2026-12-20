namespace Ral.ProofNative.Contracts

abbrev Path := List Nat

/-- Root names and field IDs share the path representation; a write to a path
covers the entire subtree below that path. -/
def prefixB : Path → Path → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && prefixB as bs

/-- Two paths can alias if either is a component prefix of the other. -/
def disjointB (a b : Path) : Bool := !(prefixB a b || prefixB b a)

theorem prefixB_correct (a b : Path) :
    prefixB a b = true ↔ ∃ suffix, a ++ suffix = b := by
  induction a generalizing b with
  | nil =>
      constructor
      · intro _; exact ⟨b, rfl⟩
      · intro _; rfl
  | cons root fields ih =>
      cases b with
      | nil =>
          simp [prefixB]
      | cons other rest =>
          constructor
          · intro h
            have hp : root = other ∧ prefixB fields rest = true := by
              simpa [prefixB, Bool.and_eq_true] using h
            obtain ⟨same, tail⟩ := hp
            subst other
            obtain ⟨suffix, hs⟩ := (ih rest).mp tail
            exact ⟨suffix, by simp [hs]⟩
          · rintro ⟨suffix, hs⟩
            simp only [List.cons_append] at hs
            obtain ⟨same, tail⟩ := List.cons.inj hs
            subst other
            simpa [prefixB] using (ih rest).mpr ⟨suffix, tail⟩

def validFrame (target : Path) (writes : List Path) : Bool :=
  writes.all (disjointB target)

/-- Bindings map an exclusive formal root to the caller's full actual path.
The first binding wins, as in an association list. -/
def rootBinding (root : Nat) : List (Nat × Path) → Option Path
  | [] => none
  | (name, actual) :: rest =>
      if name == root then some actual else rootBinding root rest

def substitute (bindings : List (Nat × Path)) : Path → Option Path
  | [] => none
  | root :: fields => (rootBinding root bindings).map (· ++ fields)

private def rebased (bindings : List (Nat × Path)) (write : Path) : Path :=
  (substitute bindings write).getD []

/-- Equality checks the full ordered list, including multiplicities. `all`
excludes a missing formal rather than turning it into the default path. -/
def validCall (writes : List Path) (bindings : List (Nat × Path))
    (claimed : List Path) : Bool :=
  bindings.all (fun binding => !binding.2.isEmpty) &&
    writes.all (fun write => (substitute bindings write).isSome) &&
    (claimed == writes.map (rebased bindings))

private theorem all_mem {α : Type} (pred : α → Bool) (xs : List α)
    (h : xs.all pred = true) (x : α) (hx : x ∈ xs) : pred x = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rcases h with ⟨hy, hys⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · exact ih hys hx

private theorem rootBinding_mem (root : Nat) (bindings : List (Nat × Path))
    (actual : Path) (h : rootBinding root bindings = some actual) :
    (root, actual) ∈ bindings := by
  induction bindings with
  | nil => simp [rootBinding] at h
  | cons pair rest ih =>
      obtain ⟨name, path⟩ := pair
      by_cases heq : name = root
      · subst name
        simp [rootBinding] at h
        cases h
        exact List.Mem.head _
      · have hb : (name == root) = false := by simp [heq]
        simp only [rootBinding, hb, Bool.false_eq_true, ite_false] at h
        exact List.Mem.tail _ (ih h)

/-- Successful lookup yields an actual root binding and appends every field,
not just the root. -/
theorem substitute_binding (bindings : List (Nat × Path)) (root : Nat)
    (fields actual : Path) (h : substitute bindings (root :: fields) = some actual) :
    ∃ base, (root, base) ∈ bindings ∧ actual = base ++ fields := by
  simp only [substitute, Option.map_eq_some_iff] at h
  obtain ⟨base, hb, heq⟩ := h
  exact ⟨base, rootBinding_mem root bindings base hb, heq.symm⟩

/-- Each declared formal write is bound and contributes the corresponding
complete actual path to the claimed list. -/
theorem call_write_sound (writes : List Path) (bindings : List (Nat × Path))
    (claimed : List Path) (ok : validCall writes bindings claimed = true)
    (write : Path) (hw : write ∈ writes) :
    ∃ actual, substitute bindings write = some actual ∧ actual ∈ claimed := by
  simp only [validCall, Bool.and_eq_true] at ok
  obtain ⟨⟨_, bound⟩, equality⟩ := ok
  have hs := all_mem (fun p => (substitute bindings p).isSome) writes bound write hw
  cases hsub : substitute bindings write with
  | none => simp [hsub] at hs
  | some actual =>
      have hc : claimed = writes.map (rebased bindings) := by
        simpa using equality
      refine ⟨actual, rfl, ?_⟩
      rw [hc]
      apply List.mem_map.mpr
      exact ⟨write, hw, by simp [rebased, hsub]⟩

/-- Conversely no extra paths occur in the claimed list: every member comes
from one declared formal write with a successful substitution. -/
theorem call_claim_sound (writes : List Path) (bindings : List (Nat × Path))
    (claimed : List Path) (ok : validCall writes bindings claimed = true)
    (actual : Path) (ha : actual ∈ claimed) :
    ∃ write, write ∈ writes ∧ substitute bindings write = some actual := by
  simp only [validCall, Bool.and_eq_true] at ok
  obtain ⟨⟨_, bound⟩, equality⟩ := ok
  have hc : claimed = writes.map (rebased bindings) := by simpa using equality
  rw [hc] at ha
  obtain ⟨write, hw, heq⟩ := List.mem_map.mp ha
  have hs := all_mem (fun p => (substitute bindings p).isSome) writes bound write hw
  cases hsub : substitute bindings write with
  | none => simp [hsub] at hs
  | some path =>
      simp only [rebased, hsub, Option.getD_some] at heq
      exact ⟨write, hw, by simpa [heq] using hsub⟩

/-- An execution can take any finite number of primitive writes from its
summary, including repeated loop writes, branch choices, or a retained prefix
before failure. The primitive premise is about memory only: outside the written
subtree the state is unchanged. No exception/host-I/O claim is implied. -/
abbrev Memory := Path → Nat

inductive Writes (allowed : List Path) : Memory → Memory → Prop where
  | done (state : Memory) : Writes allowed state state
  | step (path : Path) (listed : path ∈ allowed) (before after final : Memory)
      (effect : ∀ q, disjointB q path = true → after q = before q)
      (tail : Writes allowed after final) : Writes allowed before final

/-- Each callee step names a declared formal write and supplies the mapped
actual path; local writes are absent from this exported effect relation. -/
inductive CallWrites (writes : List Path) (bindings : List (Nat × Path)) :
    Memory → Memory → Prop where
  | done (state : Memory) : CallWrites writes bindings state state
  | step (formal actual : Path) (declared : formal ∈ writes)
      (mapped : substitute bindings formal = some actual)
      (before after final : Memory)
      (effect : ∀ q, disjointB q actual = true → after q = before q)
      (tail : CallWrites writes bindings after final) :
      CallWrites writes bindings before final

/-- Substitution transports the actual primitive effects of a callee to
exactly the validated caller summary; a missing binding or extra claimed write
cannot discharge the checker. -/
theorem call_sound (writes : List Path) (bindings : List (Nat × Path))
    (claimed : List Path) (ok : validCall writes bindings claimed = true)
    (before after : Memory) (execution : CallWrites writes bindings before after) :
    Writes claimed before after := by
  induction execution with
  | done state => exact .done state
  | step formal actual declared mapped before middle final effect tail ih =>
      apply Writes.step actual
      · obtain ⟨mappedPath, hm, ha⟩ :=
          call_write_sound writes bindings claimed ok formal declared
        rw [mapped] at hm
        cases hm
        exact ha
      · exact effect
      · exact ih

/-- The frame survives *any* finite execution of allowed effects, whether the
chosen path sequence terminates successfully or stops at a failed prefix. -/
theorem frame_sound (target : Path) (writes : List Path)
    (ok : validFrame target writes = true) (before after : Memory)
    (execution : Writes writes before after) : after target = before target := by
  induction execution with
  | done _ => rfl
  | step path listed first middle final effect tail ih =>
      have hd := all_mem (disjointB target) writes ok path listed
      exact ih.trans (effect target hd)

/-- Export the writes rooted at exclusive formals, keeping their original
order. Writes to locals still participate in the all-writes premise. -/
def exported (roots : List Nat) : Path → Bool
  | [] => false
  | root :: _ => roots.contains root

def validSummary (roots : List Nat) (allWrites claimed : List Path) : Bool :=
  allWrites.all (fun p => !p.isEmpty) &&
    (claimed == allWrites.filter (exported roots))

theorem summary_members (roots : List Nat) (allWrites claimed : List Path)
    (ok : validSummary roots allWrites claimed = true) (path : Path) :
    path ∈ claimed ↔ path ∈ allWrites ∧ exported roots path = true := by
  simp only [validSummary, Bool.and_eq_true] at ok
  have hc : claimed = allWrites.filter (exported roots) := by simpa using ok.2
  rw [hc]
  simp

private theorem local_disjoint (roots : List Nat) (root : Nat) (fields : Path)
    (hr : root ∈ roots) (write : Path)
    (nonempty : (!write.isEmpty) = true) (privateWrite : exported roots write = false) :
    disjointB (root :: fields) write = true := by
  cases write with
  | nil => simp at nonempty
  | cons other suffix =>
      have hne : root ≠ other := by
        intro heq
        subst other
        have hcontains : roots.contains root = true := List.contains_iff_mem.mpr hr
        simp only [exported, hcontains] at privateWrite
        cases privateWrite
      simp [disjointB, prefixB, hne, Ne.symm hne]

/-- Observable state at an exclusive root is preserved when the validated
exported writes avoid the target. An arbitrary run may also write local roots;
the checker forbids empty paths so those writes cannot alias a formal root.
This includes branch choices, loop iterations, and retained failed prefixes. -/
theorem summary_sound (roots : List Nat) (allWrites claimed : List Path)
    (ok : validSummary roots allWrites claimed = true)
    (root : Nat) (fields : Path) (visible : root ∈ roots)
    (frame : validFrame (root :: fields) claimed = true)
    (before after : Memory) (execution : Writes allWrites before after) :
    after (root :: fields) = before (root :: fields) := by
  have nonempty : allWrites.all (fun p => !p.isEmpty) = true := by
    simp only [validSummary, Bool.and_eq_true] at ok
    exact ok.1
  induction execution with
  | done _ => rfl
  | step path listed first middle final effect tail ih =>
      have hn := all_mem (fun p => !p.isEmpty) allWrites nonempty path listed
      have hd : disjointB (root :: fields) path = true := by
        cases hex : exported roots path with
        | true =>
            have hm : path ∈ claimed :=
              (summary_members roots allWrites claimed ok path).mpr ⟨listed, hex⟩
            exact all_mem (disjointB (root :: fields)) claimed frame path hm
        | false =>
            exact local_disjoint roots root fields visible path hn hex
      exact ih.trans (effect (root :: fields) hd)

/-- An execution interleaves individual direct writes with whole callee
prefixes. Both constructors can be repeated or omitted, so a failed prefix
is also an execution. -/
inductive BodyWrites (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) : Memory → Memory → Prop where
  | done (state : Memory) : BodyWrites direct calls state state
  | direct (path : Path) (listed : path ∈ direct) (before after final : Memory)
      (effect : ∀ q, disjointB q path = true → after q = before q)
      (tail : BodyWrites direct calls after final) :
      BodyWrites direct calls before final
  | call (writes : List Path) (bindings : List (Nat × Path))
      (listed : (writes, bindings) ∈ calls) (before after final : Memory)
      (execution : CallWrites writes bindings before after)
      (tail : BodyWrites direct calls after final) :
      BodyWrites direct calls before final

private def bodyEffects (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) : List Path :=
  direct ++ calls.flatMap (fun call => call.1.map (rebased call.2))

/-- Check every declared formal, including writes not exported from the
function, and require every actual and direct write to be nonempty. The
claimed set is exactly the exported substituted effects, independently of
list ordering and multiplicity. -/
def validBody (roots : List Nat) (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) (claimed : List Path) : Bool :=
  direct.all (fun p => !p.isEmpty) &&
    calls.all (fun call =>
      call.2.all (fun binding => !binding.2.isEmpty) &&
        call.1.all (fun write => (substitute call.2 write).isSome)) &&
    let expected := (bodyEffects direct calls).filter (exported roots)
    expected.all (fun p => claimed.contains p) &&
      claimed.all (fun p => expected.contains p)

private theorem body_effect_members (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) (claimed : List Path)
    (roots : List Nat) (ok : validBody roots direct calls claimed = true)
    (path : Path) (hp : path ∈ bodyEffects direct calls)
    (hex : exported roots path = true) : path ∈ claimed := by
  simp only [validBody, Bool.and_eq_true] at ok
  have he := all_mem (fun p => claimed.contains p)
    ((bodyEffects direct calls).filter (exported roots)) ok.2.1 path
    (List.mem_filter.mpr ⟨hp, hex⟩)
  exact List.contains_iff_mem.mp he

/-- At every declared call, no formal write can be skipped by substitution. -/
private theorem body_call_bound (roots : List Nat) (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) (claimed : List Path)
    (ok : validBody roots direct calls claimed = true)
    (writes : List Path) (bindings : List (Nat × Path))
    (hc : (writes, bindings) ∈ calls)
    (formal : Path) (hf : formal ∈ writes) :
    (substitute bindings formal).isSome = true := by
  simp only [validBody, Bool.and_eq_true] at ok
  have hcall := all_mem _ calls ok.1.2 (writes, bindings) hc
  simp only [Bool.and_eq_true] at hcall
  exact all_mem _ writes hcall.2 formal hf

private theorem body_call_nonempty (roots : List Nat) (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) (claimed : List Path)
    (ok : validBody roots direct calls claimed = true)
    (writes : List Path) (bindings : List (Nat × Path))
    (hc : (writes, bindings) ∈ calls)
    (formal actual : Path) (hf : formal ∈ writes)
    (hm : substitute bindings formal = some actual) :
    (!actual.isEmpty) = true := by
  obtain ⟨root, fields, hformal⟩ : ∃ root fields, formal = root :: fields := by
    cases formal with
    | nil =>
        have hb := body_call_bound roots direct calls claimed ok writes bindings hc [] hf
        simp [substitute] at hb
    | cons root fields => exact ⟨root, fields, rfl⟩
  subst formal
  obtain ⟨base, hb, heq⟩ := substitute_binding bindings root fields actual hm
  simp only [validBody, Bool.and_eq_true] at ok
  have hcall := all_mem _ calls ok.1.2 (writes, bindings) hc
  simp only [Bool.and_eq_true] at hcall
  have hbase := all_mem (fun binding => !binding.2.isEmpty) bindings
    hcall.1 (root, base) hb
  simp only at hbase
  rw [heq]
  cases base with
  | nil => simp at hbase
  | cons _ _ => rfl

private theorem body_call_effect (direct : List Path)
    (calls : List (List Path × List (Nat × Path)))
    (writes : List Path) (bindings : List (Nat × Path))
    (hc : (writes, bindings) ∈ calls)
    (formal actual : Path) (hf : formal ∈ writes)
    (hm : substitute bindings formal = some actual) :
    actual ∈ bodyEffects direct calls := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨(writes, bindings), hc, ?_⟩
  apply List.mem_map.mpr
  exact ⟨formal, hf, by simp [rebased, hm]⟩

private theorem body_callee_frame (roots : List Nat) (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) (claimed : List Path)
    (ok : validBody roots direct calls claimed = true)
    (root : Nat) (fields : Path) (visible : root ∈ roots)
    (frame : validFrame (root :: fields) claimed = true)
    (writes : List Path) (bindings : List (Nat × Path))
    (listed : (writes, bindings) ∈ calls)
    (before after : Memory) (execution : CallWrites writes bindings before after) :
    after (root :: fields) = before (root :: fields) := by
  induction execution with
  | done _ => rfl
  | step formal actual declared mapped first middle final effect tail ih =>
      have hn := body_call_nonempty roots direct calls claimed ok
        writes bindings listed formal actual declared mapped
      have hd : disjointB (root :: fields) actual = true := by
        cases hex : exported roots actual with
        | true =>
            have hm := body_effect_members direct calls claimed roots ok actual
              (body_call_effect direct calls writes bindings listed
                formal actual declared mapped) hex
            exact all_mem _ claimed frame actual hm
        | false =>
            exact local_disjoint roots root fields visible actual hn hex
      exact ih.trans (effect (root :: fields) hd)

/-- An exclusive target outside the exact exported set is unchanged by any
interleaving of direct writes and permitted callee prefixes, including
repeated calls and failed prefixes. No flat `Writes` premise is needed. -/
theorem body_sound (roots : List Nat) (direct : List Path)
    (calls : List (List Path × List (Nat × Path))) (claimed : List Path)
    (ok : validBody roots direct calls claimed = true)
    (root : Nat) (fields : Path) (visible : root ∈ roots)
    (frame : validFrame (root :: fields) claimed = true)
    (before after : Memory)
    (execution : BodyWrites direct calls before after) :
    after (root :: fields) = before (root :: fields) := by
  induction execution with
  | done _ => rfl
  | direct path listed first middle final effect tail ih =>
      have hvalid : direct.all (fun p => !p.isEmpty) = true := by
        simp only [validBody, Bool.and_eq_true] at ok
        exact ok.1.1
      have hn := all_mem (fun p => !p.isEmpty) direct hvalid path listed
      have hd : disjointB (root :: fields) path = true := by
        cases hex : exported roots path with
        | true =>
            have hm := body_effect_members direct calls claimed roots ok path
              (List.mem_append.mpr (Or.inl listed)) hex
            exact all_mem _ claimed frame path hm
        | false =>
            exact local_disjoint roots root fields visible path hn hex
      exact ih.trans (effect (root :: fields) hd)
  | call writes bindings listed first middle final callee tail ih =>
      exact ih.trans (body_callee_frame roots direct calls claimed ok
        root fields visible frame writes bindings listed first middle callee)

example : validBody [0] [[0, 1]] [([[2, 1]], [(2, [0])])] [[0, 1]] = true := by decide
example : validBody [0] [[0, 1]] [([[2, 1]], [(2, [0])])] [] = false := by decide
example : validBody [0] [] [([[2, 1]], [])] [] = false := by decide
example : validBody [0] [] [([[2, 1]], [(2, [])])] [] = false := by decide
example : validBody [0] [[]] [] [] = false := by decide
example : validBody [0] [[0, 1], [0, 1]] [] [[0, 1]] = true := by decide
example : validBody [0] [[0, 1], [0, 2]] [] [[0, 2], [0, 1], [0, 1]] = true := by decide
example : validBody [0] [[0, 1]] [([[2, 1]], [(2, [0])])] [[0, 1], [0, 2]] = false := by decide
example : validBody [0] [[0, 1]] [([[2, 2]], [(2, [0])])] [[0, 1]] = false := by decide
example : validBody [0] [[4, 1]] [([[2, 1]], [(2, [0, 3])])] [[0, 3, 1]] = true := by decide
example : validBody [0] [[4, 1]] [([[2, 1]], [(2, [0, 3])])] [[0, 3]] = false := by decide

example (before after : Memory)
    (execution : BodyWrites [[0, 1]] [([[2, 1]], [(2, [0])])] before after) :
    after [0, 2] = before [0, 2] :=
  body_sound [0] [[0, 1]] [([[2, 1]], [(2, [0])])] [[0, 1]]
    (by decide) 0 [2] (by simp) (by decide) before after execution

#print axioms body_sound

/-- 1 = shared, 2 = exclusive, 3 = moved. A copied scalar does not retain
a loan. A later operand may not change an earlier live or consumed place. -/
def validLoan (mode : Nat) (held : Path) (peers : List (Nat × Path)) (later : List Path) : Bool :=
  (1 ≤ mode && mode ≤ 3) && !held.isEmpty &&
    peers.all (fun peer => (mode == 1 && peer.1 == 1) || disjointB held peer.2) &&
    validFrame held later

theorem loan_sound (mode : Nat) (held : Path) (peers : List (Nat × Path)) (later : List Path)
    (ok : validLoan mode held peers later = true) :
    (∀ pair ∈ peers, (mode = 1 ∧ pair.1 = 1) ∨ disjointB held pair.2 = true) ∧
    (∀ before after, Writes later before after → after held = before held) := by
  simp only [validLoan, Bool.and_eq_true] at ok
  constructor
  · intro pair mem
    have h := all_mem _ _ ok.1.2 pair mem
    simpa using h
  · exact frame_sound held later ok.2

example : validLoan 1 [3] [(1,[3])] [] = true := by decide
example : validLoan 3 [3] [(1,[3,4])] [] = false := by decide
example : validLoan 2 [3,4] [(2,[3,5])] [[3]] = false := by decide

-- A declared field is rebased beneath the whole actual path; neither an
-- unbound formal nor an added write can pass the executable checker.
example : validCall [[1, 3]] [(1, [8, 2])] [[8, 2, 3]] = true := by decide
example : validCall [[1, 3]] [] [[8, 2, 3]] = false := by decide
example : validCall [[1, 3]] [(1, [8, 2])] [[8, 2, 3], [9]] = false := by decide
example : validCall [[1, 3]] [(1, [])] [[3]] = false := by decide
example : validFrame [8, 2] [[8, 2, 3]] = false := by decide
example : validFrame [8, 2, 3] [[8, 2]] = false := by decide
example : validFrame [8, 2] [[8, 3]] = true := by decide
example : validSummary [1] [[0, 2], [1, 3]] [[1, 3]] = true := by decide
example : validSummary [1] [[0, 2], [1, 3]] [] = false := by decide

end Ral.ProofNative.Contracts
