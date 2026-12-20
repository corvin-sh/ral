-- Import-free: concatenated after Lean.Data.Json.FromToJson and Lean.Data.Json.Parser.
namespace Ral.ProofNative.Source.Pool

structure Key where
  base : Nat
  generation : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure Region where
  base : Nat
  size : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure State where
  next : Nat := 8
  issued : Nat := 0
  reused : Nat := 0
  freed : Nat := 0
  regions : List Region := []
  active : List Key := []
  deriving DecidableEq, BEq

def maxAddress : Nat := 2 ^ 64 - 1

def keys (s : State) : List Key := s.active

def live (s : State) (k : Key) : Bool := s.active.any (· == k)

/-- The arithmetic is unbounded until the final address-space check. -/
def aligned (address alignment : Nat) : Nat :=
  address + (alignment - address % alignment) % alignment

/-- A free region is reusable only at its original base and with its original
size; the old owner, if any, has been removed from `active`. -/
def reusable (s : State) (size alignment : Nat) (r : Region) : Bool :=
  r.size == size && r.base % alignment == 0 &&
    !(s.active.any (fun k => k.base == r.base))

/-- Reuse an exact-sized vacant region, or extend the high-water mark. Failed
requests have no successor state. Generation numbers are never recycled. -/
def alloc (s : State) (size alignment : Nat) : Option (Key × State) :=
  if size == 0 || alignment == 0 then none
  else
    match s.regions.find? (reusable s size alignment) with
    | some r =>
        let k : Key := ⟨r.base, s.issued + 1⟩
        some (k, { s with issued := s.issued + 1, reused := s.reused + 1, active := k :: s.active.filter (fun x => x.base != r.base) })
    | none =>
        let base := aligned s.next alignment
        let stop := base + size
        if stop > maxAddress then none
        else
          let k : Key := ⟨base, s.issued + 1⟩
          some (k, { s with next := stop, issued := s.issued + 1, regions := ⟨base, size⟩ :: s.regions, active := k :: s.active.filter (fun x => x.base != base) })

/-- A release of a non-live handle is refused, including double release. -/
def release (s : State) (k : Key) : Option State :=
  if live s k then
    some { s with freed := s.freed + 1, active := s.active.filter (· != k) }
  else none

/-- Every stored region, including a vacant one, occupies its original
half-open address interval. -/
def separate (a b : Region) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

def WellFormed (s : State) : Prop :=
  s.next ≤ maxAddress ∧
  (∀ r ∈ s.regions, 0 < r.size ∧ r.base + r.size ≤ s.next) ∧
  s.regions.Pairwise separate ∧
  (∀ k ∈ s.active, k.generation ≤ s.issued ∧
    ∃ r ∈ s.regions, r.base = k.base) ∧
  (∀ k ∈ s.active, ∀ l ∈ s.active, k.base = l.base → k = l)

theorem initial_wellFormed : WellFormed ({} : State) := by
  simp [WellFormed, maxAddress]

theorem live_iff_mem (s : State) (k : Key) : live s k = true ↔ k ∈ keys s := by
  simp [live, keys, List.any_eq_true, beq_iff_eq]

theorem release_dead (s t : State) (k : Key)
    (h : release s k = some t) : live t k = false := by
  unfold release at h
  split at h
  · cases h
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp ht
    have hm := List.mem_filter.mp hx
    have he : x = k := beq_iff_eq.mp heq
    subst x
    simp at hm
  · simp at h

theorem release_double_free (s t : State) (k : Key)
    (h : release s k = some t) : release t k = none := by
  simp [release, release_dead s t k h]

theorem release_preserves_issued (s t : State) (k : Key)
    (h : release s k = some t) : t.issued = s.issued := by
  unfold release at h
  split at h
  · cases h; rfl
  · simp at h

theorem release_preserves_next (s t : State) (k : Key)
    (h : release s k = some t) : t.next = s.next := by
  unfold release at h
  split at h
  · cases h; rfl
  · simp at h

theorem alloc_fresh_generation (s t : State) (k : Key)
    (size alignment : Nat) (h : alloc s size alignment = some (k, t)) :
    k.generation = s.issued + 1 ∧ t.issued = k.generation := by
  unfold alloc at h
  split at h
  · simp at h
  · split at h
    · simp at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · dsimp at h
      split at h
      · simp at h
      · rcases h with ⟨rfl, rfl⟩
        simp

private theorem shadow_dead (xs : List Key) (k old : Key)
    (hbase : old.base = k.base) (hne : old ≠ k) :
    (k :: xs.filter (fun x => x.base != k.base)).any (· == old) = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp ht
  have heq : x = old := beq_iff_eq.mp he
  rcases List.mem_cons.mp hx with hnew | hfiltered
  · exact hne (heq.symm.trans hnew)
  · have hh := (List.mem_filter.mp hfiltered).2
    have hneq : x.base ≠ k.base := by simpa using hh
    exact hneq (by rw [heq, hbase])

theorem alloc_old_handle_dead (s t : State) (k old : Key)
    (size alignment : Nat) (h : alloc s size alignment = some (k, t))
    (hold : old.generation ≤ s.issued) (hbase : old.base = k.base) :
    live t old = false := by
  have hg := (alloc_fresh_generation s t k size alignment h).1
  have hne : old ≠ k := by
    intro he
    rw [he, hg] at hold
    omega
  unfold alloc at h
  split at h
  · simp at h
  · split at h
    · simp at h
      rcases h with ⟨rfl, rfl⟩
      exact shadow_dead s.active _ old hbase hne
    · dsimp at h
      split at h
      · simp at h
      · simp at h
        rcases h with ⟨rfl, rfl⟩
        exact shadow_dead s.active _ old hbase hne

private theorem find_mem {α : Type} (xs : List α) (p : α → Bool) (x : α)
    (h : xs.find? p = some x) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      by_cases hp : p y = true
      · simp [List.find?, hp] at h
        simp [h]
      · simp [List.find?, hp] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem aligned_mod (address alignment : Nat) (ha : 0 < alignment) :
    aligned address alignment % alignment = 0 := by
  have hm := Nat.mod_lt address ha
  by_cases hz : address % alignment = 0
  · simp [aligned, hz]
  · have ho : (alignment - address % alignment) % alignment =
        alignment - address % alignment :=
      Nat.mod_eq_of_lt (by omega)
    rw [aligned, Nat.add_mod, ho]
    rw [ho]
    have heq : address % alignment + (alignment - address % alignment) =
        alignment := by omega
    rw [heq, Nat.mod_self]

theorem aligned_ge (address alignment : Nat) :
    address ≤ aligned address alignment := by
  unfold aligned
  omega

theorem alloc_aligned_bounded (s t : State) (k : Key)
    (size alignment : Nat) (h : alloc s size alignment = some (k, t))
    (hnext : s.next ≤ maxAddress)
    (hr : ∀ r ∈ s.regions, r.base + r.size ≤ s.next) :
    0 < size ∧ 0 < alignment ∧ k.base % alignment = 0 ∧
    k.base + size ≤ t.next ∧ t.next ≤ maxAddress := by
  unfold alloc at h
  split at h
  · simp at h
  · have hp : 0 < size ∧ 0 < alignment := by
      have hg : ¬(size == 0 || alignment == 0) = true := by assumption
      have hs : size ≠ 0 := by
        intro he
        simp [he] at hg
      have ha : alignment ≠ 0 := by
        intro he
        simp [he] at hg
      omega
    split at h
    · have hmem := find_mem s.regions (reusable s size alignment) _ ‹_›
      have ht := List.find?_some ‹_›
      simp only [reusable, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨⟨hs, ha⟩, _⟩
      simp at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hp.1, hp.2, ha, ?_, hnext⟩
      simpa [hs] using hr _ hmem
    · dsimp at h
      split at h
      · simp at h
      · simp at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hp.1, hp.2, aligned_mod s.next alignment hp.2,
          Nat.le_refl _, by simpa using (show aligned s.next alignment + size ≤ maxAddress by omega)⟩

private theorem pairwise_separate (xs : List Region)
    (hp : xs.Pairwise separate) (a b : Region)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : separate a b := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x tail ih =>
      have hpair := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp ha with hax | hat
      · subst a
        rcases List.mem_cons.mp hb with hbx | hbt
        · exact False.elim (hne hbx.symm)
        · exact hpair.1 b hbt
      · rcases List.mem_cons.mp hb with hbx | hbt
        · subst b
          have hs := hpair.1 a hat
          rcases hs with hs | hs
          · exact Or.inr hs
          · exact Or.inl hs
        · exact ih hpair.2 a b hat hbt hne

/-- Distinct live handles inhabit disjoint half-open physical intervals,
including after a formerly vacant interval is reused. -/
theorem live_separate (s : State) (wf : WellFormed s) (k l : Key)
    (hk : live s k = true) (hl : live s l = true) (hne : k ≠ l) :
    ∃ a b, a ∈ s.regions ∧ b ∈ s.regions ∧
      a.base = k.base ∧ b.base = l.base ∧ separate a b := by
  have hkm : k ∈ s.active := (live_iff_mem s k).mp hk
  have hlm : l ∈ s.active := (live_iff_mem s l).mp hl
  obtain ⟨a, ha, hab⟩ := wf.2.2.2.1 k hkm |>.2
  obtain ⟨b, hb, hbb⟩ := wf.2.2.2.1 l hlm |>.2
  have hdiff : k.base ≠ l.base := by
    intro he
    exact hne (wf.2.2.2.2 k hkm l hlm he)
  have haneb : a ≠ b := by
    intro he
    exact hdiff (hab.symm.trans (he ▸ hbb))
  exact ⟨a, b, ha, hb, hab, hbb,
    pairwise_separate s.regions wf.2.2.1 a b ha hb haneb⟩

/-- The state-returning transition makes failure atomic by construction:
there is no intermediate state visible on a rejected request. -/
def attempt (s : State) (size alignment : Nat) : Option Key × State :=
  match alloc s size alignment with
  | none => (none, s)
  | some (k, t) => (some k, t)

theorem alloc_failure_unchanged (s : State) (size alignment : Nat)
    (h : alloc s size alignment = none) :
    (attempt s size alignment).2 = s := by
  simp [attempt, h]

def releaseAttempt (s : State) (k : Key) : Bool × State :=
  match release s k with
  | none => (false, s)
  | some t => (true, t)

theorem release_failure_unchanged (s : State) (k : Key)
    (h : release s k = none) : (releaseAttempt s k).2 = s := by
  simp [releaseAttempt, h]

theorem release_preserves_wellFormed (s t : State) (k : Key)
    (wf : WellFormed s) (h : release s k = some t) : WellFormed t := by
  unfold release at h
  split at h
  · cases h
    refine ⟨wf.1, wf.2.1, wf.2.2.1, ?_, ?_⟩
    · intro x hx
      exact wf.2.2.2.1 x (List.mem_filter.mp hx).1
    · intro x hx y hy he
      exact wf.2.2.2.2 x (List.mem_filter.mp hx).1 y
        (List.mem_filter.mp hy).1 he
  · simp at h

private theorem insert_active_ok (s : State) (wf : WellFormed s) (k : Key)
    (rs : List Region)
    (hgen : k.generation = s.issued + 1)
    (hregion : ∃ r ∈ rs, r.base = k.base)
    (hcarry : ∀ r ∈ s.regions, r ∈ rs) :
    (∀ x ∈ k :: s.active.filter (fun x => x.base != k.base),
        x.generation ≤ s.issued + 1 ∧ ∃ r ∈ rs, r.base = x.base) ∧
    (∀ x ∈ k :: s.active.filter (fun x => x.base != k.base),
      ∀ y ∈ k :: s.active.filter (fun x => x.base != k.base),
        x.base = y.base → x = y) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with hxk | hx
    · subst x
      exact ⟨by omega, hregion⟩
    · obtain ⟨hxm, _⟩ := List.mem_filter.mp hx
      obtain ⟨hgen, r, hr, hbase⟩ := wf.2.2.2.1 x hxm
      exact ⟨by omega, ⟨r, hcarry r hr, hbase⟩⟩
  · intro x hx y hy he
    rcases List.mem_cons.mp hx with hxk | hx
    · subst x
      rcases List.mem_cons.mp hy with hyk | hy
      · exact hyk.symm
      · have hnot : y.base ≠ k.base := by
          simpa using (List.mem_filter.mp hy).2
        exact False.elim (hnot he.symm)
    · rcases List.mem_cons.mp hy with hyk | hy
      · subst y
        have hnot : x.base ≠ k.base := by
          simpa using (List.mem_filter.mp hx).2
        exact False.elim (hnot he)
      · exact wf.2.2.2.2 x (List.mem_filter.mp hx).1 y
          (List.mem_filter.mp hy).1 he

theorem alloc_preserves_wellFormed (s t : State) (k : Key)
    (size alignment : Nat) (wf : WellFormed s)
    (h : alloc s size alignment = some (k, t)) : WellFormed t := by
  unfold alloc at h
  split at h
  · simp at h
  · split at h
    · have hmem := find_mem s.regions (reusable s size alignment) _ ‹_›
      simp at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨wf.1, wf.2.1, wf.2.2.1, ?_, ?_⟩
      · exact (insert_active_ok s wf _ s.regions rfl
          ⟨_, hmem, rfl⟩ (fun _ hm => hm)).1
      · exact (insert_active_ok s wf _ s.regions rfl
          ⟨_, hmem, rfl⟩ (fun _ hm => hm)).2
    · dsimp at h
      split at h
      · simp at h
      · have hbase := aligned_ge s.next alignment
        simp at h
        rcases h with ⟨rfl, rfl⟩
        have hstop : aligned s.next alignment + size ≤ maxAddress := by omega
        have hnew : 0 < size := by
          have hg : ¬(size == 0 || alignment == 0) = true := by assumption
          by_cases hz : size = 0
          · simp [hz] at hg
          · omega
        have hactive := insert_active_ok s wf
          ⟨aligned s.next alignment, s.issued + 1⟩
          (⟨aligned s.next alignment, size⟩ :: s.regions)
          rfl ⟨_, List.mem_cons_self, rfl⟩
          (fun _ hm => List.mem_cons_of_mem _ hm)
        refine ⟨hstop, ?_, ?_, hactive.1, hactive.2⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨hnew, Nat.le_refl _⟩
          · obtain ⟨hrpos, hrstop⟩ := wf.2.1 r hr
            exact ⟨hrpos, by
              change r.base + r.size ≤ aligned s.next alignment + size
              omega⟩
        · apply List.Pairwise.cons
          · intro r hr
            have hh := (wf.2.1 r hr).2
            change aligned s.next alignment + size ≤ r.base ∨
              r.base + r.size ≤ aligned s.next alignment
            exact Or.inr (by omega)
          · exact wf.2.2.1

theorem alloc_new_live (s t : State) (k : Key) (size alignment : Nat)
    (h : alloc s size alignment = some (k, t)) : live t k = true := by
  unfold alloc at h
  split at h
  · simp at h
  · split at h
    · simp at h
      rcases h with ⟨rfl, rfl⟩
      simp [live]
    · dsimp at h
      split at h
      · simp at h
      · simp at h
        rcases h with ⟨rfl, rfl⟩
        simp [live]

theorem alloc_reuses (s : State) (size alignment : Nat) (r : Region)
    (hs : 0 < size) (ha : 0 < alignment)
    (hf : s.regions.find? (reusable s size alignment) = some r) :
    ∃ k t, alloc s size alignment = some (k, t) ∧
      k.base = r.base ∧ k.generation = s.issued + 1 ∧
      t.next = s.next ∧ t.reused = s.reused + 1 := by
  have hbad : (size == 0 || alignment == 0) = false := by
    simp [Nat.ne_of_gt hs, Nat.ne_of_gt ha]
  refine ⟨⟨r.base, s.issued + 1⟩, { s with issued := s.issued + 1, reused := s.reused + 1, active := ⟨r.base, s.issued + 1⟩ :: s.active.filter (fun x => x.base != r.base) }, ?_, rfl, rfl, rfl, rfl⟩
  simp [alloc, hbad, hf]

theorem released_handle_stays_dead (s u t : State) (old k : Key)
    (size alignment : Nat) (wf : WellFormed s)
    (hfree : release s old = some u)
    (halloc : alloc u size alignment = some (k, t))
    (hbase : old.base = k.base) :
    live t old = false ∧ release t old = none := by
  have hm : old ∈ s.active := (live_iff_mem s old).mp (by
    unfold release at hfree
    split at hfree
    · assumption
    · simp at hfree)
  have hg := (wf.2.2.2.1 old hm).1
  have hd := alloc_old_handle_dead u t k old size alignment halloc
    (by rw [release_preserves_issued s u old hfree]; exact hg) hbase
  exact ⟨hd, by simp [release, hd]⟩

private theorem shadow_preserves (xs : List Key) (k old : Key)
    (hm : old ∈ xs) (hbase : old.base ≠ k.base) :
    (k :: xs.filter (fun x => x.base != k.base)).any (· == old) = true := by
  apply List.any_eq_true.mpr
  refine ⟨old, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm, ?_⟩), ?_⟩
  · simpa using hbase
  · exact beq_iff_eq.mpr rfl

/-- Allocate-before-release preserves every previous live handle, so a
storage grow cannot transiently alias its still-live source block. -/
theorem alloc_preserves_live (s t : State) (k old : Key)
    (size alignment : Nat) (wf : WellFormed s)
    (h : alloc s size alignment = some (k, t))
    (hold : live s old = true) : live t old = true := by
  have hm : old ∈ s.active := (live_iff_mem s old).mp hold
  unfold alloc at h
  split at h
  · simp at h
  · split at h
    · rename_i selected r hfind
      have hfree := List.find?_some hfind
      simp only [reusable, Bool.and_eq_true] at hfree
      have hbase : old.base ≠ r.base := by
        intro he
        have hyes : s.active.any (fun x => x.base == r.base) = true :=
          List.any_eq_true.mpr ⟨old, hm, beq_iff_eq.mpr he⟩
        simp [hyes] at hfree
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact shadow_preserves s.active _ old hm hbase
    · dsimp at h
      split at h
      · simp at h
      · have hbase : old.base ≠ aligned s.next alignment := by
          obtain ⟨r, hr, hbr⟩ := (wf.2.2.2.1 old hm).2
          have hrpos := (wf.2.1 r hr).1
          have hrstop := (wf.2.1 r hr).2
          have hge := aligned_ge s.next alignment
          intro he
          omega
        simp at h
        rcases h with ⟨rfl, rfl⟩
        exact shadow_preserves s.active _ old hm hbase

end Ral.ProofNative.Source.Pool
