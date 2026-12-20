-- Import-free: concatenated after Lean.Data.Json.FromToJson and Lean.Data.Json.Parser.
namespace Ral.ProofNative.Source.Allocator

/-- The host bounds the advertised element count, and `seq<T>` separately
bounds the requested number of bytes. Neither bound constrains extra space
which Rust's Vec allocator may reserve. -/
def budget : Nat := 64 * 1024 * 1024

def maxBytes : Nat := 2 ^ 63 - 1

def zstCapacity : Nat := 2 ^ 64 - 1

/-- `cap` has already passed the host's signed-to-unsigned conversion. -/
def preflight (cap width : Nat) : Except String Nat :=
  if cap > budget then .error "resource: capacity exceeds maximum"
  else if width > 0 && cap > budget / width then
    .error "resource: sequence exceeds byte capacity"
  else .ok cap

theorem preflight_success (cap width result : Nat)
    (h : preflight cap width = .ok result) :
    result = cap ∧ cap ≤ budget ∧ (width = 0 ∨ cap * width ≤ budget) := by
  by_cases hb : cap > budget
  · simp [preflight, hb] at h
  · by_cases hw : width > 0 ∧ cap > budget / width
    · simp [preflight, hb, hw] at h
    · have heq : result = cap := by simpa [preflight, hb, hw] using h.symm
      refine ⟨heq, by omega, ?_⟩
      by_cases hz : width = 0
      · exact Or.inl hz
      · right
        apply (Nat.le_div_iff_mul_le (by omega : 0 < width)).mp
        have hp : width > 0 := by omega
        omega

/-- A grant is the resulting Vec capacity (not a promise to allocate exactly
that many bytes). An existing physical allocation needs no new grant. -/
def reserve (width old needed : Nat) (grant : Option Nat) : Except String Nat :=
  if width = 0 then .ok zstCapacity
  else if needed ≤ old then .ok old
  else match grant with
    | none => .error "resource: allocation failed"
    | some newCap =>
        if needed ≤ newCap && newCap * width ≤ maxBytes then .ok newCap
        else .error "resource: allocation failed"

/-- The host's Vec growth policy uses a size-dependent minimum and may choose
another capacity; `offer` is only a deterministic admissible offer, not a
prediction of the system allocator. -/
def minimum (width : Nat) : Nat :=
  if width = 1 then 8 else if width ≤ 1024 then 4 else 1

def offer (width old needed : Nat) : Nat :=
  if width = 0 then zstCapacity
  else max needed (min (maxBytes / width) (max (old * 2) (minimum width)))

theorem reserve_success (width old needed : Nat) (grant : Option Nat) (cap : Nat)
    (hw : width > 0) (hold : old * width ≤ 2 ^ 63 - 1)
    (h : reserve width old needed grant = .ok cap) :
    old ≤ cap ∧ needed ≤ cap ∧ cap * width ≤ 2 ^ 63 - 1 := by
  have hw0 : width ≠ 0 := by omega
  by_cases hn : needed ≤ old
  · have hc : cap = old := by simpa [reserve, hw0, hn] using h.symm
    subst cap
    exact ⟨Nat.le_refl _, hn, hold⟩
  · cases grant with
    | none => simp [reserve, hw0, hn] at h
    | some newCap =>
        by_cases hg : needed ≤ newCap ∧ newCap * width ≤ maxBytes
        · have hc : cap = newCap := by
            simpa [reserve, hw0, hn, hg] using h.symm
          subst cap
          exact ⟨by omega, hg.1, hg.2⟩
        · simp [reserve, hw0, hn, hg, Bool.and_eq_true] at h

theorem reserve_failure (width old needed : Nat) (grant : Option Nat) (e : String)
    (h : reserve width old needed grant = .error e) :
    e = "resource: allocation failed" := by
  by_cases hw : width = 0
  · simp [reserve, hw] at h
  · by_cases hn : needed ≤ old
    · simp [reserve, hw, hn] at h
    · cases grant with
      | none => simpa [reserve, hw, hn] using h.symm
      | some newCap =>
          by_cases hg : needed ≤ newCap ∧ newCap * width ≤ maxBytes
          · simp [reserve, hw, hn, hg] at h
          · simpa [reserve, hw, hn, hg, Bool.and_eq_true] using h.symm

/-- Failure reports the same old capacity; no physical allocation change is
committed by this mathematical transition. -/
def step (width old needed : Nat) (grant : Option Nat) : Except String Nat × Nat :=
  match reserve width old needed grant with
  | .ok cap => (.ok cap, cap)
  | .error e => (.error e, old)

theorem step_failure_atomic (width old needed : Nat) (grant : Option Nat) (e : String)
    (h : (step width old needed grant).1 = .error e) :
    (step width old needed grant).2 = old := by
  cases hr : reserve width old needed grant with
  | error _ => simp [step, hr]
  | ok _ => simp [step, hr] at h

theorem step_safe (width old needed : Nat) (grant : Option Nat)
    (hw : width > 0) (hold : old * width ≤ maxBytes) :
    old ≤ (step width old needed grant).2 ∧
    (step width old needed grant).2 * width ≤ maxBytes := by
  unfold step
  cases h : reserve width old needed grant with
  | error _ => exact ⟨Nat.le_refl _, hold⟩
  | ok cap =>
      have hp := reserve_success width old needed grant cap hw hold h
      exact ⟨hp.1, hp.2.2⟩

/-- An offer is at least the requested count; the doubled capacity and the
size-dependent minimum are clamped to the largest representable byte count. -/
theorem offer_requested (width old needed : Nat) (hw : width > 0) :
    needed ≤ offer width old needed := by
  have hw0 : width ≠ 0 := by omega
  simp only [offer, ite_eq_right hw0]
  exact Nat.le_max_left _ _

theorem offer_safe (width old needed : Nat) (hw : width > 0)
    (_hold : old * width ≤ maxBytes) (hneed : needed * width ≤ maxBytes) :
    offer width old needed * width ≤ maxBytes := by
  have hw0 : width ≠ 0 := by omega
  have hdiv : maxBytes / width * width ≤ maxBytes := Nat.div_mul_le_self _ _
  have hneedDiv : needed ≤ maxBytes / width :=
    (Nat.le_div_iff_mul_le hw).mpr hneed
  unfold offer
  simp only [ite_eq_right hw0]
  apply Nat.mul_le_of_le_div
  exact Nat.max_le.mpr ⟨hneedDiv, Nat.min_le_left _ _⟩

/-- The deterministic offer is admissible, but an actual try_reserve can still
fail: existence of a safe grant is not an allocation-success guarantee. -/
theorem offer_reserves (width old needed : Nat) (hw : width > 0)
    (hold : old * width ≤ maxBytes) (hneed : needed * width ≤ maxBytes)
    (hgrowth : old < needed) :
    reserve width old needed (some (offer width old needed)) = .ok (offer width old needed) := by
  have hw0 : width ≠ 0 := by omega
  have hnot : ¬needed ≤ old := by omega
  simp [reserve, hw0, hnot, offer_requested width old needed hw,
    offer_safe width old needed hw hold hneed]

theorem offer_monotone_requested (width old a b : Nat) (h : a ≤ b) :
    offer width old a ≤ offer width old b := by
  unfold offer
  split
  · exact Nat.le_refl _
  · exact Nat.max_le.mpr
      ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- Each reservation is attempted against the capacity reached by the prior
attempt. Errors are retained as observations and leave that capacity in place;
subsequent requests may still be attempted. -/
def trace (width old : Nat) : List (Nat × Option Nat) → List (Except String Nat × Nat)
  | [] => []
  | (needed, grant) :: rest =>
      let outcome := step width old needed grant
      outcome :: trace width outcome.2 rest

theorem trace_safe (width old : Nat) (requests : List (Nat × Option Nat))
    (hw : width > 0) (hold : old * width ≤ maxBytes) :
    ∀ entry ∈ trace width old requests,
      old ≤ entry.2 ∧ entry.2 * width ≤ maxBytes := by
  induction requests generalizing old with
  | nil => simp [trace]
  | cons request rest ih =>
      obtain ⟨needed, grant⟩ := request
      simp only [trace, List.mem_cons]
      intro entry hmem
      rcases hmem with he | ht
      · subst entry
        exact step_safe width old needed grant hw hold
      · have hs := step_safe width old needed grant hw hold
        have hr := ih (step width old needed grant).2 hs.2 entry ht
        exact ⟨Nat.le_trans hs.1 hr.1, hr.2⟩

end Ral.ProofNative.Source.Allocator
