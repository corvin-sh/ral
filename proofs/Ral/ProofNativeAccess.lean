-- Import-free: concatenated after ProofNativeSyntax.lean.
namespace Ral.ProofNative.Source.Access

/-- The host index check distinguishes a negative index from a positive miss. -/
def read {α : Type} (xs : List α) (i : Int) : Except String α :=
  if i < 0 then .error "bounds: negative index"
  else if h : i.toNat < xs.length then .ok xs[i.toNat]
  else .error "bounds: index out of range"

def load {α : Type} (xs : Array α) (i : Int64) : Except String α :=
  if i.toInt < 0 then .error "bounds: negative index"
  else if h : i.toInt.toNat < xs.size then .ok xs[i.toInt.toNat]
  else .error "bounds: index out of range"

theorem agreement {α : Type} (xs : Array α) (i : Int64) :
    load xs i = read xs.toList i.toInt := by
  simp only [load, read, Array.length_toList]
  split
  · rfl
  · split
    · rename_i hneg h
      simp
    · rfl

theorem read_negative {α : Type} (xs : List α) (i : Int) (h : i < 0) :
    read xs i = .error "bounds: negative index" := by simp only [read, ite_eq_left h]

theorem read_miss {α : Type} (xs : List α) (i : Int) (h₀ : 0 ≤ i)
    (h : xs.length ≤ i.toNat) :
    read xs i = .error "bounds: index out of range" := by
  have hn : ¬ i < 0 := by omega
  have hi : ¬ i.toNat < xs.length := by omega
  simp only [read, ite_eq_right hn, dite_eq_right hi]

theorem read_exact {α : Type} (xs : List α) (i : Int)
    (h₀ : 0 ≤ i) (h : i.toNat < xs.length) :
    read xs i = .ok xs[i.toNat] := by
  have hn : ¬ i < 0 := by omega
  simp only [read, ite_eq_right hn, dite_eq_left h]

theorem read_success_bound {α : Type} (xs : List α) (i : Int) (v : α)
    (h : read xs i = .ok v) :
    0 ≤ i ∧ ∃ hi : i.toNat < xs.length, v = xs[i.toNat] := by
  by_cases hn : i < 0
  · rw [read_negative xs i hn] at h
    cases h
  · by_cases hi : i.toNat < xs.length
    · rw [read_exact xs i (by omega) hi] at h
      cases h
      exact ⟨by omega, hi, rfl⟩
    · rw [read_miss xs i (by omega) (by omega)] at h
      cases h

/-- `host::get` converts the successfully loaded u8 to an i64. -/
def get (xs : Array UInt8) (i : Int64) : Except String Int :=
  (load xs i).map (fun byte => Int.ofNat byte.toNat)

theorem load_success_bound {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h : load xs i = .ok v) :
    0 ≤ i.toInt ∧ ∃ hi : i.toInt.toNat < xs.size, v = xs[i.toInt.toNat] := by
  rw [agreement] at h
  obtain ⟨hn, hi, hv⟩ := read_success_bound xs.toList i.toInt v h
  have hb : i.toInt.toNat < xs.size := by simpa using hi
  refine ⟨hn, hb, ?_⟩
  simpa only [Array.getElem_toList hb] using hv

theorem get_exact (xs : Array UInt8) (i : Int64)
    (h₀ : 0 ≤ i.toInt) (h : i.toInt.toNat < xs.size) :
    get xs i = .ok (Int.ofNat xs[i.toInt.toNat].toNat) := by
  have hn : ¬ i.toInt < 0 := by omega
  have hl : load xs i = .ok xs[i.toInt.toNat] := by
    simp only [load, ite_eq_right hn, dite_eq_left h]
  unfold get
  rw [hl]
  rfl

theorem get_negative (xs : Array UInt8) (i : Int64) (h : i.toInt < 0) :
    get xs i = .error "bounds: negative index" := by simp [get, load, h, Except.map]

theorem get_miss (xs : Array UInt8) (i : Int64)
    (h₀ : 0 ≤ i.toInt) (h : xs.size ≤ i.toInt.toNat) :
    get xs i = .error "bounds: index out of range" := by
  have hn : ¬ i.toInt < 0 := by omega
  have hi : ¬ i.toInt.toNat < xs.size := by omega
  have hl : load xs i = .error "bounds: index out of range" := by
    simp only [load, ite_eq_right hn, dite_eq_right hi]
  unfold get
  rw [hl]
  rfl

theorem get_success_bound (xs : Array UInt8) (i : Int64) (v : Int)
    (h : get xs i = .ok v) :
    0 ≤ i.toInt ∧ ∃ hi : i.toInt.toNat < xs.size,
      v = Int.ofNat xs[i.toInt.toNat].toNat ∧ 0 ≤ v ∧ v ≤ 255 := by
  unfold get at h
  cases hl : load xs i with
  | error e =>
      rw [hl] at h
      change Except.error e = Except.ok v at h
      cases h
  | ok byte =>
      obtain ⟨hn, hi, hv⟩ := load_success_bound xs i byte hl
      rw [hl] at h
      change Except.ok (Int.ofNat byte.toNat) = Except.ok v at h
      have he : v = Int.ofNat byte.toNat := (Except.ok.inj h).symm
      refine ⟨hn, hi, ?_, ?_, ?_⟩
      · rw [he, hv]
      · rw [he]
        exact Int.natCast_nonneg _
      · rw [he]
        have hb : byte.toNat ≤ 255 := by
          have hr := UInt8.toNat_lt byte
          omega
        exact Int.ofNat_le.mpr hb

/-- The list and array models retain the input unmodified on an index error. -/
def write {α : Type} (xs : List α) (i : Int) (v : α) :
    Except String Nat × List α :=
  if i < 0 then (.error "bounds: negative index", xs)
  else if i.toNat < xs.length then (.ok xs.length, xs.set i.toNat v)
  else (.error "bounds: index out of range", xs)

/-- Logical state after the tick succeeds. Rust's Vec write commits only after idx. -/
def store {α : Type} (xs : Array α) (i : Int64) (v : α) :
    Except String Nat × Array α :=
  if i.toInt < 0 then (.error "bounds: negative index", xs)
  else if h : i.toInt.toNat < xs.size then
    (.ok xs.size, xs.set i.toInt.toNat v h)
  else (.error "bounds: index out of range", xs)

theorem store_exact {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h₀ : 0 ≤ i.toInt) (h : i.toInt.toNat < xs.size) :
    store xs i v = (.ok xs.size, xs.set i.toInt.toNat v h) := by
  have hn : ¬ i.toInt < 0 := by omega
  simp only [store, ite_eq_right hn, dite_eq_left h]

theorem store_negative {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h : i.toInt < 0) :
    store xs i v = (.error "bounds: negative index", xs) := by
  simp only [store, ite_eq_left h]

theorem store_miss {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h₀ : 0 ≤ i.toInt) (h : xs.size ≤ i.toInt.toNat) :
    store xs i v = (.error "bounds: index out of range", xs) := by
  have hn : ¬ i.toInt < 0 := by omega
  have hi : ¬ i.toInt.toNat < xs.size := by omega
  simp only [store, ite_eq_right hn, dite_eq_right hi]

theorem store_list_update {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h₀ : 0 ≤ i.toInt) (h : i.toInt.toNat < xs.size) :
    (store xs i v).2.toList = xs.toList.set i.toInt.toNat v := by
  rw [store_exact xs i v h₀ h]
  exact Array.toList_set xs i.toInt.toNat v h

theorem store_agreement {α : Type} (xs : Array α) (i : Int64) (v : α) :
    store xs i v =
      ((write xs.toList i.toInt v).1, (write xs.toList i.toInt v).2.toArray) := by
  unfold store write
  simp only [Array.length_toList]
  split
  · simp only [Array.toArray_toList]
  · split
    · rename_i hn hi
      have he : (xs.toList.set i.toInt.toNat v).toArray =
          xs.set i.toInt.toNat v hi := by
        calc
          (xs.toList.set i.toInt.toNat v).toArray =
              (xs.set i.toInt.toNat v hi).toList.toArray := by
                rw [Array.toList_set]
          _ = xs.set i.toInt.toNat v hi := Array.toArray_toList
      simp only [he]
    · simp only [Array.toArray_toList]

theorem store_size {α : Type} (xs : Array α) (i : Int64) (v : α)
    (_h₀ : 0 ≤ i.toInt) (h : i.toInt.toNat < xs.size) :
    (xs.set i.toInt.toNat v h).size = xs.size := Array.size_set h

theorem store_read_back {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h₀ : 0 ≤ i.toInt) (h : i.toInt.toNat < xs.size) :
    read (xs.set i.toInt.toNat v h).toList i.toInt = .ok v := by
  rw [Array.toList_set]
  rw [read_exact _ _ h₀ (by simpa [List.length_set] using h)]
  simp

theorem store_load_back {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h₀ : 0 ≤ i.toInt) (h : i.toInt.toNat < xs.size) :
    load (store xs i v).2 i = .ok v := by
  rw [store_exact xs i v h₀ h, agreement]
  exact store_read_back xs i v h₀ h

theorem store_other {α : Type} (xs : Array α) (i : Int64) (v : α)
    (h : i.toInt.toNat < xs.size) (j : Nat) (hj : j < xs.size)
    (hne : j ≠ i.toInt.toNat) :
    (xs.set i.toInt.toNat v h)[j]'(by simpa only [Array.size_set] using hj) = xs[j] := by
  rw [Array.getElem_set h]
  exact ite_eq_right (Ne.symm hne)

/-- The checked operation has no mutation on either index failure. -/
theorem store_failure_atomic {α : Type} (xs : Array α) (i : Int64) (v : α) (e : String)
    (h : (store xs i v).1 = .error e) : (store xs i v).2 = xs := by
  by_cases hn : i.toInt < 0
  · simp only [store, ite_eq_left hn]
  · by_cases hi : i.toInt.toNat < xs.size
    · have he : (store xs i v).1 = .ok xs.size := by
        simp only [store, ite_eq_right hn, dite_eq_left hi]
      rw [he] at h
      cases h
    · simp only [store, ite_eq_right hn, dite_eq_right hi]

def setAfterTick {α : Type} (xs : Array α) (i : Int64) (v : α)
    (tickAllowed : Bool) : Except String Nat × Array α :=
  if tickAllowed then store xs i v
  else (.error "resource: step budget exhausted", xs)

theorem set_after_tick (xs : Array α) (i : Int64) (v : α) :
    setAfterTick xs i v true = store xs i v := rfl

theorem set_tick_failure (xs : Array α) (i : Int64) (v : α) :
    setAfterTick xs i v false = (.error "resource: step budget exhausted", xs) := rfl

/-- `bound` in host.rs: a negative capacity precedes the global maximum. -/
def budget : Nat := 64 * 1024 * 1024

def capacity (n : Int64) : Except String Nat :=
  if n.toInt < 0 then .error "resource: negative capacity"
  else if n.toInt.toNat > budget then .error "resource: capacity exceeds maximum"
  else .ok n.toInt.toNat

theorem capacity_negative (n : Int64) (h : n.toInt < 0) :
    capacity n = .error "resource: negative capacity" := by
  simp only [capacity, ite_eq_left h]

theorem capacity_over_budget (n : Int64) (h₀ : 0 ≤ n.toInt)
    (h : budget < n.toInt.toNat) :
    capacity n = .error "resource: capacity exceeds maximum" := by
  have hn : ¬ n.toInt < 0 := by omega
  simp only [capacity, ite_eq_right hn, ite_eq_left h]

theorem capacity_ok (n : Int64) (h₀ : 0 ≤ n.toInt)
    (h : n.toInt.toNat ≤ budget) :
    capacity n = .ok n.toInt.toNat := by
  have hn : ¬ n.toInt < 0 := by omega
  have hb : ¬ n.toInt.toNat > budget := by omega
  simp only [capacity, ite_eq_right hn, ite_eq_right hb]

/-- The order is start, length bound, capacity bound, then range and fit.
Allocation failure, when it occurs, follows these guards and changes no source. -/
def slice (xs : List UInt8) (start len cap : Int64) : Except String (List UInt8) :=
  if start.toInt < 0 then .error "bounds: negative slice start"
  else
    match capacity len with
    | .error e => .error e
    | .ok n =>
      match capacity cap with
      | .error e => .error e
      | .ok c =>
        if n > c || start.toInt.toNat > xs.length ||
            n > xs.length - start.toInt.toNat then
          .error "bounds: invalid slice"
        else .ok ((xs.drop start.toInt.toNat).take n)

theorem slice_negative_start (xs : List UInt8) (start len cap : Int64)
    (h : start.toInt < 0) :
    slice xs start len cap = .error "bounds: negative slice start" := by
  simp only [slice, ite_eq_left h]

theorem slice_negative_length (xs : List UInt8) (start len cap : Int64)
    (hs : 0 ≤ start.toInt) (hl : len.toInt < 0) :
    slice xs start len cap = .error "resource: negative capacity" := by
  have hn : ¬ start.toInt < 0 := by omega
  simp only [slice, ite_eq_right hn, capacity_negative len hl]

theorem slice_length_over_budget (xs : List UInt8) (start len cap : Int64)
    (hs : 0 ≤ start.toInt) (hl : 0 ≤ len.toInt)
    (hb : budget < len.toInt.toNat) :
    slice xs start len cap = .error "resource: capacity exceeds maximum" := by
  have hn : ¬ start.toInt < 0 := by omega
  simp only [slice, ite_eq_right hn, capacity_over_budget len hl hb]

theorem slice_negative_capacity (xs : List UInt8) (start len cap : Int64)
    (hs : 0 ≤ start.toInt) (hl : 0 ≤ len.toInt)
    (hb : len.toInt.toNat ≤ budget) (hc : cap.toInt < 0) :
    slice xs start len cap = .error "resource: negative capacity" := by
  have hn : ¬ start.toInt < 0 := by omega
  simp only [slice, ite_eq_right hn, capacity_ok len hl hb,
    capacity_negative cap hc]

theorem slice_capacity_over_budget (xs : List UInt8) (start len cap : Int64)
    (hs : 0 ≤ start.toInt) (hl : 0 ≤ len.toInt)
    (hb : len.toInt.toNat ≤ budget)
    (hc : 0 ≤ cap.toInt) (hcb : budget < cap.toInt.toNat) :
    slice xs start len cap = .error "resource: capacity exceeds maximum" := by
  have hn : ¬ start.toInt < 0 := by omega
  simp only [slice, ite_eq_right hn, capacity_ok len hl hb,
    capacity_over_budget cap hc hcb]

theorem slice_exact (xs : List UInt8) (start len cap : Int64)
    (hs : 0 ≤ start.toInt) (hl : 0 ≤ len.toInt)
    (hb : len.toInt.toNat ≤ budget)
    (hc : 0 ≤ cap.toInt) (hcb : cap.toInt.toNat ≤ budget)
    (hfit : len.toInt.toNat ≤ cap.toInt.toNat)
    (hstart : start.toInt.toNat ≤ xs.length)
    (hrange : len.toInt.toNat ≤ xs.length - start.toInt.toNat) :
    slice xs start len cap =
      .ok ((xs.drop start.toInt.toNat).take len.toInt.toNat) := by
  have hn : ¬ start.toInt < 0 := by omega
  simp only [slice, ite_eq_right hn, capacity_ok len hl hb, capacity_ok cap hc hcb]
  simp only [show ¬ len.toInt.toNat > cap.toInt.toNat from by omega,
    show ¬ start.toInt.toNat > xs.length from by omega,
    show ¬ len.toInt.toNat > xs.length - start.toInt.toNat from by omega]
  simp

theorem slice_range_failure (xs : List UInt8) (start len cap : Int64)
    (hs : 0 ≤ start.toInt) (hl : 0 ≤ len.toInt)
    (hb : len.toInt.toNat ≤ budget)
    (hc : 0 ≤ cap.toInt) (hcb : cap.toInt.toNat ≤ budget)
    (hbad : len.toInt.toNat > cap.toInt.toNat ∨
      start.toInt.toNat > xs.length ∨
      len.toInt.toNat > xs.length - start.toInt.toNat) :
    slice xs start len cap = .error "bounds: invalid slice" := by
  have hn : ¬ start.toInt < 0 := by omega
  rcases hbad with hf | hg | hh
  · change len.toNatClampNeg > cap.toNatClampNeg at hf
    simp [slice, hn, capacity_ok len hl hb, capacity_ok cap hc hcb, hf]
  · change start.toNatClampNeg > xs.length at hg
    simp [slice, hn, capacity_ok len hl hb, capacity_ok cap hc hcb, hg]
  · change len.toNatClampNeg > xs.length - start.toNatClampNeg at hh
    simp [slice, hn, capacity_ok len hl hb, capacity_ok cap hc hcb, hh]

/-- Pop and truncate are post-tick logical operations; a failed check leaves
the original list, including its length, untouched. -/
def pop {α : Type} (xs : List α) : Except String α × List α :=
  match xs.getLast? with
  | none => (.error "bounds: pop from empty sequence", xs)
  | some v => (.ok v, xs.dropLast)

theorem pop_empty {α : Type} :
    pop ([] : List α) = (.error "bounds: pop from empty sequence", []) := rfl

theorem pop_exact {α : Type} (xs : List α) (v : α)
    (h : xs.getLast? = some v) : pop xs = (.ok v, xs.dropLast) := by
  simp only [pop, h]

theorem pop_failure_atomic {α : Type} (xs : List α) (e : String)
    (h : (pop xs).1 = .error e) : (pop xs).2 = xs := by
  cases hg : xs.getLast? with
  | none => simp [pop, hg]
  | some v =>
      simp only [pop, hg] at h
      cases h

def truncate {α : Type} (xs : List α) (n : Int64) :
    Except String Nat × List α :=
  if n.toInt < 0 then (.error "bounds: negative truncate length", xs)
  else if n.toInt.toNat > xs.length then
    (.error "bounds: truncate beyond sequence length", xs)
  else (.ok n.toInt.toNat, xs.take n.toInt.toNat)

theorem truncate_exact {α : Type} (xs : List α) (n : Int64)
    (hn : 0 ≤ n.toInt) (hb : n.toInt.toNat ≤ xs.length) :
    truncate xs n = (.ok n.toInt.toNat, xs.take n.toInt.toNat) := by
  have h₀ : ¬ n.toInt < 0 := by omega
  have h₁ : ¬ n.toInt.toNat > xs.length := by omega
  simp only [truncate, ite_eq_right h₀, ite_eq_right h₁]

theorem truncate_negative {α : Type} (xs : List α) (n : Int64)
    (hn : n.toInt < 0) :
    truncate xs n = (.error "bounds: negative truncate length", xs) := by
  simp only [truncate, ite_eq_left hn]

theorem truncate_miss {α : Type} (xs : List α) (n : Int64)
    (hn : 0 ≤ n.toInt) (hb : xs.length < n.toInt.toNat) :
    truncate xs n = (.error "bounds: truncate beyond sequence length", xs) := by
  have h₀ : ¬ n.toInt < 0 := by omega
  simp only [truncate, ite_eq_right h₀, ite_eq_left hb]

theorem truncate_failure_atomic {α : Type} (xs : List α) (n : Int64) (e : String)
    (h : (truncate xs n).1 = .error e) : (truncate xs n).2 = xs := by
  by_cases hn : n.toInt < 0
  · rw [truncate_negative xs n hn]
  · by_cases hb : xs.length < n.toInt.toNat
    · rw [truncate_miss xs n (by omega) hb]
    · rw [truncate_exact xs n (by omega) (by omega)] at h
      cases h

end Ral.ProofNative.Source.Access
