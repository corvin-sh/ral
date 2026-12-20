namespace Ral.ProofNative.Source.Storage

/-- Generation zero denotes an unallocated buffer, ZST or static slice. -/
structure Buffer where
  limit : Nat
  shape : Layout.Shape
  capacity : Nat
  base : Nat
  generation : Nat

def Buffer.key (b : Buffer) : Pool.Key := ⟨b.base,b.generation⟩

structure Arena where
  pool : Pool.State := {}
  attempts : Nat := 0
  moved : Nat := 0
  failGrowth : Option Nat := none

abbrev Table := List (String × Layout.Shape)

def byte : Layout.Shape := ⟨1,1⟩

def empty (limit : Nat) (shape : Layout.Shape) : Buffer :=
  ⟨limit,shape,if shape.size == 0 then 2^64-1 else 0,shape.alignment,0⟩

def retire (s : Pool.State) (b : Buffer) : Option Pool.State :=
  if b.generation = 0 then some s else Pool.release s b.key

theorem retire_next (s t : Pool.State) (b : Buffer) (h : retire s b = some t) : t.next = s.next := by
  unfold retire at h
  split at h
  · cases h; rfl
  · exact Pool.release_preserves_next _ _ _ h

/-- Only required physical growth consumes a grant. Logical capacity and
operand errors are checked by the caller before entering the allocator. -/
def grow (b : Buffer) (needed : Nat) (s : Arena) : Except String Buffer × Arena :=
  if needed ≤ b.capacity then (.ok b,s) else
  let attempt := s.attempts + 1
  let grant := if s.failGrowth == some attempt then none else
    some (Allocator.offer b.shape.size b.capacity needed)
  let tried := {s with attempts := attempt}
  match Allocator.reserve b.shape.size b.capacity needed grant with
  | .error msg => (.error msg,tried)
  | .ok cap =>
    -- Reserve before retiring the old incarnation. Neither an allocation
    -- failure nor a stale owner commits any change to the pool.
    match Pool.alloc s.pool (cap * b.shape.size) b.shape.alignment with
    | none => (.error "model: address space exhausted",tried)
    | some (k,p) =>
      match retire p b with
      | none => (.error "model: stale allocation",tried)
      | some pool =>
        (.ok {b with base := k.base,generation := k.generation,capacity := cap},
          {tried with pool, moved := if b.generation == 0 then s.moved else s.moved + 1})

theorem failure_atomic (b : Buffer) (needed : Nat) (s : Arena) (e : String)
    (h : (grow b needed s).1 = .error e) :
    (grow b needed s).2.pool = s.pool ∧ (grow b needed s).2.moved = s.moved := by
  unfold grow at *
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem grow_safe (b : Buffer) (needed : Nat) (s : Arena) (wf : Pool.WellFormed s.pool) :
    Pool.WellFormed (grow b needed s).2.pool := by
  simp only [grow]
  split
  · exact wf
  · split
    · exact wf
    · split
      · exact wf
      · rename_i k p hp
        have fresh := Pool.alloc_preserves_wellFormed _ _ _ _ _ wf hp
        split
        · exact wf
        · rename_i t hr
          unfold retire at hr
          split at hr
          · cases hr; exact fresh
          · exact Pool.release_preserves_wellFormed _ _ _ fresh hr

theorem relocated (b : Buffer) (needed : Nat) (s : Arena) (b' : Buffer) (s' : Arena)
    (wf : Pool.WellFormed s.pool) (hw : 0 < b.shape.size)
    (hold : b.capacity * b.shape.size ≤ 2^63-1) (more : b.capacity < needed)
    (h : grow b needed s = (.ok b',s')) :
    b'.generation = s.pool.issued + 1 ∧ b'.base % b.shape.alignment = 0 ∧ b'.shape = b.shape ∧
    b'.limit = b.limit ∧ needed ≤ b'.capacity ∧ b'.capacity * b.shape.size ≤ 2^63-1 ∧
    b'.base + b'.capacity * b'.shape.size ≤ s'.pool.next ∧ s'.pool.next ≤ Pool.maxAddress := by
  simp only [grow,ite_eq_right (Nat.not_le.mpr more)] at h
  split at h
  · cases h
  · rename_i cap hc
    have ok := Allocator.reserve_success _ _ _ _ _ hw hold hc
    split at h
    · cases h
    · rename_i k p hp
      split at h
      · cases h
      · rename_i pool hr
        cases h
        have a := Pool.alloc_aligned_bounded _ _ _ _ _ hp wf.1 (fun r h => (wf.2.1 r h).2)
        have hn := retire_next p pool b hr
        exact ⟨(Pool.alloc_fresh_generation _ _ _ _ _ hp).1,a.2.2.1,rfl,rfl,ok.2.1,ok.2.2,
          hn.symm ▸ a.2.2.2.1,hn.symm ▸ a.2.2.2.2⟩

/-- The usable read domain is the initialized prefix, never the spare
capacity. Decode through the current base even after moving a block. -/
def load {α : Type} (b : Buffer) (xs : Array α) (i : Int64) : Except String α :=
  if i.toInt < 0 then .error "bounds: negative index" else
  match Physical.load b.base b.shape.size xs i.toInt.toNat with
  | some x => .ok x
  | none => .error "bounds: index out of range"

theorem load_agrees {α : Type} (b : Buffer) (xs : Array α) (i : Int64) :
    load b xs i = Access.read xs.toList i.toInt := by
  rw [← Access.agreement]
  simp only [load,Physical.load_eq,Access.load]
  generalize i.toInt.toNat = k
  by_cases h : k < xs.size
  · simp [h]
  · simp [h]

/-- A successful growth with an arbitrary old physical encoding copies
only the initialized prefix. The new block can represent the same logical
array, and no read (even an out-of-bounds one) changes its outcome. -/
theorem growth_preserves_reads {α : Type} (b b' : Buffer) (s s' : Arena) (needed : Nat)
    (xs : Array α) (cells : Nat → Option α)
    (wf : Pool.WellFormed s.pool) (hw : 0 < b.shape.size)
    (hold : b.capacity * b.shape.size ≤ 2^63-1) (more : b.capacity < needed)
    (h : grow b needed s = (.ok b',s'))
    (before : Physical.Represents ⟨b.base,b.shape.size,b.capacity,xs,cells⟩) :
    let old := Physical.Block.mk b.base b.shape.size b.capacity xs cells
    let fresh := Physical.relocate old b'.base b'.capacity
    Physical.Represents fresh ∧ ∀ i, Physical.read fresh i = Physical.read old i := by
  have space := (relocated b needed s b' s' wf hw hold more h).2.2.2.2.1
  have fits := Nat.le_trans before.1 (Nat.le_trans (Nat.le_of_lt more) space)
  exact ⟨Physical.relocate_represents _ _ _ hw before fits,
    fun i => Physical.relocate_preserves_reads _ _ _ hw before fits i⟩

def store {α : Type} (b : Buffer) (xs : Array α) (i : Int64) (v : α) : Except String Nat × Array α :=
  if i.toInt < 0 then (.error "bounds: negative index",xs)
  else if i.toInt.toNat < xs.size then
    let slot := i.toInt.toNat
    let index := if b.shape.size == 0 then some slot else
      Physical.decode b.base b.shape.size xs.size (Physical.addr b.base b.shape.size slot)
    match index with
    | none => (.error "model: invalid slot address",xs)
    | some j => (.ok xs.size,xs.setIfInBounds j v)
  else (.error "bounds: index out of range",xs)

theorem store_agrees {α : Type} (b : Buffer) (xs : Array α) (i : Int64) (v : α) :
    store b xs i v = Access.store xs i v := by
  simp only [store,Access.store]
  generalize i.toInt.toNat = k
  by_cases hi : k < xs.size
  · by_cases hw : b.shape.size = 0
    · simp [hw,Array.setIfInBounds,hi]
    · simp [hw,Physical.decode_addr _ _ _ _ (Nat.pos_of_ne_zero hw) hi,Array.setIfInBounds,hi]
  · simp [hi]

theorem live_inside (b : Buffer) (len i : Nat) (initialized : len ≤ b.capacity) (live : i < len) :
    Physical.addr b.base b.shape.size i + b.shape.size ≤ b.base + b.capacity * b.shape.size :=
  Physical.inside _ _ _ _ (Nat.lt_of_lt_of_le live initialized)

end Ral.ProofNative.Source.Storage
