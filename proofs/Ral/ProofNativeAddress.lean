namespace Ral.ProofNative.Source.Physical

/-- Byte address of the start of a slot; `width = 0` has no byte footprint. -/
def addr (base width index : Nat) : Nat := base + index * width

/-- Decode only aligned slot starts within a block. Interior and preceding
addresses are not valid typed reads. -/
def decode (base width cap address : Nat) : Option Nat :=
  if width = 0 || address < base then none
  else
    let offset := address - base
    if offset % width = 0 && offset / width < cap then some (offset / width)
    else none

/-- An indexed VM read goes via the byte address and its decoded slot.
Zero-sized elements have distinct logical indices, but no distinct bytes. -/
def load {α : Type} (base width : Nat) (xs : Array α) (i : Nat) : Option α :=
  if width = 0 then xs[i]?
  else (decode base width xs.size (addr base width i)).bind (xs[·]?)

theorem decode_addr (base width cap i : Nat) (hw : 0 < width) (hi : i < cap) :
    decode base width cap (addr base width i) = some i := by
  have hn : width ≠ 0 := Nat.ne_of_gt hw
  have hd : i * width / width = i := Nat.mul_div_cancel i hw
  have hbase : ¬ base + i * width < base := by omega
  simp [decode, addr, hn, hd, hi, hbase]

theorem load_eq {α : Type} (base width : Nat) (xs : Array α) (i : Nat) :
    load base width xs i = xs[i]? := by
  by_cases hw : width = 0
  · simp [load, hw]
  · simp only [load, hw, ↓reduceIte]
    by_cases hi : i < xs.size
    · simp [decode_addr base width xs.size i (Nat.pos_of_ne_zero hw) hi]
    · have hn : 0 < width := Nat.pos_of_ne_zero hw
      have hd : i * width / width = i := Nat.mul_div_cancel i hn
      simp [decode, addr, hw, hd, hi]

/-- Even an advertised spare slot does not give a readable element. -/
theorem spare_unreadable {α : Type} (base width : Nat) (xs : Array α)
    (cap i : Nat) (hinit : xs.size ≤ i) (_hcap : i < cap) :
    load base width xs i = none := by
  rw [load_eq]
  simp [hinit]

/-- The modeled byte interval of a nonzero-sized element. This deliberately
makes no assertion about padding or serialization of arbitrary Rust values. -/
def owns (base width i byte : Nat) : Prop :=
  addr base width i ≤ byte ∧ byte < addr base width i + width

theorem inside (base width cap i : Nat) (h : i < cap) :
    addr base width i + width ≤ base + cap * width := by
  calc
    addr base width i + width = base + (i + 1) * width := by
      simp [addr, Nat.add_mul, Nat.add_assoc]
    _ ≤ base + cap * width :=
      Nat.add_le_add_left (Nat.mul_le_mul_right width (Nat.succ_le_of_lt h)) base

theorem aligned (base width i : Nat) :
    (addr base width i - base) % width = 0 := by
  simp [addr]

/-- If the allocation start and element stride satisfy an arbitrary alignment,
each slot start also satisfies it. -/
theorem stride_aligned (base width alignment i : Nat)
    (hb : base % alignment = 0) (hw : width % alignment = 0) :
    addr base width i % alignment = 0 := by
  simp [addr, Nat.add_mod, Nat.mul_mod, hb, hw]

theorem addr_injective (base width : Nat) (hw : 0 < width) :
    Function.Injective (addr base width) := by
  intro i j h
  have hm : i * width = j * width := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right hw hm

theorem disjoint_footprints (base width i j byte : Nat) (_hw : 0 < width)
    (hij : i < j) (hi : owns base width i byte) :
    ¬ owns base width j byte := by
  intro hj
  have bound : addr base width i + width ≤ addr base width j := by
    simpa [addr] using inside base width j i hij
  unfold owns at hi hj
  omega

/-- An independent physical heap, addressed by byte offsets. Each occupied
entry records a *typed slot*, not an encoding of its bytes or padding. -/
structure Block (α : Type) where
  base : Nat
  width : Nat
  capacity : Nat
  logical : Array α
  cells : Nat → Option α

/-- Initialized slots correspond to logical entries, and all advertised spare
slots are inaccessible. The caller must separately ensure capacity bounds. -/
def Represents {α : Type} (b : Block α) : Prop :=
  b.logical.size ≤ b.capacity ∧
  (∀ i, i < b.logical.size → b.cells (addr b.base b.width i) = b.logical[i]?) ∧
  (∀ i, b.logical.size ≤ i → i < b.capacity → b.cells (addr b.base b.width i) = none)

/-- A read consults physical cells only after decoding an aligned in-range
slot, while zero-sized values are logically indexed. -/
def read {α : Type} (b : Block α) (i : Nat) : Option α :=
  if b.width = 0 then b.logical[i]?
  else (decode b.base b.width b.logical.size (addr b.base b.width i)).bind
    (fun j => b.cells (addr b.base b.width j))

theorem read_eq {α : Type} (b : Block α) (hw : 0 < b.width)
    (hr : Represents b) (i : Nat) : read b i = b.logical[i]? := by
  have hn : b.width ≠ 0 := Nat.ne_of_gt hw
  by_cases hi : i < b.logical.size
  · simp [read, hn, decode_addr b.base b.width b.logical.size i hw hi, hr.2.1 i hi]
  · have hd : i * b.width / b.width = i := Nat.mul_div_cancel i hw
    simp [read, hn, decode, addr, hd, hi]

theorem read_zst {α : Type} (b : Block α) (hw : b.width = 0) (i : Nat) :
    read b i = b.logical[i]? := by
  simp [read, hw]

theorem read_spare {α : Type} (b : Block α) (hw : 0 < b.width)
    (hr : Represents b) (i : Nat) (hi : b.logical.size ≤ i) :
    read b i = none := by
  rw [read_eq b hw hr]
  simp [hi]

/-- Copy the initialized physical prefix into a new allocation. Old and new
bases and physical capacities are independent; spare cells are not copied. -/
def relocate {α : Type} (b : Block α) (newBase newCapacity : Nat) : Block α :=
  { base := newBase, width := b.width, capacity := newCapacity
    logical := b.logical
    cells := fun address =>
      (decode newBase b.width b.logical.size address).bind
        (fun j => b.cells (addr b.base b.width j)) }

theorem relocate_represents {α : Type} (b : Block α) (newBase newCapacity : Nat)
    (hw : 0 < b.width) (hr : Represents b)
    (hcap : b.logical.size ≤ newCapacity) :
    Represents (relocate b newBase newCapacity) := by
  refine ⟨hcap, ?_, ?_⟩
  · intro i hi
    change i < b.logical.size at hi
    simp [relocate, decode_addr newBase b.width b.logical.size i hw hi,
      hr.2.1 i hi]
  · intro i hi _
    change b.logical.size ≤ i at hi
    have hn : b.width ≠ 0 := Nat.ne_of_gt hw
    have hd : i * b.width / b.width = i := Nat.mul_div_cancel i hw
    have hbase : ¬ newBase + i * b.width < newBase := by omega
    have hnot : ¬ i < b.logical.size := Nat.not_lt_of_ge hi
    simp [relocate, decode, addr, hn, hd, hnot, hbase]

theorem relocate_preserves_reads {α : Type} (b : Block α) (newBase newCapacity : Nat)
    (hw : 0 < b.width) (hr : Represents b)
    (hcap : b.logical.size ≤ newCapacity) (i : Nat) :
    read (relocate b newBase newCapacity) i = read b i := by
  have hw' : 0 < (relocate b newBase newCapacity).width := hw
  rw [read_eq (relocate b newBase newCapacity) hw'
      (relocate_represents b newBase newCapacity hw hr hcap),
    read_eq b hw hr]
  rfl

/-- Store writes the typed slot at the exact starting address. The ZST case
has no byte location and is represented only by the updated logical array. -/
def store {α : Type} (b : Block α) (i : Nat) (value : α)
    (hi : i < b.logical.size) : Block α :=
  ⟨b.base, b.width, b.capacity, b.logical.set i value hi,
    fun address => if b.width != 0 && address = addr b.base b.width i
      then some value else b.cells address⟩

theorem store_sibling {α : Type} (b : Block α) (i j : Nat) (value : α)
    (hi : i < b.logical.size) (hw : 0 < b.width) (hij : i ≠ j) :
    (store b i value hi).cells (addr b.base b.width j) =
      b.cells (addr b.base b.width j) := by
  have haddr : addr b.base b.width j ≠ addr b.base b.width i := by
    intro h
    exact hij ((addr_injective b.base b.width hw) h.symm)
  simp [store, haddr]

theorem store_slot {α : Type} (b : Block α) (i : Nat) (value : α)
    (hi : i < b.logical.size) (hw : 0 < b.width) :
    (store b i value hi).cells (addr b.base b.width i) = some value := by
  simp [store, Nat.ne_of_gt hw]

theorem store_other_byte {α : Type} (b : Block α) (i byte : Nat) (value : α)
    (hi : i < b.logical.size) (h : byte ≠ addr b.base b.width i) :
    (store b i value hi).cells byte = b.cells byte := by
  simp [store, h]

/-- A successful in-bounds positive-width write preserves the correspondence
with an independently keyed heap, including its unreadable spare slots. -/
theorem store_represents {α : Type} (b : Block α) (i : Nat) (value : α)
    (hi : i < b.logical.size) (hw : 0 < b.width)
    (hr : Represents b) : Represents (store b i value hi) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [store] using hr.1
  · intro j hj
    have hj' : j < b.logical.size := by simpa [store] using hj
    by_cases hji : j = i
    · subst j
      simp [store, Nat.ne_of_gt hw, hi]
    · have haddr : addr b.base b.width j ≠ addr b.base b.width i := by
        intro h
        exact hji ((addr_injective b.base b.width hw) h)
      have hget : (b.logical.set i value hi)[j]? = b.logical[j]? :=
        Array.getElem?_set_ne hi (Ne.symm hji)
      simp [store, haddr, hr.2.1 j hj', hget]
  · intro j hj hc
    have hj' : b.logical.size ≤ j := by simpa [store] using hj
    have hji : j ≠ i := by omega
    have haddr : addr b.base b.width j ≠ addr b.base b.width i := by
      intro h
      exact hji ((addr_injective b.base b.width hw) h)
    simpa [store, haddr] using hr.2.2 j hj' hc

theorem store_zst_cells {α : Type} (b : Block α) (i : Nat) (value : α)
    (hi : i < b.logical.size) (hw : b.width = 0) (byte : Nat) :
    (store b i value hi).cells byte = b.cells byte := by
  simp [store, hw]

theorem store_zst_read_updated {α : Type} (b : Block α) (i : Nat) (value : α)
    (hi : i < b.logical.size) (hw : b.width = 0) :
    read (store b i value hi) i = some value := by
  rw [read_zst _ (by simpa [store] using hw)]
  simp [store, hi]

theorem store_read_updated {α : Type} (b : Block α) (i : Nat) (value : α)
    (hi : i < b.logical.size) (hw : 0 < b.width)
    (hr : Represents b) :
    read (store b i value hi) i = some value := by
  rw [read_eq _ (by simpa [store] using hw) (store_represents b i value hi hw hr)]
  simp [store, hi]

theorem store_read_sibling {α : Type} (b : Block α) (i j : Nat) (value : α)
    (hi : i < b.logical.size) (hw : 0 < b.width)
    (hr : Represents b) (hij : i ≠ j) :
    read (store b i value hi) j = read b j := by
  rw [read_eq _ (by simpa [store] using hw) (store_represents b i value hi hw hr),
    read_eq b hw hr]
  simp [store, hij]

end Ral.ProofNative.Source.Physical
