namespace Ral.ProofNative.Source.Atomic

abbrev Env := List (String × Place)
abbrev Slots := Array Image.Octets
abbrev Images := List (Pool.Key × Slots)

structure World where
  layouts : Storage.Table := []
  arena : Storage.Arena := {}
  images : Images := []
  cells : Array (Nat × Val) := #[]
  serial : Nat := 0
  names : Env := []
  scopes : List (Env × Nat) := []
  -- Earlier generations can be held by a suspended caller's operands.
  floor : Nat := 0
  returning : Option Val := none
  input : ByteArray := .empty
  output : ByteArray := .empty
  ticks : Nat := 0
  calls : Nat := 0
  arithmetic : Nat := 0
  loads : Nat := 0
  stores : Nat := 0
  encoded : Nat := 0
  decoded : Nat := 0

namespace Lifetime

def deref (w : World) (p : Place) : Option Val := do
  let (g,v) ← w.cells[p.slot]?
  if g = p.generation then some v else none

theorem stale_place (w : World) (p : Place) (g : Nat) (v : Val)
    (slot : w.cells[p.slot]? = some (g,v)) (stale : g ≠ p.generation) : deref w p = none := by
  simp [deref,slot,stale]

def slots (w : World) (b : Storage.Buffer) : Option Slots :=
  if Pool.live w.arena.pool b.key then w.images.lookup b.key else none

theorem dead_inaccessible (w : World) (b : Storage.Buffer) (dead : Pool.live w.arena.pool b.key = false) :
    slots w b = none := by simp [slots,dead]

/-- Even a coincidentally identical payload at a recycled address cannot
be read through a previously issued handle. -/
theorem stale_after_reuse (w : World) (b : Storage.Buffer) (s : Pool.State) (k : Pool.Key)
    (size align : Nat) (taken : Pool.alloc s size align = some (k,w.arena.pool))
    (old : b.generation ≤ s.issued) (same : b.base = k.base) : slots w b = none :=
  dead_inaccessible w b (Pool.alloc_old_handle_dead _ _ _ _ _ _ taken old same)

/-- A decoded image must be exactly the bytes for this logical value.
Reject missing, stale or mismatched content, never fall back to the array. -/
def checkedRead (v : Val) (bs : Image.Octets) : Option Val :=
  if Image.pack 256 v = some bs then Image.decode bs else none

theorem checkedRead_sound (v out : Val) (bs : Image.Octets) (h : checkedRead v bs = some out) : out = v := by
  unfold checkedRead at h
  split at h
  · rename_i ok
    exact Option.some.inj (h.symm.trans (Image.decode_written v bs ok))
  · cases h

def read (b : Storage.Buffer) (slots : Slots) (i : Nat) (expected : Val) : Option Val :=
  (Physical.load b.base b.shape.size slots i).bind (checkedRead expected)

/-- Slot address decoding and payload decoding compose, independently of
the base selected during relocation. -/
theorem store_read (b : Storage.Buffer) (slots : Slots) (i : Nat) (v : Val) (bs : Image.Octets)
    (hi : i < slots.size) (written : Image.pack 256 v = some bs) :
    read b (slots.set i bs hi) i v = some v := by
  simp [read,Physical.load_eq,hi,checkedRead,written,Image.decode_written v bs written]

private def own (b : Storage.Buffer) : List Pool.Key := if b.generation = 0 then [] else [b.key]

/-- Traverse data, not just local variable names: a moved buffer may be
inside an outer sequence, a record or a returned sum payload. -/
def roots : Nat → Val → Option (List Pool.Key)
  | 0, _ => none
  | _+1, .bytes b _ => some (own b)
  | n+1, .seq b xs => do
    let mut keys := own b
    for v in xs do keys := (← roots n v) ++ keys
    return keys
  | n+1, .record fs => do
    let mut keys := []
    for (_,v) in fs do keys := (← roots n v) ++ keys
    return keys
  | n+1, .tag _ (some v) => roots n v
  | _+1, _ => some []

/-- Bulk retirement has the same live domain as retaining precisely the
protected handles. The region geometry and generation counter do not change. -/
def sweep (s : Pool.State) (keep : Pool.Key → Bool) : Pool.State :=
  let survivors := s.active.filter keep
  {s with active := survivors, freed := s.freed + (s.active.length - survivors.length)}

theorem sweep_live (s : Pool.State) (keep : Pool.Key → Bool) (k : Pool.Key) :
    Pool.live (sweep s keep) k = (Pool.live s k && keep k) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Pool.live_iff_mem,Pool.live_iff_mem]
  exact List.mem_filter

theorem sweep_safe (s : Pool.State) (keep : Pool.Key → Bool) (ok : Pool.WellFormed s) :
    Pool.WellFormed (sweep s keep) := by
  obtain ⟨hn,hr,hp,ha,hu⟩ := ok
  exact ⟨hn,hr,hp,fun k h => ha k (List.mem_filter.mp h).1,
    fun k h l hl => hu k (List.mem_filter.mp h).1 l (List.mem_filter.mp hl).1⟩

theorem sweep_balance (s : Pool.State) (keep : Pool.Key → Bool) :
    (sweep s keep).freed + (sweep s keep).active.length = s.freed + s.active.length := by
  have bound := List.length_filter_le keep s.active
  simp only [sweep]
  omega

def retain (w : World) (keep : Pool.Key → Bool) : World :=
  let pool := sweep w.arena.pool keep
  {w with arena := {w.arena with pool}, images := w.images.filter fun (k,_) => Pool.live pool k}

def protectedBy (floor : Nat) (pinned : List Pool.Key) (k : Pool.Key) : Bool :=
  k.generation ≤ floor || pinned.contains k

theorem protected_live (w : World) (pinned : List Pool.Key) (k : Pool.Key)
    (live : Pool.live w.arena.pool k = true) (saved : k.generation ≤ w.floor ∨ k ∈ pinned) :
    Pool.live (retain w (protectedBy w.floor pinned)).arena.pool k = true := by
  simp [retain,sweep_live,live,protectedBy,saved]

def collect (w : World) : Except String World := do
  if w.arena.pool.issued ≤ w.floor then return w
  let mut pinned := []
  for (_,v) in w.cells do
    let some keys := roots 256 v | throw "model: ownership depth"
    pinned := keys ++ pinned
  if let some v := w.returning then
    let some keys := roots 256 v | throw "model: return depth"
    pinned := keys ++ pinned
  return retain w (protectedBy w.floor pinned)

/-- On either exit from integer main, no owner or pending operand escapes. -/
def finish (w : World) : World :=
  retain {w with cells := #[], names := [], scopes := [], returning := none, floor := 0} (fun _ => false)

theorem finish_empty (w : World) : Pool.keys (finish w).arena.pool = [] ∧ (finish w).images = [] := by
  simp [finish,retain,sweep,Pool.keys,Pool.live]

end Lifetime
end Ral.ProofNative.Source.Atomic
