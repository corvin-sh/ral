namespace Ral.ProofNative.Cursor

/-- Model of the owned immutable byte string and its exclusive mutable offset.
The runtime's Bytes allocation and i64 representation are trusted separately;
these laws assume a representable input length and offset, and each Nat
represents an input byte (0–255). -/
structure State where
  bytes : List Nat
  position : Nat
  deriving DecidableEq, Repr

inductive Error where
  | exhausted | invalidRange | invalidCursor
  deriving DecidableEq, Repr

structure Outcome (α : Type) where
  value : Except Error α
  state : State
  deriving Repr

def new (bytes : List Nat) : State := ⟨bytes, 0⟩

def valid (state : State) (count : Int) : Prop :=
  state.position ≤ state.bytes.length ∧ 0 ≤ count ∧
    count.toNat ≤ state.bytes.length - state.position

instance (state : State) (count : Int) : Decidable (valid state count) := by
  unfold valid
  infer_instance

def remaining (state : State) : Except Error Nat :=
  if state.position ≤ state.bytes.length then
    .ok (state.bytes.length - state.position)
  else .error .invalidCursor

/-- A missing byte fails without changing the source or position. -/
def read (state : State) : Outcome Nat :=
  match state.bytes[state.position]? with
  | none => ⟨.error .exhausted, state⟩
  | some byte => ⟨.ok byte, { state with position := state.position + 1 }⟩

/-- Range guards subtract only after checking position; the model uses
unbounded integers for requests, corresponding to checked i64 arithmetic. -/
def advance (state : State) (count : Int) : Outcome Nat :=
  if valid state count then
    ⟨.ok (state.position + count.toNat),
      { state with position := state.position + count.toNat }⟩
  else ⟨.error .invalidRange, state⟩

def take (state : State) (count : Int) : Outcome (List Nat) :=
  if valid state count then
    ⟨.ok ((state.bytes.drop state.position).take count.toNat),
      { state with position := state.position + count.toNat }⟩
  else ⟨.error .invalidRange, state⟩

theorem new_bounded (bytes : List Nat) :
    (new bytes).position ≤ (new bytes).bytes.length := by simp [new]

theorem remaining_bounded (state : State)
    (h : state.position ≤ state.bytes.length) :
    remaining state = .ok (state.bytes.length - state.position) := by
  simp [remaining, h]

theorem advance_bad (state : State) (count : Int)
    (h : ¬ valid state count) :
    advance state count = ⟨.error .invalidRange, state⟩ := by
  simp [advance, h]

theorem take_bad (state : State) (count : Int)
    (h : ¬ valid state count) :
    take state count = ⟨.error .invalidRange, state⟩ := by
  simp [take, h]

theorem advance_good (state : State) (count : Int)
    (h : valid state count) :
    advance state count =
      ⟨.ok (state.position + count.toNat),
       { state with position := state.position + count.toNat }⟩ := by
  simp [advance, h]

theorem advance_preserves_bounds (state : State) (count : Int)
    (h : valid state count) :
    (advance state count).state.position ≤ (advance state count).state.bytes.length := by
  rw [advance_good state count h]
  simp only [valid] at h
  change state.position + count.toNat ≤ state.bytes.length
  omega

theorem advance_preserves_bytes (state : State) (count : Int) :
    (advance state count).state.bytes = state.bytes := by
  by_cases h : valid state count <;> simp [advance, h]

theorem take_preserves_bytes (state : State) (count : Int) :
    (take state count).state.bytes = state.bytes := by
  by_cases h : valid state count <;> simp [take, h]

/-- A successful take returns exactly the requested half-open source range;
subsequent reads start at the first byte after that range. -/
theorem take_exact (state : State) (count : Int)
    (h : valid state count) :
    take state count =
      ⟨.ok ((state.bytes.drop state.position).take count.toNat),
       { state with position := state.position + count.toNat }⟩ := by
  simp [take, h]

theorem read_bad (state : State) (h : state.bytes[state.position]? = none) :
    read state = ⟨.error .exhausted, state⟩ := by simp [read, h]

theorem read_exact (state : State) (byte : Nat)
    (h : state.bytes[state.position]? = some byte) :
    read state = ⟨.ok byte, { state with position := state.position + 1 }⟩ := by
  simp [read, h]

theorem read_in_bounds (state : State)
    (h : state.position < state.bytes.length) :
    read state =
      ⟨.ok state.bytes[state.position],
       { state with position := state.position + 1 }⟩ := by
  exact read_exact state _ (List.getElem?_eq_getElem h)

theorem read_preserves_bounds (state : State)
    (h : state.position < state.bytes.length) :
    (read state).state.position ≤ (read state).state.bytes.length := by
  rw [read_in_bounds state h]
  change state.position + 1 ≤ state.bytes.length
  omega

/-- Two successful reads use adjacent positions in the original immutable
bytes, not a stale byte or an index beyond the one just consumed. -/
theorem read_pair_exact (state : State) (first second : Nat)
    (h₁ : state.bytes[state.position]? = some first)
    (h₂ : state.bytes[state.position + 1]? = some second) :
    let next := (read state).state
    (read state).value = .ok first ∧
      (read next).value = .ok second ∧
      (read next).state.position = state.position + 2 ∧
      (read next).state.bytes = state.bytes := by
  simp [read_exact state first h₁, read_exact, h₂, Nat.add_assoc]

/-- Composition holds when both requested ranges are valid; no intermediate
byte is skipped and the cursor does not modify its owned input. -/
theorem advance_composes (state : State) (a b : Nat)
    (ha : valid state (Int.ofNat a))
    (hb : valid (advance state (Int.ofNat a)).state (Int.ofNat b)) :
    advance (advance state (Int.ofNat a)).state (Int.ofNat b) =
      advance state (Int.ofNat (a + b)) := by
  have hsum : valid state (Int.ofNat (a + b)) := by
    rw [advance_good state (Int.ofNat a) ha] at hb
    simp only [valid] at ha hb ⊢
    simp at ha hb ⊢
    omega
  rw [advance_good state (Int.ofNat a) ha] at hb ⊢
  rw [advance_good _ (Int.ofNat b) hb]
  rw [advance_good state (Int.ofNat (a + b)) hsum]
  simp [Nat.add_assoc]
  omega

end Ral.ProofNative.Cursor
