-- Import-free: this file is concatenated after ProofNative.lean.
namespace Ral.ProofNative.Memory

/-- The runtime's logical byte bound. This bounds the requested limit, not
Vec.capacity(): Rust may reserve more storage than the advertised limit. -/
def budget : Nat := 64 * 1024 * 1024

inductive Kind where
  | seq | bytes
  deriving DecidableEq, Repr

/-- For a zero-sized T the element-count limit is still checked, but its
requested byte footprint is zero. bytes() does not have seq's size preflight. -/
def preflight (kind : Kind) (requested : Int) (itemBytes : Nat) : Except String Nat := do
  if requested < 0 then throw "resource: negative capacity"
  let n := requested.toNat
  if n > budget then throw "resource: capacity exceeds maximum"
  if kind == .seq && itemBytes > 0 && n > budget / itemBytes then
    throw "resource: sequence exceeds byte capacity"
  pure n

/-- Physical locations outside the initialized Vec prefix are not readable.
The optional slots model allocation, not permission to access spare capacity.
For ZST the slots are logical locations even though Rust allocates no bytes. -/
structure Store where
  slots : List (Option Int)
  logical : List Int
  physicalCapacity : Nat
  limit : Nat
  itemBytes : Nat
  frame : Nat
  deriving DecidableEq, Repr

def relation (s : Store) : Prop :=
  s.logical.length ≤ s.limit ∧ s.logical.length ≤ s.physicalCapacity ∧
  s.slots = s.logical.map some ∧ s.limit ≤ budget ∧
  (s.itemBytes = 0 ∨ s.limit ≤ budget / s.itemBytes)

def located (logical : List Int) (physicalCapacity limit itemBytes frame : Nat) : Store :=
  ⟨logical.map some, logical, physicalCapacity, limit, itemBytes, frame⟩

theorem located_relation (xs : List Int) (physicalCapacity limit itemBytes frame : Nat)
    (hlimit : xs.length ≤ limit) (hphysical : xs.length ≤ physicalCapacity)
    (hbudget : limit ≤ budget)
    (hbytes : itemBytes = 0 ∨ limit ≤ budget / itemBytes) :
    relation (located xs physicalCapacity limit itemBytes frame) := by
  exact ⟨hlimit, hphysical, rfl, hbudget, hbytes⟩

inductive Op where
  | append | set | push | pop | truncate | appendBytes
  deriving DecidableEq, Repr

/-- Signed operands are kept signed until the same first failing guard as
host.rs. Source is a borrowed immutable byte slice (caller-owned resource). -/
structure Request where
  op : Op
  index : Int := 0
  value : Int := 0
  count : Int := 0
  source : List Int := []
  deriving Repr

/-- Pure first-error kernel; allocation and tick failure are separate host
premises, so this statement only claims alignment when both succeed. -/
def attempt (s : Store) (r : Request) : Except String (Int × List Int) := do
  match r.op with
  | .append =>
      if s.logical.length == s.limit then throw "resource: sequence capacity exhausted"
      let updated := s.logical ++ [r.value]
      pure (Int.ofNat updated.length, updated)
  | .set =>
      if r.index < 0 then throw "bounds: negative index"
      if r.index.toNat >= s.logical.length then throw "bounds: index out of range"
      let updated := s.logical.set r.index.toNat r.value
      pure (Int.ofNat updated.length, updated)
  | .push =>
      if r.value < 0 || r.value > 255 then throw "bounds: byte outside 0..255"
      if s.logical.length == s.limit then throw "resource: byte builder capacity exhausted"
      let updated := s.logical ++ [r.value]
      pure (Int.ofNat updated.length, updated)
  | .pop =>
      if s.logical.isEmpty then throw "bounds: pop from empty sequence"
      pure (s.logical.getLast!, s.logical.dropLast)
  | .truncate =>
      if r.index < 0 then throw "bounds: negative truncate length"
      if r.index.toNat > s.logical.length then throw "bounds: truncate beyond sequence length"
      let updated := s.logical.take r.index.toNat
      pure (Int.ofNat updated.length, updated)
  | .appendBytes =>
      if r.index < 0 then throw "bounds: negative byte range start"
      if r.count < 0 then throw "bounds: negative byte range length"
      -- A nonempty source bound also rejects an empty range beyond its end.
      if r.index.toNat > r.source.length ||
          r.count.toNat > r.source.length - r.index.toNat then
        throw "bounds: invalid byte range"
      if r.count.toNat > s.limit - s.logical.length then
        throw "resource: byte builder capacity exhausted"
      let updated := s.logical ++ (r.source.drop r.index.toNat).take r.count.toNat
      pure (Int.ofNat updated.length, updated)

/-- The physical capacity may grow only for appending operations whose
existing physical allocation is full. A failing write cannot change it. -/
def capacityOK (r : Request) (before after : Store) (ok : Bool) : Bool :=
  if !ok then after.physicalCapacity == before.physicalCapacity
  else if r.op == .append || r.op == .push || r.op == .appendBytes then
    if after.logical.length ≤ before.physicalCapacity then
      after.physicalCapacity == before.physicalCapacity
    else before.physicalCapacity ≤ after.physicalCapacity &&
      after.logical.length ≤ after.physicalCapacity
  else after.physicalCapacity == before.physicalCapacity

/-- This is an observation checker, not a purported proof that arbitrary Rust
implements the model: it compares actual results and physically initialized
prefixes against the independently computed first-error transition. -/
def relationB (s : Store) : Bool :=
  decide (s.logical.length ≤ s.limit) &&
  decide (s.logical.length ≤ s.physicalCapacity) &&
  (s.slots == s.logical.map some) &&
  decide (s.limit ≤ budget) &&
  decide (s.itemBytes = 0 ∨ s.limit ≤ budget / s.itemBytes)

theorem relationB_sound (s : Store) (h : relationB s = true) : relation s := by
  simp only [relationB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  exact ⟨a, b, c, d, e⟩

def resultEq (left right : Except String Int) : Bool :=
  match left, right with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

def conforms (before after : Store) (r : Request) (actual : Except String Int) : Bool :=
  relationB before && relationB after &&
  before.limit == after.limit && before.itemBytes == after.itemBytes &&
  before.frame == after.frame &&
  match attempt before r with
  | .error e => resultEq actual (.error e) && after.logical == before.logical &&
      capacityOK r before after false
  | .ok (result, updated) => resultEq actual (.ok result) && after.logical == updated &&
      capacityOK r before after true

/-- An accepted native observation has the exact first abstract result/error.
On error the *entire* store is unchanged; on success its initialized slots
are exactly the computed list, while spare physical capacity may remain. -/
theorem conforms_exact (before after : Store) (r : Request)
    (actual : Except String Int) (h : conforms before after r actual = true) :
    relation before ∧ relation after ∧
    (match attempt before r with
     | .error e => actual = .error e ∧ after = before
     | .ok (n, xs) =>
         actual = .ok n ∧ after.logical = xs ∧ after.slots = xs.map some ∧
         capacityOK r before after true = true) := by
  simp only [conforms, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hb, ha⟩, hl⟩, hi⟩, hf⟩, hr⟩
  have rb := relationB_sound before hb
  have ra := relationB_sound after ha
  refine ⟨rb, ra, ?_⟩
  cases ht : attempt before r with
  | error e =>
      simp only [ht, Bool.and_eq_true, beq_iff_eq] at hr
      rcases hr with ⟨⟨he, hlogical⟩, hcapacity⟩
      have heq : actual = .error e := by
        cases actual with
        | error actualError => simpa [resultEq] using he
        | ok value => simp [resultEq] at he
      refine ⟨heq, ?_⟩
      have hslots : after.slots = before.slots := by
        calc
          after.slots = after.logical.map some := ra.2.2.1
          _ = before.logical.map some := congrArg (·.map some) hlogical
          _ = before.slots := rb.2.2.1.symm
      have hphysical : after.physicalCapacity = before.physicalCapacity := by
        simpa [capacityOK] using hcapacity
      cases before
      cases after
      simp_all
  | ok pair =>
      simp only [ht, Bool.and_eq_true, beq_iff_eq] at hr
      rcases hr with ⟨⟨he, hlogical⟩, hcapacity⟩
      have heq : actual = .ok pair.1 := by
        cases actual with
        | error actualError => simp [resultEq] at he
        | ok value => simpa [resultEq] using he
      exact ⟨heq, hlogical, hlogical ▸ ra.2.2.1, hcapacity⟩

/-- Both branches of the boolean conformance checker establish the physical
initialized-prefix relation and the caller-owned frame/limit retention. -/
theorem conforms_sound (before after : Store) (r : Request)
    (actual : Except String Int) (h : conforms before after r actual = true) :
    relation before ∧ relation after ∧
    before.frame = after.frame ∧ before.limit = after.limit := by
  simp only [conforms, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hBefore, hAfter⟩, hLimit⟩, _hSize⟩, hFrame⟩, _hResult⟩
  exact ⟨relationB_sound before hBefore, relationB_sound after hAfter,
    hFrame, hLimit⟩

/-- Universal frame and no-partial-write laws do not depend on a finite test
corpus. The returned state is constructed only after successful preflight. -/
def transition (s : Store) (r : Request) : Except String Int × Store :=
  match attempt s r with
  | .error e => (.error e, s)
  | .ok (n, xs) => (.ok n, located xs (max s.physicalCapacity xs.length)
      s.limit s.itemBytes s.frame)

theorem transition_frame (s : Store) (r : Request) :
    (transition s r).2.frame = s.frame := by
  unfold transition
  split <;> rfl

theorem transition_failure_atomic (s : Store) (r : Request) (e : String)
    (h : (transition s r).1 = .error e) : (transition s r).2 = s := by
  cases ha : attempt s r with
  | error err => simp [transition, ha]
  | ok pair => simp [transition, ha] at h

theorem transition_success_retains_limit (s : Store) (r : Request) (n : Int)
    (h : (transition s r).1 = .ok n) :
    (transition s r).2.limit = s.limit ∧
    (transition s r).2.itemBytes = s.itemBytes := by
  cases ha : attempt s r with
  | error err => simp [transition, ha] at h
  | ok pair => simp [transition, ha, located]

/-- `allocationFails` is an actual try_reserve failure, which can occur only
when the physical Vec lacks space. The tick error has priority over operand,
bounds, capacity and allocator errors; all failures preserve every slot. -/
def resourceTransition (s : Store) (r : Request)
    (tickAllowed allocationFails : Bool) : Except String Int × Store :=
  if !tickAllowed then (.error "resource: step budget exhausted", s)
  else
    match attempt s r with
    | .error e => (.error e, s)
    | .ok (n, xs) =>
        if allocationFails && xs.length > s.physicalCapacity &&
            (r.op == .append || r.op == .push || r.op == .appendBytes) then
          (.error "resource: allocation failed", s)
        else (.ok n, located xs (max s.physicalCapacity xs.length)
          s.limit s.itemBytes s.frame)

@[simp] private theorem map_throw {α β : Type} (f : α → β) (e : String) :
    f <$> (throw e : Except String α) = .error e := rfl

@[simp] private theorem bind_throw {α β : Type} (e : String) (f : α → Except String β) :
    (throw e : Except String α) >>= f = .error e := rfl

/-- Each successful abstract operation respects the advertised logical limit;
no precondition on the length of the produced list is needed. -/
theorem attempt_success_bound (s : Store) (r : Request) (n : Int) (xs : List Int)
    (hs : s.logical.length ≤ s.limit)
    (ha : attempt s r = .ok (n, xs)) : xs.length ≤ s.limit := by
  cases r with
  | mk op index value count source =>
    cases op with
    | append =>
        by_cases hc : s.logical.length = s.limit
        · simp [attempt, hc] at ha
        · have hlt := Nat.lt_of_le_of_ne hs hc
          simp [attempt, hc] at ha
          cases ha
          simpa [List.length_append] using Nat.succ_le_of_lt hlt
    | set =>
        by_cases hn : index < 0
        · simp [attempt, hn] at ha
        · by_cases hi : index.toNat ≥ s.logical.length
          · simp [attempt, hn, hi] at ha
          · simp [attempt, hn, hi] at ha
            cases ha
            simpa [List.length_set] using hs
    | push =>
        by_cases hv : (decide (value < 0) || decide (value > 255)) = true
        · simp [attempt, hv] at ha
        · by_cases hc : s.logical.length = s.limit
          · simp [attempt, hv, hc] at ha
          · have hlt := Nat.lt_of_le_of_ne hs hc
            simp [attempt, hv, hc] at ha
            cases ha
            simpa [List.length_append] using Nat.succ_le_of_lt hlt
    | pop =>
        by_cases he : s.logical.isEmpty
        · simp [attempt, he] at ha
        · simp [attempt, he] at ha
          cases ha
          simp only [List.length_dropLast]
          omega
    | truncate =>
        by_cases hn : index < 0
        · simp [attempt, hn] at ha
        · by_cases hi : index.toNat > s.logical.length
          · simp [attempt, hn, hi] at ha
          · simp [attempt, hn, hi] at ha
            cases ha
            simp only [List.length_take]
            omega
    | appendBytes =>
        by_cases hn : index < 0
        · simp [attempt, hn] at ha
        · by_cases hc : count < 0
          · simp [attempt, hn, hc] at ha
          · by_cases hr : (source.length : Int) < index ∨
              (source.length - index.toNat : Nat) < count
            · simp [attempt, hn, hc, hr] at ha
            · by_cases hf : count.toNat > s.limit - s.logical.length
              · simp [attempt, hn, hc, hr, hf] at ha
              · simp [attempt, hn, hc, hr, hf] at ha
                cases ha
                have ht := List.length_take_le count.toNat (source.drop index.toNat)
                simp only [List.length_append] at *
                omega

/-- Related stores remain related under every operation and either resource
failure, including the tick that precedes all operand evaluation. -/
theorem resource_transition_relation (s : Store) (r : Request)
    (tickAllowed allocationFails : Bool) (hs : relation s) :
    relation (resourceTransition s r tickAllowed allocationFails).2 := by
  by_cases ht : tickAllowed
  · cases ha : attempt s r with
    | error e => simpa [resourceTransition, ht, ha] using hs
    | ok pair =>
      have hb : pair.2.length ≤ s.limit :=
        attempt_success_bound s r pair.1 pair.2 hs.1 ha
      by_cases hf : allocationFails && pair.2.length > s.physicalCapacity &&
          (r.op == .append || r.op == .push || r.op == .appendBytes)
      · simpa [resourceTransition, ht, ha, hf] using hs
      · simp only [resourceTransition, ht, ha, hf, Bool.false_eq_true, ↓reduceIte]
        exact located_relation pair.2 (max s.physicalCapacity pair.2.length)
          s.limit s.itemBytes s.frame hb (Nat.le_max_right _ _) hs.2.2.2.1 hs.2.2.2.2
  · simpa [resourceTransition, ht] using hs

/-- Every prefix of an arbitrary finite run retains the memory relation. -/
def resourceRun (s : Store) (steps : List (Request × Bool × Bool)) : Store :=
  steps.foldl (fun state step =>
    (resourceTransition state step.1 step.2.1 step.2.2).2) s

theorem resource_run_relation (s : Store) (steps : List (Request × Bool × Bool))
    (hs : relation s) : relation (resourceRun s steps) := by
  unfold resourceRun
  induction steps generalizing s with
  | nil => simpa using hs
  | cons step rest ih =>
      simp only [List.foldl_cons]
      exact ih _ (resource_transition_relation s step.1 step.2.1 step.2.2 hs)

theorem resource_transition_frame (s : Store) (r : Request)
    (tickAllowed allocationFails : Bool) :
    (resourceTransition s r tickAllowed allocationFails).2.frame = s.frame := by
  simp only [resourceTransition]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem resource_failure_atomic (s : Store) (r : Request)
    (tickAllowed allocationFails : Bool) (e : String)
    (h : (resourceTransition s r tickAllowed allocationFails).1 = .error e) :
    (resourceTransition s r tickAllowed allocationFails).2 = s := by
  by_cases ht : tickAllowed
  · cases ha : attempt s r with
    | error err => simp [resourceTransition, ht, ha]
    | ok pair =>
      by_cases hg : allocationFails && pair.2.length > s.physicalCapacity &&
          (r.op == .append || r.op == .push || r.op == .appendBytes)
      · simp [resourceTransition, ht, ha, hg]
      · simp [resourceTransition, ht, ha, hg] at h
  · simp [resourceTransition, ht]

-- TSV: kind, requested, itemBytes, op, index, value, count, source,
-- before, after, before physical capacity, after physical capacity,
-- before limit, after limit, before frame, after frame, ticks before,
-- ticks after, actual result.
-- Lists are comma-separated decimal bytes (or decimal ZST tags), empty = [].
private def parseNat (text : String) : Except String Nat :=
  match text.toNat? with
  | some n => .ok n
  | none => .error s!"not a Nat: {text}"
private def parseInt (text : String) : Except String Int :=
  match text.toInt? with
  | some n => .ok n
  | none => .error s!"not an Int: {text}"
private def parseList (text : String) : Except String (List Int) := do
  if text.isEmpty then return []
  (text.splitOn ",").mapM parseInt
private def parseResult (text : String) : Except String (Except String Int) := do
  if text.startsWith "ok:" then return .ok (← parseInt (text.drop 3 |>.toString))
  if text.startsWith "err:" then return .error (text.drop 4 |>.toString)
  throw s!"invalid native result: {text}"
private def parseKind (s : String) : Except String Kind :=
  if s == "seq" then .ok .seq else if s == "bytes" then .ok .bytes
  else .error s!"invalid kind: {s}"
private def parseOp (s : String) : Except String (Option Op) :=
  match s with
  | "create" => .ok none
  | "append" => .ok (some .append)
  | "set" => .ok (some .set)
  | "push" => .ok (some .push)
  | "pop" => .ok (some .pop)
  | "truncate" => .ok (some .truncate)
  | "appendBytes" => .ok (some .appendBytes)
  | _ => .error s!"invalid op: {s}"

private def checkLine (line : String) : Except String Unit := do
  let cols := line.splitOn "\t"
  if cols.length != 19 then throw s!"expected 19 columns, got {cols.length}"
  let get (n : Nat) := cols[n]!
  let kind ← parseKind (get 0)
  let requested ← parseInt (get 1)
  let itemBytes ← parseNat (get 2)
  let op ← parseOp (get 3)
  let index ← parseInt (get 4)
  let value ← parseInt (get 5)
  let count ← parseInt (get 6)
  let source ← parseList (get 7)
  let initial ← parseList (get 8)
  let final ← parseList (get 9)
  let beforePhysical ← parseNat (get 10)
  let afterPhysical ← parseNat (get 11)
  let beforeLimit ← parseNat (get 12)
  let afterLimit ← parseNat (get 13)
  let beforeFrame ← parseNat (get 14)
  let afterFrame ← parseNat (get 15)
  let ticksBefore ← parseNat (get 16)
  let ticksAfter ← parseNat (get 17)
  let actual ← parseResult (get 18)
  let bound := preflight kind requested itemBytes
  match op with
  | none =>
      if !resultEq (bound.map Int.ofNat) actual then throw s!"constructor first-error mismatch: {line}"
      if !initial.isEmpty || !final.isEmpty then throw "constructor changed initialized data"
      if beforePhysical != 0 then throw "constructor has preexisting physical allocation"
      if beforeFrame != afterFrame then throw "constructor changed caller frame"
      if ticksBefore != ticksAfter then throw "constructor ticked"
      match bound with
      | .error _ =>
          if afterPhysical != 0 || afterLimit != 0 then
            throw "failed constructor retained physical allocation"
      | .ok cap =>
          if afterLimit != cap then throw "constructor limit mismatch"
          if itemBytes == 0 then
            if afterPhysical < cap then throw "ZST physical capacity below logical limit"
          else if afterPhysical != 0 then
            throw "new non-ZST constructor already allocated physical capacity"
  | some operation =>
      let cap ← bound
      if beforeLimit != cap then throw "constructor capacity does not match model"
      let before := located initial beforePhysical beforeLimit itemBytes beforeFrame
      let after := located final afterPhysical afterLimit itemBytes afterFrame
      let req : Request := ⟨operation, index, value, count, source⟩
      if !relationB before || !relationB after then
        throw s!"invalid initialized-prefix memory relation: {line}"
      if ticksAfter != ticksBefore + 1 then throw s!"incorrect tick count: {line}"
      if ticksBefore >= 20_000_000 then
        if !resultEq actual (.error "resource: step budget exhausted") ||
            final != initial || afterPhysical != beforePhysical ||
            afterLimit != beforeLimit || afterFrame != beforeFrame then
          throw s!"tick failure partially wrote: {line}"
      else if !conforms before after req actual then
        throw s!"native transition mismatch: {line}"

/-- Runs against observations emitted by the trusted-source native probe.
Rejects empty input and malformed records; checked lines are not packet data. -/
def checkObservations (input : String) : Except String Nat := do
  let lines := (input.splitOn "\n").filter (!·.isEmpty)
  if lines.isEmpty then throw "no native observations"
  for line in lines do checkLine line
  pure lines.length

end Ral.ProofNative.Memory

#print axioms Ral.ProofNative.Memory.located_relation
#print axioms Ral.ProofNative.Memory.relationB_sound
#print axioms Ral.ProofNative.Memory.conforms_sound
#print axioms Ral.ProofNative.Memory.conforms_exact
#print axioms Ral.ProofNative.Memory.transition_frame
#print axioms Ral.ProofNative.Memory.transition_failure_atomic
#print axioms Ral.ProofNative.Memory.transition_success_retains_limit
#print axioms Ral.ProofNative.Memory.resource_transition_frame
#print axioms Ral.ProofNative.Memory.resource_failure_atomic
#print axioms Ral.ProofNative.Memory.attempt_success_bound
#print axioms Ral.ProofNative.Memory.resource_transition_relation
#print axioms Ral.ProofNative.Memory.resource_run_relation

-- `lean --run CONCATENATED.lean OBSERVATIONS.tsv` (Lean's standard Main entry).
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
      let input ← IO.FS.readFile file
      match Ral.ProofNative.Memory.checkObservations input with
      | .ok count => IO.println s!"memory native observations accepted: {count}"; return 0
      | .error e => IO.eprintln e; return 1
  | _ => IO.eprintln "usage: memory-check OBSERVATIONS.tsv"; return 2
