import Ral.ProtocolData
import Ral.BinaryNaturalAdd
import Ral.BinaryNaturalSubtract
import Ral.DomainStream

namespace Ral.ResourceOwnership
open Library
abbrev Number := BinaryNatural.type
/-- Owner token, high-water token, independently active loan tokens, mode and
    binary stream accounting. Mode 0 exclusive, 1 shared, 2 mutable. -/
abbrev State := Ty.product Number (.product Number (.product (.list Number) (.product .nat
  (.product Number (.product Number (.product Number (.product Number .nat)))))))
abbrev Input := Ty.product State (.product Number Number)
abbrev Result := Ty.product .nat State
structure StateModel where
  owner : Nat
  epoch : Nat
  loans : List Nat
  mode : Nat
  capacity : Nat
  stream : DomainStream.Snapshot
  deriving DecidableEq, Repr

def encode (s : StateModel) : Checked State :=
  .pair (BinaryNatural.encode s.owner) (.pair (BinaryNatural.encode s.epoch)
    (.pair (sequence (s.loans.map BinaryNatural.encode)) (.pair (.nat s.mode)
      (.pair (BinaryNatural.encode s.capacity) (.pair (BinaryNatural.encode s.stream.read)
        (.pair (BinaryNatural.encode s.stream.pending)
          (.pair (BinaryNatural.encode s.stream.accepted) (.nat s.stream.status))))))))
def decode (x : Checked State) : StateModel :=
  let p := x.parts.2.parts.2.parts.2.parts.2
  ⟨BinaryNatural.value x.parts.1, BinaryNatural.value x.parts.2.parts.1,
    (sequenceValues x.parts.2.parts.2.parts.1).map BinaryNatural.value,
    x.parts.2.parts.2.parts.2.parts.1.asNat,
    BinaryNatural.value p.parts.1,
    ⟨BinaryNatural.value p.parts.2.parts.1, BinaryNatural.value p.parts.2.parts.2.parts.1,
      BinaryNatural.value p.parts.2.parts.2.parts.2.parts.1, p.parts.2.parts.2.parts.2.parts.2.asNat⟩⟩
@[simp] theorem decode_encode (s : StateModel) : decode (encode s) = s := by
  rcases s with ⟨owner, epoch, loans, mode, capacity, ⟨read, pending, accepted, status⟩⟩
  simp [decode, encode, Checked.parts_pair, Checked.asNat_nat,
    BinaryNatural.value_encode, sequenceValues_sequence, List.map_map, Function.comp_def]

inductive Operation where
  | move | shared | mutable | release | inspect | stream (op : DomainStream.Operation)
  deriving DecidableEq, Repr

/-- A mutable borrower may receive I/O fault/cancellation observations, but cannot
    transfer ownership or explicitly finish/close its owner's resource. -/
def mutableOperation (op : DomainStream.Operation) : Prop :=
  op = .read ∨ op = .accept ∨ op = .sourceFailure ∨ op = .sinkFailure ∨
    op = .sinkUnknown ∨ op = .transportClosed ∨ op = .cancel
instance (op : DomainStream.Operation) : Decidable (mutableOperation op) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

def initial (capacity : Nat) : StateModel := ⟨0, 0, [], 0, capacity, DomainStream.acquired⟩
def fresh (s : StateModel) : Nat := s.epoch + 1

def streamResult (s : StateModel) : DomainStream.Outcome → Nat × StateModel
  | .rejected reason _ => (reason + 1, s)
  | .advanced stream => (0, {s with stream})

/-- One serialized authority per resource address is a premise. There is no reset.
    Each shared loan has an independent token and can end in any order. -/
def transition (op : Operation) (s : StateModel) (token amount : Nat) : Nat × StateModel :=
  if 3 ≤ s.stream.status then (23, s) else
  match op with
  | .move => if token = s.owner ∧ s.mode = 0 then
      (0, {s with owner := fresh s, epoch := fresh s}) else (20, s)
  | .shared => if token = s.owner ∧ (s.mode = 0 ∨ s.mode = 1) then
      (0, {s with epoch := fresh s, loans := fresh s :: s.loans, mode := 1}) else (20, s)
  | .mutable => if token = s.owner ∧ s.mode = 0 then
      (0, {s with epoch := fresh s, loans := [fresh s], mode := 2}) else (20, s)
  | .release => if token ∈ s.loans ∧ (s.mode = 1 ∨ s.mode = 2) then
      let remaining := s.loans.filter (fun t => t != token)
      if remaining = [] then
        (0, {s with owner := fresh s, epoch := fresh s, loans := [], mode := 0})
      else (0, {s with loans := remaining})
    else (20, s)
  | .inspect => if (token = s.owner ∧ (s.mode = 0 ∨ s.mode = 1)) ∨
        (token ∈ s.loans ∧ (s.mode = 1 ∨ s.mode = 2)) then (0, s) else (20, s)
  | .stream operation =>
    if (token = s.owner ∧ s.mode = 0) ∨
        (token ∈ s.loans ∧ s.mode = 2 ∧ mutableOperation operation) then
      if operation = .read ∧ s.capacity < amount then (22, s) else
      streamResult s (DomainStream.transition operation s.stream amount)
    else (20, s)

def encodeResult (r : Nat × StateModel) : Checked Result := .pair (.nat r.1) (encode r.2)
/-- The accounting invariant is not assumed of arbitrary supplied snapshots. -/
def Valid (s : StateModel) : Prop :=
  s.owner ≤ s.epoch ∧ (∀ t ∈ s.loans, t ≤ s.epoch) ∧
    s.stream.pending ≤ s.capacity ∧ DomainStream.conserved s.stream

end Ral.ResourceOwnership
