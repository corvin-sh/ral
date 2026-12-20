import Ral.DomainAuthority
import Ral.LibraryEquality
import Ral.BinaryNaturalData

namespace Ral.DomainStorage

/- Immutable local preparation data. SQLite and the filesystem are DISTINCT
   durability domains. No value of this type executes either adapter. Natural
   identifiers require an injective authenticated adapter representation; paths
   are constructed from canonical identifiers, never supplied as path strings.
   The separate old Storage proof remains unchanged. -/
def Slots : Nat → Ty
  | 0 => .unit
  | n + 1 => .product Library.BinaryNatural.type (Slots n)

def slots (n : Nat) (values : Nat → Nat) : Checked (Slots n) :=
  match n with
  | 0 => .unit
  | n + 1 => .pair (Library.BinaryNatural.encode (values 0)) (slots n (fun i => values (i + 1)))

def slot : {n : Nat} → Checked (Slots n) → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, value, 0 => Library.BinaryNatural.value value.parts.1
  | _ + 1, value, i + 1 => slot value.parts.2 i

theorem slot_slots (n i : Nat) (values : Nat → Nat) :
    slot (slots n values) i = if i < n then values i else 0 := by
  induction n generalizing i values with
  | zero => simp only [slots, slot, Nat.not_lt_zero, ↓reduceIte]
  | succ n ih =>
    cases i with
    | zero =>
      simp only [slots, slot, Slots, Checked.parts_pair,
        Library.BinaryNatural.value_encode, Nat.zero_lt_succ, ↓reduceIte]
    | succ i =>
      simp only [slots, slot, Slots, Checked.parts_pair, ih, Nat.succ_lt_succ_iff]

abbrev Bytes := Ty.list .nat
/-- store, owner, tenant, object, quota limit, used, reserved, max object size,
    version, phase, reservation settlement, committed digest. -/
abbrev State := Ty.product (Slots 12) Bytes
/-- store, owner, tenant, object, expected version, offset, expected digest,
    has expected digest; followed by actual request bytes. -/
abbrev Request := Ty.product (Slots 8) Bytes
/-- store, owner, tenant, object, version, observed size, observed digest,
    observation (0 unknown, 1 failed, 2 observed), file synced, final exists,
    rename completed, directory synced, database outcome (0 unknown, 1 failed,
    2 committed). These are observations, NOT an external-success allow bit. -/
abbrev Evidence := Slots 13
abbrev CoreInput := Ty.product State (.product Request Evidence)
abbrev Input := Ty.product DomainAuthority.Facts CoreInput
/-- Denied has no payload. Otherwise disposition and reason precede the entire
    old and proposed states. A prepared proposal is not an authoritative commit. -/
abbrev Result := Ty.sum .unit
  (.product .nat (.product .nat (.product State State)))

namespace Phase
def absent : Nat := 0
def staged : Nat := 1
def publishing : Nat := 2
def ready : Nat := 3
def deleted : Nat := 4
end Phase
namespace Settlement
def absent : Nat := 0
def reserved : Nat := 1
def consumed : Nat := 2
def returned : Nat := 3
end Settlement
namespace Disposition
def rejected : Nat := 0
def prepared : Nat := 1
def unknown : Nat := 2
def orphan : Nat := 3
end Disposition
namespace Reason
def none : Nat := 0
def identity : Nat := 1
def invalidState : Nat := 2
def quota : Nat := 3
def partConflict : Nat := 4
def evidenceMismatch : Nat := 5
def pending : Nat := 6
def incompatibleSettlement : Nat := 7
def staleVersion : Nat := 8
def filesystemFailure : Nat := 9
def databaseFailure : Nat := 10
end Reason

inductive Operation where
  | begin | part | finish | abort | delete | recover | read
  | replacePrepare | replaceResolve
  deriving DecidableEq, Repr

def number (s : Checked State) (i : Nat) : Nat := slot s.parts.1 i
def content (s : Checked State) : List (Checked .nat) := Library.sequenceValues s.parts.2

def visible (s : Checked State) : Prop := number s 9 = Phase.ready

def bounded (s : Checked State) : Prop := number s 5 + number s 6 ≤ number s 4

def sameOwner (before after : Checked State) : Prop :=
  number before 0 = number after 0 ∧ number before 1 = number after 1 ∧
  number before 2 = number after 2 ∧ number before 3 = number after 3

/-- Actual external interpretation of an observation is supplied separately.
    In particular no proof here authenticates the digest or concludes fsync
    durability from a Boolean. The adapter must identify the exact file and
    provide a faithful size/hash observation and faithful sync/rename facts. -/
structure FilesystemInterpretation (e : Checked Evidence) where
  actualStore : Nat
  actualOwner : Nat
  actualTenant : Nat
  actualObject : Nat
  actualVersion : Nat
  actualSize : Nat
  actualDigest : Nat
  actualBytes : List Nat
  sha256Encoding : List Nat → Nat
  actualSizeCorrect : actualSize = actualBytes.length
  actualDigestCorrect : actualDigest = sha256Encoding actualBytes
  fileSynced : Prop
  finalExists : Prop
  renamed : Prop
  directorySynced : Prop
  correctIdentity : slot e 0 = actualStore ∧ slot e 1 = actualOwner ∧
    slot e 2 = actualTenant ∧ slot e 3 = actualObject ∧ slot e 4 = actualVersion
  correctObservation : slot e 7 = 2 → slot e 5 = actualSize ∧ slot e 6 = actualDigest
  correctFileSync : slot e 8 = 1 → fileSynced
  correctFinal : slot e 9 = 1 → finalExists
  correctRename : slot e 10 = 1 → renamed
  correctDirectorySync : slot e 11 = 1 → directorySynced

/-- The database adapter must separately hold the current writer/CAS lock,
    authenticate current authority, and commit the whole proposed state atomically.
    A committed observation must refer to this exact before/proposal pair. -/
structure DatabaseInterpretation (before proposed : Checked State) (e : Checked Evidence) where
  observedBefore : Checked State
  observedAfter : Checked State
  committed : Bool
  writerLockHeld : Prop
  correctCommit : slot e 12 = 2 →
    committed = true ∧ observedBefore = before ∧ observedAfter = proposed ∧ writerLockHeld
  correctFailure : slot e 12 = 1 →
    committed = false ∧ observedBefore = before ∧ observedAfter = before

/-- The pure multipart mirror represents the committed prefix. Relating it to
    a native file requires this premise (or a separate checked native reader).
    It is not established by a matching length or an authentic digest alone. -/
def MultipartMirrorPremise (before : Checked State) (e : Checked Evidence)
    (facts : FilesystemInterpretation e) : Prop :=
  facts.actualBytes.take (content before).length = (content before).map Checked.asNat

/-- Describes, rather than discharges, the external two-domain premises. -/
structure ExternalPremises (before proposed : Checked State) (e : Checked Evidence) where
  filesystem : FilesystemInterpretation e
  database : DatabaseInterpretation before proposed e

end Ral.DomainStorage
