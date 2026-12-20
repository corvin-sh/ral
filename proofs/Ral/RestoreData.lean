import Ral.WorkLifecycleData
import Ral.AuthorityLifecycle
import Ral.TransactionData
import Ral.StorageData
import Ral.DomainTableConstraint

namespace Ral.DomainRestore
open DomainWorkLifecycle

abbrev Bytes := Ty.list .nat
abbrev N := Library.BinaryNatural.type
/-- Authenticated source schema, not per-call success flags. Incompatible images
must first undergo the separately certified evolution; restore never fabricates
an old schema or an evolution attestation. -/
structure Policy where
  queue : Bool := true
  jobs : Bool := true
  security : Bool := true
  snapshots : Bool := true
  fences : Bool := true
  deriving DecidableEq

/-- Exact copied application/keyed/audit/inbox/outbox payload. Parameterization
preserves arbitrary typed contents without hashing, inspecting, or truncating
immutable history. Work is the actual lifecycle Row type; outbox delivery bits
and inbox receipts belong to immutable and are NOT reset. -/
abbrev Image (immutable : Ty) := Ty.product Bytes (.product immutable
  (.product (.list Row) (.product AuthorityLifecycle.stateTy
    (.product (.list Bytes) (.list Bytes)))))
/-- Source path, destination path, observed destination entry, proposed history,
actual staged schema, required schema, complete internal-table name catalog.
The adapter must supply faithful complete observations; path equality here is
byte equality, not a filesystem alias detector. No-replace publication supplies
the independent race protection. -/
abbrev Request := Ty.product Bytes (.product Bytes (.product (.option Bytes)
  (.product Bytes (.product Bytes (.product Bytes (.list Bytes))))))
abbrev Input (immutable : Ty) := Ty.product (Image immutable) Request
/-- 0 prepared; 1 invalid generation; 2 existing destination; 3 same path;
4 same generation; 5 incompatible schema; 6 unknown auxiliary table;
7 exhausted work token; 8 invalid/exhausted authority epoch.
All refusals carry the entire unchanged copied image. -/
abbrev Output (immutable : Ty) := Ty.product (Image immutable) .nat

/-- Staging phases: 0 prepared, 1 SQL committed, 2 self-contained image,
3 validated schema/generation, 4 file synced, 5 linked/published (parent sync
uncertain), 6 published/parent synced, 7 unpublished failure, 8 unpublished SQL
uncertainty, 9 hardlink outcome unknown. Phase 5 is deliberately sticky on
parent-sync failure; phase 9 cannot be upgraded by parent sync alone. -/
abbrev StageInput := Ty.product .nat .nat
/-- Host observation codes: 0 operation acknowledged, 1 definite failure,
2 outcome unknown. These are faithful adapter observations, not permissions. -/
inductive Stage where
  | commit | checkpoint | validate | syncFile | link | syncParent
  deriving DecidableEq

def stageBefore : Stage → Nat
  | .commit => 0 | .checkpoint => 1 | .validate => 2
  | .syncFile => 3 | .link => 4 | .syncParent => 5

/-- Source constants from restore.rs's complete auxiliary-state allowlist. -/
def knownAuxiliary : List String := [
  "ral_internal_operations", "ral_internal_migrations", "ral_internal_backfill",
  "ral_internal_retained_ids", "ral_internal_history", "ral_internal_snapshots",
  "ral_internal_audit", "ral_internal_fences", "ral_internal_sessions",
  "ral_internal_revocations", "ral_internal_challenges", "ral_internal_capabilities",
  "ral_internal_credentials", "ral_internal_multi_operations", "ral_internal_inbox",
  "ral_internal_outbox", "ral_internal_queue", "ral_internal_jobs"]

def bytes (s : String) : Checked Bytes :=
  Library.sequence (s.toUTF8.toList.map (fun b => Checked.nat b.toNat))

def generation (x : Checked (Image immutable)) := x.parts.1
def preserved (x : Checked (Image immutable)) := x.parts.2.parts.1
def workRows (x : Checked (Image immutable)) := x.parts.2.parts.2.parts.1
def authorityState (x : Checked (Image immutable)) := x.parts.2.parts.2.parts.2.parts.1
def snapshots (x : Checked (Image immutable)) := x.parts.2.parts.2.parts.2.parts.2.parts.1
def fences (x : Checked (Image immutable)) := x.parts.2.parts.2.parts.2.parts.2.parts.2

/-- Generic finite numeric product lenses. Recursion is on the fixed 21-field
schema, not on token values (which always use binary arithmetic). -/
def Slots : Nat → Ty
  | 0 => N
  | n + 1 => .product N (Slots n)

namespace Migration
abbrev Row := DomainTableConstraint.Source.Row
abbrev Raw := DomainTableConstraint.Source.ProtectedEvolution.RawInput
abbrev Context := DomainTableConstraint.Source.ProtectedEvolution.Context
abbrev Proposal := EvolutionData.Proposal Row Row Context
/-- Actual postmigration Accounts and Reservations, immutable keyed records,
updated complete migration catalog, exact schema/version, and unrelated copied
auxiliary contents. Pre-migration application bytes are not an invariant. -/
abbrev Payload (extras : Ty) := Ty.product (.list Row) (.product (.list Row)
  (.product (.list DomainTableConstraint.Source.ProtectedEvolution.SavedKey)
    (.product (.list EvolutionData.Metadata) (.product EvolutionData.Header extras))))
abbrev Input (extras : Ty) := Ty.product (Image extras) (.product Raw Request)
/-- Refusal retains the whole original snapshot. Pending contains the actual
certified atomic migration proposal. Only last-table cutover/completed status
can contain a restore proposal over the resulting typed postmigration image. -/
abbrev Result (extras : Ty) := Ty.sum (.product .nat (Input extras))
  (.sum Proposal (Output (Payload extras)))
def policy : Policy :=
  { queue := false, jobs := false, security := true, snapshots := true, fences := false }
end Migration

end Ral.DomainRestore
