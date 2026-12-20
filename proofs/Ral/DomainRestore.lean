import Ral.RestoreData
import Ral.DomainWorkLifecycle
import Ral.DomainSnapshot
import Ral.SourceTransaction
import Ral.DomainCoordination
import Ral.AtomicPreparation

namespace Ral.DomainRestore
open DomainWorkLifecycle Computation
attribute [local simp] Checked.parts_pair Checked.branch_left Checked.branch_right
private abbrev C := Computation
private def fst (x : C a (.product b c)) : C a b := x.compose Computation.first
private def snd (x : C a (.product b c)) : C a c := x.compose Computation.second
private def empty : C a (.list b) := constant (Library.sequence [])

/-- Total schema lenses; indices in this module are fixed source field indices. -/
def slotCode : (n i : Nat) → C (Slots n) N
  | 0, _ => identity
  | _ + 1, 0 => Computation.first
  | n + 1, i + 1 => Computation.second.compose (slotCode n i)
def replaceCode : (n i : Nat) → C (.product N (Slots n)) (Slots n)
  | 0, _ => Computation.first
  | _ + 1, 0 => pair (fst identity) (snd (snd identity))
  | n + 1, i + 1 => pair (fst (snd identity))
      ((pair (fst identity) (snd (snd identity))).compose (replaceCode n i))

/-- Structural lens laws avoid normalizing the concrete 21-field program and
its binary arithmetic while proving properties of one selected field. -/
theorem slot_replace_same (n i : Nat) (v : Checked N) (s : Checked (Slots n)) :
    (slotCode n i).model ((replaceCode n i).model (.pair v s)) = v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (slotCode n i).model ((replaceCode n i).model (.pair v s.parts.2)) = v
      exact ih i s.parts.2

theorem slot_before_replace (n i j : Nat) (before : i < j) (inside : j ≤ n)
    (v : Checked N) (s : Checked (Slots n)) :
    (slotCode n i).model ((replaceCode n j).model (.pair v s)) = (slotCode n i).model s := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i =>
        change (slotCode n i).model ((replaceCode n j).model (.pair v s.parts.2)) =
          (slotCode n i).model s.parts.2
        exact ih i j (by omega) (by omega) s.parts.2

private theorem compose_model (f : C a b) (g : C b c) (x : Checked a) :
    (f.compose g).model x = g.model (f.model x) := rfl
private theorem pair_model (f : C a b) (g : C a c) (x : Checked a) :
    (pair f g).model x = .pair (f.model x) (g.model x) := rfl
private theorem add_model_value (f g : C a N) (x : Checked a) :
    Library.BinaryNatural.value ((add f g).model x) =
      Library.BinaryNatural.value (f.model x) + Library.BinaryNatural.value (g.model x) :=
  Library.BinaryNatural.value_encode _

def numeric (r : C a Row) (i : Nat) : C a N := (fst r).compose (slotCode 20 i)
def rowHistory (r : C a Row) : C a Bytes := fst (snd (snd (snd r)))
def enabled (p : Policy) (r : C a Row) : C a .boolean :=
  either (both (bool p.queue) (equal (numeric r 9) (number 0)))
    (both (bool p.jobs) (equal (numeric r 9) (number 1)))
def active (r : C a Row) : C a .boolean :=
  either (equal (numeric r 10) (number 1))
    (both (equal (numeric r 9) (number 1))
      (either (equal (numeric r 10) (number 4)) (equal (numeric r 10) (number 6))))

/-- Slots 20 is definitionally the existing Work snapshot layout. Keeping that
single spelling inside the lens program avoids transparency-sensitive rewrites. -/
def snapshotActive : C (Slots 20) .boolean :=
  let n (i : Nat) := (identity : C (Slots 20) (Slots 20)).compose (slotCode 20 i)
  either (equal (n 10) (number 1))
    (both (equal (n 9) (number 1))
      (either (equal (n 10) (number 4)) (equal (n 10) (number 6))))

def rebindSnapshot : C (Slots 20) (Slots 20) :=
  let s : C (Slots 20) (Slots 20) := identity
  let n (i : Nat) := s.compose (slotCode 20 i)
  let isActive := snapshotActive
  let status := choose (equal (n 10) (number 1)) (number 0)
    (choose (both (equal (n 9) (number 1)) (equal (n 10) (number 4))) (number 5)
      (choose (both (equal (n 9) (number 1)) (equal (n 10) (number 6))) (number 7) (n 10)))
  let updated := (pair status s).compose (replaceCode 20 10)
  let updated := (pair (choose isActive (add (n 11) (number 1)) (n 11)) updated).compose (replaceCode 20 11)
  (pair (number 0) updated).compose (replaceCode 20 12)

def rebindRow (p : Policy) : C (.product Bytes Row) Row :=
  let r := snd identity
  choose (enabled p r)
    (pair ((fst r).compose rebindSnapshot)
      (pair (fst (snd r)) (pair (fst (snd (snd r)))
        (pair (fst identity) (snd (snd (snd (snd r)))))))) r

def rebindRows (p : Policy) : C (.product Bytes (.list Row)) (.list Row) :=
  fold (snd identity) empty
    (cons ((pair (fst (snd (snd identity))) (fst identity)).compose (rebindRow p))
      (fst (snd identity)))

def workAvailable (p : Policy) : C (.list Row) .boolean :=
  fold identity (bool true)
    (both (fst (snd identity))
      (negate (both (enabled p (fst identity))
        (both (active (fst identity))
          (negate (le (add (numeric (fst identity) 11) (number 1))
            (number DomainWork.machineMax)))))))

def generationValid : C Bytes .boolean :=
  let length : C Bytes .nat :=
    ⟨Library.length .nat, fun x => .nat (Library.sequenceValues x).length,
      DomainAuthority.length_checked_spec⟩
  let byte : C (.product .nat (.product .boolean Bytes)) .nat := fst identity
  let range (lo hi : Nat) := both (smallLe (small lo) byte) (smallLe byte (small hi))
  let allowed := either (range 48 57) (either (range 65 90)
    (either (range 97 122) (either (smallEqual byte (small 95)) (smallEqual byte (small 45)))))
  both (both (smallLe (small 16) length) (smallLe length (small 128)))
    (fold identity (bool true) (both allowed (fst (snd identity))))

def knownName : C Bytes .boolean :=
  knownAuxiliary.foldr (fun name rest => either (equalBytes identity (constant (bytes name))) rest) (bool false)
def knownCatalog : C (.list Bytes) .boolean :=
  fold identity (bool true) (both ((fst identity).compose knownName) (fst (snd identity)))

def image (x : C a (Input immutable)) : C a (Image immutable) := fst x
def request (x : C a (Input immutable)) : C a Request := snd x
def newGeneration (r : C a Request) : C a Bytes := fst (snd (snd (snd r)))
def oldGeneration (s : C a (Image immutable)) : C a Bytes := fst s
def immutableData (s : C a (Image immutable)) : C a immutable := fst (snd s)
def rows (s : C a (Image immutable)) : C a (.list Row) := fst (snd (snd s))
def auth (s : C a (Image immutable)) : C a AuthorityLifecycle.stateTy := fst (snd (snd (snd s)))
def savedSnapshots (s : C a (Image immutable)) : C a (.list Bytes) := fst (snd (snd (snd (snd s))))
def savedFences (s : C a (Image immutable)) : C a (.list Bytes) := snd (snd (snd (snd (snd s))))

def invalidation : C AuthorityLifecycle.stateTy (.option AuthorityLifecycle.stateTy) :=
  ⟨AuthorityLifecycle.invalidateAfterRestore,
    fun x => Library.optional (AuthorityLifecycle.invalidateModel x),
    AuthorityLifecycle.invalidateAfterRestore_spec⟩

def assemble (p : Policy) (s : C a (Image immutable)) (g : C a Bytes)
    (authority : C a AuthorityLifecycle.stateTy) : C a (Image immutable) :=
  pair g (pair (immutableData s)
    (pair ((pair g (rows s)).compose (rebindRows p))
      (pair authority (pair (if p.snapshots then empty else savedSnapshots s)
        (if p.fences then empty else savedFences s)))))

def refusal (code : Nat) (x : C a (Input immutable)) : C a (Output immutable) := pair (image x) (small code)

def prepare (p : Policy) : C (Input immutable) (Output immutable) :=
  let x : C (Input immutable) (Input immutable) := identity
  let s := image x
  let r := request x
  let g := newGeneration r
  let afterAuthority :=
    branch (if p.security then (auth s).compose invalidation else right (auth s))
      (refusal 8 (snd identity))
      (let original := snd identity
       pair (assemble p (image original) (newGeneration (request original)) (fst identity)) (small 0))
  choose (g.compose generationValid)
    (branch (fst (snd (snd r)))
      (let x := snd identity; let s := image x; let r := request x; let g := newGeneration r
       choose (equalBytes (fst r) (fst (snd r))) (refusal 3 x)
         (choose (equalBytes g (oldGeneration s)) (refusal 4 x)
           (choose (equalBytes (fst (snd (snd (snd (snd r)))))
             (fst (snd (snd (snd (snd (snd r)))))))
             (choose ((snd (snd (snd (snd (snd (snd r)))))).compose knownCatalog)
               (choose ((rows s).compose (workAvailable p))
                 (x.compose afterAuthority) (refusal 7 x)) (refusal 6 x)) (refusal 5 x))))
      (refusal 2 (snd identity)))
    (refusal 1 x)

abbrev Implementation (immutable : Ty) := Policy → PureFunction (Input immutable) (Output immutable)
def definition (immutable : Ty) : Module.Definition (Implementation immutable) :=
  ⟨⟨"domain.restore.preparation", 1⟩, fun p => (prepare p).code⟩
def specification (immutable : Ty) : Module.Specification (Implementation immutable) :=
  ⟨(definition immutable).identity, fun f => ∀ p x, (f p).meaning x = (prepare p).model x⟩
theorem certificate (immutable : Ty) : Module.Certificate True (specification immutable) (definition immutable) :=
  ⟨fun _ p => (prepare p).correct⟩
def client (p : Policy) : PureFunction (Input immutable) (Output immutable) :=
  (Module.importDefinition (definition immutable) (specification immutable) (certificate immutable) True.intro).val p
theorem client_spec (p : Policy) (x : Checked (Input immutable)) :
    (client p).meaning x = (prepare p).model x :=
  Module.import_sound (definition immutable) (specification immutable) (certificate immutable) True.intro p x

/-- Pure transition over faithful observations, not an invented filesystem
primitive. The same split database/filesystem boundary as StorageData applies.
In particular neither a local put nor COMMIT acknowledgement implies a durable
new destination. Unknown hardlink outcome retains terminal publication uncertainty;
a definitely failed no-replace link does not replace a racing target. -/
def advanceModel (stage : Stage) (phase outcome : Nat) : Nat :=
  if phase != stageBefore stage then phase else
  if outcome = 0 then stageBefore stage + 1 else
  match stage with
  | .commit => if outcome = 1 then 7 else 8
  | .syncParent => 5
  | .link => if outcome = 1 then 7 else 9
  | _ => 7

def advance (stage : Stage) : C StageInput .nat :=
  choose (smallEqual (fst identity) (small (stageBefore stage)))
    (choose (smallEqual (snd identity) (small 0)) (small (stageBefore stage + 1))
      (match stage with
      | .commit => choose (smallEqual (snd identity) (small 1)) (small 7) (small 8)
      | .syncParent => small 5
      | .link => choose (smallEqual (snd identity) (small 1)) (small 7) (small 9)
      | _ => small 7)) (fst identity)

theorem advance_spec (stage : Stage) (phase outcome : Nat) :
    (advance stage).code.meaning (.pair (.nat phase) (.nat outcome)) =
      .nat (advanceModel stage phase outcome) := by
  rw [Computation.correct]
  by_cases hp : phase = stageBefore stage
  · rw [hp]
    cases stage <;> by_cases ho : outcome = 0 <;> by_cases hf : outcome = 1 <;>
      simp [advance, advanceModel, stageBefore, smallEqual, equality, binary,
        choose, branch, branchModel, fst, snd, compose, Computation.first,
        Computation.second, identity, small, constant, pair, Checked.parts_pair,
        Checked.nat, Library.boolean, ho, hf]
  · cases stage <;>
      simp [advance, advanceModel, stageBefore, smallEqual, equality, binary,
        choose, branch, branchModel, fst, snd, compose, Computation.first,
        Computation.second, identity, small, constant, pair, Checked.parts_pair,
        Checked.nat, Library.boolean, stageBefore] at hp ⊢
    all_goals simp_all

theorem no_skipping_stages (stage : Stage) (phase outcome : Nat)
    (wrongStage : phase ≠ stageBefore stage) :
    (advance stage).code.meaning (.pair (.nat phase) (.nat outcome)) = .nat phase := by
  rw [advance_spec]
  simp [advanceModel, wrongStage]

theorem directory_failure_retains_publication :
    (advance .syncParent).code.meaning (.pair (.nat 5) (.nat 1)) = .nat 5 := by
  rw [Computation.correct]; rfl
theorem sql_uncertain_unpublished :
    (advance .commit).code.meaning (.pair (.nat 0) (.nat 2)) = .nat 8 := by
  rw [Computation.correct]; rfl
theorem link_unknown_not_rollback :
    (advance .link).code.meaning (.pair (.nat 4) (.nat 2)) = .nat 9 := by
  rw [Computation.correct]; rfl

/-- The existing local atomic publication construction is available only with
its actual effect-admission proof. It publishes a proposed staging image, not a
filesystem pathname, and does not upgrade unknown SQL outcome to retry. -/
def stagingPublication (p : Policy)
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (client (immutable := immutable) p).code) = true) :
    Term [Image immutable, Request] event [] .nat := AtomicPreparation.code (client p) silent

theorem stagingPublication_executes (p : Policy)
    (silent : Native.Effects.codeAllowed PureWorld.permissions (Native.compile (client (immutable := immutable) p).code) = true)
    (world : World [Image immutable, Request] event) (steps cells : Nat) :
    evaluate ((client p).steps (AtomicPreparation.input world) + 19 + steps)
      ((client p).cells (AtomicPreparation.input world) + 14 + cells)
      (stagingPublication p silent) Environment.empty world =
      .success ((client p).meaning (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world ((client p).meaning (AtomicPreparation.input world)).parts.1) steps cells :=
  AtomicPreparation.executes _ silent world steps cells

/-- Exact payload preservation, including keyed results, inbox receipts,
outbox delivery flags, audit and application rows, follows for every typed
payload. No assertion about an already published destination is inferred. -/
theorem assembled_preserves (p : Policy) (s : Checked (Image immutable))
    (g : Checked Bytes) (a : Checked AuthorityLifecycle.stateTy) :
    preserved ((assemble p (constant s) (constant g) (constant a) : C .unit (Image immutable)).code.meaning .unit) = preserved s := by
  rw [Computation.correct]; rfl

theorem assembled_snapshots (p : Policy) (s : Checked (Image immutable))
    (g : Checked Bytes) (a : Checked AuthorityLifecycle.stateTy) :
    snapshots ((assemble p (constant s) (constant g) (constant a) : C .unit (Image immutable)).code.meaning .unit) =
      if p.snapshots then Library.sequence [] else snapshots s := by
  rw [Computation.correct]; cases h : p.snapshots <;> simp [assemble, h, snapshots,
    Computation.pair, Computation.constant, empty, savedSnapshots, fst, snd, Computation.compose,
    Computation.first, Computation.second]

theorem assembled_fences (p : Policy) (s : Checked (Image immutable))
    (g : Checked Bytes) (a : Checked AuthorityLifecycle.stateTy) :
    fences ((assemble p (constant s) (constant g) (constant a) : C .unit (Image immutable)).code.meaning .unit) =
      if p.fences then Library.sequence [] else fences s := by
  rw [Computation.correct]; cases h : p.fences <;> simp [assemble, h, fences,
    Computation.pair, Computation.constant, empty, savedFences, snd, Computation.compose,
    Computation.second]

/-- Full byte-string history scope, shared by work requests and coordinator
namespace tuples. An old generation cannot select the new namespace. -/
theorem history_namespace_disjoint (old fresh : Checked Bytes) (distinct : old ≠ fresh)
    (suffix : Checked t) : (Checked.pair old suffix : Checked (.product Bytes t)) ≠ .pair fresh suffix := by
  intro h
  exact distinct (congrArg (fun x => x.parts.1) h)

/-- Transaction models use an injective generation-ID adapter. Once the adapter
maps the distinct restore history to a distinct ID, their existing guard runs
before copied keyed/inbox lookup; traces that exclude restore stay unchanged. -/
theorem old_transaction_rejected (policy : DomainTransaction.Policy)
    (business : TransactionData.Business state) (x : Checked (TransactionData.Input state))
    (allowed : DomainTransaction.authorized x = true)
    (old : DomainTransaction.currentGeneration x = false) :
    (DomainTransaction.prepare policy business).meaning x = .pair x.parts.1 TransactionData.stale :=
  DomainTransaction.stale_generation policy business x allowed old

theorem old_source_transaction_rejected (declaration : SourceTransaction.Declaration)
    (policy : DomainTransaction.Policy) (business : SourceTransaction.Business state)
    (x : Checked (SourceTransaction.Input state))
    (valid : SourceTransaction.shapeValid declaration x = true)
    (allowed : SourceTransaction.authorized x = true)
    (old : SourceTransaction.currentGeneration x = false) :
    (SourceTransaction.client declaration policy business).meaning x = .pair x.parts.1 SourceTransaction.stale := by
  simp [SourceTransaction.client_spec, SourceTransaction.model, valid, allowed, old]

/-- Post-COMMIT observations are compared in full. The host must read these
from the same staging image that it checkpoints, syncs and hardlinks. -/
def validateImage : C (.product Bytes (.product Bytes (.product Bytes Bytes))) .nat :=
  choose (both (equalBytes (fst identity) (fst (snd identity)))
    (equalBytes (fst (snd (snd identity))) (snd (snd (snd identity))))) (small 0) (small 1)
def checkpointImage : C Bytes .nat :=
  choose (equalBytes identity (constant (bytes "delete"))) (small 0) (small 1)

theorem snapshot_history_rejected (policy : SnapshotData.Policy)
    (x : Checked (SnapshotData.ContinueInput item aggregate))
    (old : x.parts.1.parts.2.parts.1.parts.2.parts.2 ≠
      x.parts.2.parts.1.parts.2.parts.1.parts.2.parts.2) :
    (DomainSnapshot.continueSnapshot policy item aggregate).meaning x = .left .unit :=
  DomainSnapshot.query_authority_history_mismatch policy x (Or.inr (Or.inr old))

theorem commit_uncertainty_does_not_authorize_retry :
    TransactionData.retryAuthorized (TransactionData.classify false false) = false :=
  TransactionData.unknown_not_retry

/-- Selecting a successful branch is a theorem about the actual P0 combinator,
not a new executable primitive or an input authorization bit. -/
theorem choose_true (test : C a .boolean) (yes no : C a b) (x : Checked a)
    (h : test.model x = Library.boolean true) :
    (choose test yes no).model x = yes.model x := by
  simp [choose, branch, branchModel, h, Library.boolean,
    compose, Computation.second]

theorem rebound_history (p : Policy) (g : Checked Bytes) (r : Checked Row)
    (owned : (enabled p (snd identity)).model (.pair g r) = Library.boolean true) :
    (rowHistory identity).model ((rebindRow p).code.meaning (.pair g r)) = g := by
  rw [Computation.correct]
  simp only [rebindRow]
  rw [choose_true _ _ _ _ owned]
  rfl

theorem rebound_expiry_zero (s : Checked (Slots 20)) :
    (slotCode 20 12).model (rebindSnapshot.code.meaning s) = Library.BinaryNatural.encode 0 := by
  rw [Computation.correct]
  rfl

theorem rebound_active_token (s : Checked (Slots 20))
    (leased : snapshotActive.model s = Library.boolean true) :
    Library.BinaryNatural.value ((slotCode 20 11).model (rebindSnapshot.code.meaning s)) =
      Library.BinaryNatural.value ((slotCode 20 11).model s) + 1 := by
  rw [Computation.correct]
  simp only [rebindSnapshot, compose_model, pair_model]
  rw [slot_before_replace 20 11 12 (by decide) (by decide)]
  rw [slot_replace_same]
  rw [choose_true _ _ _ _ leased, add_model_value]
  simp only [compose_model, Computation.identity, id_eq, Computation.number,
    Computation.constant, Library.BinaryNatural.value_encode]

theorem old_token_distinct (s : Checked (Slots 20))
    (leased : snapshotActive.model s = Library.boolean true) :
    Library.BinaryNatural.value ((slotCode 20 11).model (rebindSnapshot.code.meaning s)) ≠
      Library.BinaryNatural.value ((slotCode 20 11).model s) := by
  rw [rebound_active_token s leased]
  omega

/-- Instantiation of the concrete authority lifecycle: clearing only a wrapper
flag would not imply this theorem. Copied Session/rotated-credential records and
Capability records are rejected by the actual authentication algorithm. Static
operator-provisioned Scoped credentials are NOT covered: clearing credential
tombstones may leave them valid or make them valid again (security.rs 90–94).
The external operator configuration is not restored/revoked by this library. -/
theorem restored_bearers_rejected (old next : Checked AuthorityLifecycle.stateTy)
    (invalidated : AuthorityLifecycle.invalidateModel old = some next)
    (digest : Checked Bytes) (now : Checked N) :
    AuthorityLifecycle.authenticate.code.meaning
      (.pair (AuthorityLifecycle.bearerPrincipal 3 digest) (.pair next now)) = .left (.nat 401) ∧
    AuthorityLifecycle.authenticate.code.meaning
      (.pair (AuthorityLifecycle.bearerPrincipal 4 digest) (.pair next now)) = .left (.nat 401) :=
  AuthorityLifecycle.invalidated_authentication_rejected old next invalidated digest now

theorem coordinator_old_scope_rejected (s : DomainCoordination.Observation)
    (next : DomainCoordination.Program)
    (mismatch : DomainCoordination.text s 4 ≠ DomainCoordination.text s 5) :
    DomainCoordination.interpret s (DomainCoordination.resourceAfter next) = ⟨.lost, [], []⟩ := by
  have h : DomainCoordination.test s (.sameText 4 5) = false := by
    simp [DomainCoordination.test, mismatch]
  change (if DomainCoordination.test s (.sameText 4 5) then _ else _) = _
  rw [h]
  rfl

namespace Migration
open DomainTableConstraint.Source.ProtectedEvolution

/-- The actual existing public, source-instantiated migration implementations.
No claimed migration result or success Boolean is accepted as input. -/
def evolution (last : Bool) : C Raw (EvolutionData.Result Row Row Context) :=
  ⟨if last then reservationsClient else accountsClient,
    fun x => if boxAbsent.model x then
      EvolutionData.prepare (DomainTableConstraint.Source.ProtectedEvolution.policy (if last then 1 else 0))
        (bindContext.meaning x) else .left (.nat 10),
    by cases last <;> exact engine_spec _⟩

def sourceImage (x : C a (Input extras)) : C a (Image extras) := fst x
def sourceMigration (x : C a (Input extras)) : C a Raw := fst (snd x)
def restoreRequest (x : C a (Input extras)) : C a DomainRestore.Request := snd (snd x)
def proposedHeader (p : C a Proposal) : C a EvolutionData.Header :=
  fst (snd (snd (snd (snd (snd p)))))
def proposedContext (p : C a Proposal) : C a Context :=
  fst (snd (snd (snd (snd (snd (snd p))))))
def proposedMetadata (p : C a Proposal) : C a EvolutionData.Metadata := fst (snd p)
def proposedRows (p : C a Proposal) : C a (.list (EvolutionData.Row Row)) :=
  fst (snd (snd (snd (snd p))))
def otherMetadata (ctx : C a Context) : C a EvolutionData.Metadata := fst (snd ctx)
def otherTable (ctx : C a Context) : C a (.list Row) := fst (snd (snd (snd (snd ctx))))
def operationKeys (ctx : C a Context) :
    C a (.list DomainTableConstraint.Source.ProtectedEvolution.SavedKey) := snd (snd (snd (snd (snd ctx))))

def payloadRows (rows : C a (.list (EvolutionData.Row Row))) : C a (.list Row) :=
  fold rows empty (cons (snd (fst identity)) (fst (snd identity)))

/-- Action=4 carries the computed cutover rows. Action=5 is an already completed
table and carries no replacement rows, so retain its actual source-table rows.
The other table and exact historical keys come from the bound engine context. -/
def postMigration (p : C a Proposal) (x : C a (Input extras)) : C a (Payload extras) :=
  let ctx := proposedContext p
  let raw := sourceMigration x
  let completedRows := fst (fst (snd (snd (snd raw))))
  pair (otherTable ctx)
    (pair (payloadRows (choose (smallEqual (fst p) (small 4)) (proposedRows p) completedRows))
      (pair (operationKeys ctx)
        (pair (cons (otherMetadata ctx) (cons (proposedMetadata p) empty))
          (pair (proposedHeader p) (immutableData (sourceImage x))))))

def migratedImage (p : C a Proposal) (x : C a (Input extras)) : C a (Image (Payload extras)) :=
  let s := sourceImage x
  pair (oldGeneration s) (pair (postMigration p x)
    (pair (rows s) (pair (auth s) (pair (savedSnapshots s) (savedFences s)))))

def migratedRequest (p : C a Proposal) (x : C a (Input extras)) : C a DomainRestore.Request :=
  let r := restoreRequest x
  pair (fst r) (pair (fst (snd r)) (pair (fst (snd (snd r)))
    (pair (newGeneration r)
      (pair (fst (proposedHeader p))
        (pair (constant (schema false)) (snd (snd (snd (snd (snd (snd r)))))))))))

/-- Pending backfill/prune/refresh/account cutover is never a restore image.
The caller applies the emitted atomic proposal under the existing Evolution
adapter contract, rereads a complete snapshot, and invokes the next step.
No fixed iteration truncation or guessed schema is introduced. -/
def dispatch (last : Bool) : C (.product Proposal (Input extras)) (Result extras) :=
  let p := fst identity
  let x := snd identity
  choose (if last then either (smallEqual (fst p) (small 4)) (smallEqual (fst p) (small 5)) else bool false)
    (right (right ((pair (migratedImage p x) (migratedRequest p x)).compose
      (DomainRestore.prepare Migration.policy))))
    (right (left p))

def fail (code : C a .nat) (x : C a (Input extras)) : C a (Result extras) := left (pair code x)

/-- Full source preflight precedes migration. The migration snapshot must be
bound to the copied history and exact current schema. The target schema is
the concrete protected-migration declaration, not an arbitrary request string.
Codes 101–104 are restore preflight refusals; 109 is a binding refusal.
The original Evolution refusal code is retained unchanged in the same branch. -/
def step (last : Bool) : C (Input extras) (Result extras) :=
  let x : C (Input extras) (Input extras) := identity
  let s := sourceImage x
  let raw := sourceMigration x
  let r := restoreRequest x
  let histories := fst (snd raw)
  let bound := both (equalBytes (fst histories) (oldGeneration s))
    (both (equalBytes (snd histories) (oldGeneration s))
      (both (equalBytes (fst (fst raw)) (fst (snd (snd (snd (snd r))))))
        (equalBytes (fst (snd (snd (snd (snd (snd r)))))) (constant (schema false)))))
  let migrate := branch (raw.compose (evolution last))
    (fail (fst identity) (snd identity)) (dispatch last)
  choose ((newGeneration r).compose generationValid)
    (branch (fst (snd (snd r)))
      (let original := snd identity
       let req := restoreRequest original
       choose (equalBytes (fst req) (fst (snd req))) (fail (small 103) original)
         (choose (equalBytes (newGeneration req) (oldGeneration (sourceImage original)))
           (fail (small 104) original)
           (choose (original.compose bound) (original.compose migrate) (fail (small 109) original))))
      (fail (small 102) (snd identity)))
    (fail (small 101) x)

abbrev Interface (extras : Ty) := Bool → PureFunction (Input extras) (Result extras)
def definition (extras : Ty) : Module.Definition (Interface extras) :=
  ⟨⟨"domain.restore.protected-evolution", 1⟩, fun last => (step last).code⟩
def specification (extras : Ty) : Module.Specification (Interface extras) :=
  ⟨(definition extras).identity, fun f => ∀ last x, (f last).meaning x = (step last).model x⟩
theorem certificate (extras : Ty) : Module.Certificate True (specification extras) (definition extras) :=
  ⟨fun _ last => (step last).correct⟩
def client (last : Bool) : PureFunction (Input extras) (Result extras) :=
  (Module.importDefinition (definition extras) (specification extras) (certificate extras) True.intro).val last
theorem client_spec (last : Bool) (x : Checked (Input extras)) :
    (client last).meaning x = (step last).model x :=
  Module.import_sound (definition extras) (specification extras) (certificate extras) True.intro last x

theorem accounts_always_pending (p : Checked Proposal) (x : Checked (Input extras)) :
    (dispatch false).code.meaning (.pair p x) = .right (.left p) := by
  rw [Computation.correct]
  rfl

theorem postmigration_keys_preserved (p : Checked Proposal) (x : Checked (Input extras)) :
    ((postMigration (constant p) (constant x) : C .unit (Payload extras)).code.meaning .unit).parts.2.parts.2.parts.1 =
      (operationKeys (proposedContext (constant p)) : C .unit _).model .unit := by
  rw [Computation.correct]
  rfl

theorem postmigration_catalog_updated (p : Checked Proposal) (x : Checked (Input extras)) :
    ((postMigration (constant p) (constant x) : C .unit (Payload extras)).code.meaning .unit).parts.2.parts.2.parts.2.parts.1 =
      Library.sequence [(otherMetadata (proposedContext (constant p)) : C .unit _).model .unit,
        (proposedMetadata (constant p) : C .unit _).model .unit] := by
  rw [Computation.correct]
  rfl

end Migration

end Ral.DomainRestore
