import Ral.WorkLifecycleData
import Ral.TransactionData
import Ral.AtomicPreparation
import Ral.DomainStorage

namespace Ral.DomainWorkLifecycle
open Computation
private abbrev C := Computation
private def fst (x : C a (.product b c)) : C a b := x.compose Computation.first
private def snd (x : C a (.product b c)) : C a c := x.compose Computation.second
private def none : C a (.option b) := constant (.left .unit)
private def empty : C a (.list b) := constant (Library.sequence [])

private def sf : DomainWork.Field → C DomainWork.SnapshotTy N
  | .tenant => (fst identity)
  | .subject => (fst (snd identity))
  | .name => (fst (snd (snd identity)))
  | .key => (fst (snd (snd (snd identity))))
  | .target => (fst (snd (snd (snd (snd identity)))))
  | .ordinal => (fst (snd (snd (snd (snd (snd identity))))))
  | .payload => (fst (snd (snd (snd (snd (snd (snd identity)))))))
  | .version => (fst (snd (snd (snd (snd (snd (snd (snd identity))))))))
  | .generation => (fst (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))
  | .kind => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))
  | .status => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
  | .token => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))))
  | .expires => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))))
  | .attempts => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))))))
  | .maxAttempts => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))))))
  | .due => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))))))))
  | .checkpoint => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))))))))
  | .origin => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))))))))))
  | .cycle => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))))))))))
  | .period => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))))))))))))
  | .id => (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))))))))))))
private def rf : DomainWork.RequestField → C DomainWork.RequestTy N
  | .tenant => (fst identity)
  | .subject => (fst (snd identity))
  | .history => (fst (snd (snd identity)))
  | .currentHistory => (fst (snd (snd (snd identity))))
  | .version => (fst (snd (snd (snd (snd identity)))))
  | .token => (fst (snd (snd (snd (snd (snd identity))))))
  | .now => (fst (snd (snd (snd (snd (snd (snd identity)))))))
  | .leaseBase => (fst (snd (snd (snd (snd (snd (snd (snd identity))))))))
  | .duration => (fst (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))
  | .delay => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd identity))))))))))
  | .checkpoint => (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
  | .finalNow => (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd identity)))))))))))
private def mkSnapshot (f : DomainWork.Field → C a N) : C a DomainWork.SnapshotTy :=
  (pair (f .tenant) (pair (f .subject) (pair (f .name) (pair (f .key) (pair (f .target) (pair (f .ordinal) (pair (f .payload) (pair (f .version) (pair (f .generation) (pair (f .kind) (pair (f .status) (pair (f .token) (pair (f .expires) (pair (f .attempts) (pair (f .maxAttempts) (pair (f .due) (pair (f .checkpoint) (pair (f .origin) (pair (f .cycle) (pair (f .period) (f .id)))))))))))))))))))))
private def mkTiming (f : DomainWork.RequestField → C a N) : C a DomainWork.RequestTy :=
  (pair (f .tenant) (pair (f .subject) (pair (f .history) (pair (f .currentHistory) (pair (f .version) (pair (f .token) (pair (f .now) (pair (f .leaseBase) (pair (f .duration) (pair (f .delay) (pair (f .checkpoint) (f .finalNow))))))))))))

private def num (r : C a Row) (f : DomainWork.Field) : C a N := (fst r).compose (sf f)
private def name (r : C a Row) : C a Bytes := fst (snd r)
private def key (r : C a Row) : C a Bytes := fst (snd (snd r))
private def history (r : C a Row) : C a Bytes := fst (snd (snd (snd r)))
private def originDue (r : C a Row) : C a N := fst (snd (snd (snd (snd r))))
private def output (r : C a Row) : C a (.option Orders) := fst (snd (snd (snd (snd (snd r)))))
private def facts (r : C a Row) : C a DomainAuthority.Facts := fst (snd (snd (snd (snd (snd (snd r))))))
private def compensation (r : C a Row) : C a (.option Bytes) := snd (snd (snd (snd (snd (snd (snd r))))))
private def rowWith (r : C a Row) (s : C a DomainWork.SnapshotTy) : C a Row := pair s (snd r)
private def rowParts (s : C a DomainWork.SnapshotTy) (nm ky hist : C a Bytes) (due : C a N)
    (out : C a (.option Orders)) (auth : C a DomainAuthority.Facts) (comp : C a (.option Bytes)) : C a Row :=
  pair s (pair nm (pair ky (pair hist (pair due (pair out (pair auth comp))))))
private def template (x : C a Input) : C a Row := fst x
private def timing (x : C a Input) : C a DomainWork.RequestTy := fst (snd x)
private def currentHistory (x : C a Input) : C a Bytes := fst (snd (snd x))
private def eventId (x : C a Input) : C a Bytes := fst (snd (snd (snd x)))
private def state (x : C a Input) : C a State := snd (snd (snd (snd x)))
private def rows (x : C a Input) : C a (.list Row) := fst (state x)
private def events (x : C a Input) : C a (.list Event) := snd (state x)
private def time (x : C a Input) (f : DomainWork.RequestField) : C a N := (timing x).compose (rf f)
private def withState (x : C a Input) (s : C a State) : C a Input :=
  pair (template x) (pair (timing x) (pair (currentHistory x) (pair (eventId x) s)))
private def withTemplate (x : C a Input) (r : C a Row) : C a Input :=
  pair r (pair (timing x) (pair (currentHistory x) (pair (eventId x) (state x))))
private def result (code : Nat) (s : C a State) (row : C a (.option Row) := none)
    (command : C a (.option Command) := none) : C a Result :=
  pair (small code) (pair s (pair row command))
private def resultState (r : C a Result) : C a State := fst (snd r)
private def disclosed (r : C a Result) : C a (.option Row) := fst (snd (snd r))
private def error (code : Nat) (x : C a Input) : C a Result := result code (state x)
private theorem both_model (left right : C a .boolean) (input : Checked a) :
    (both left right).model input =
      Library.boolean (DomainAuthority.truth (left.model input) &&
        DomainAuthority.truth (right.model input)) := by
  simp only [Computation.both, Computation.choose, Computation.branch,
    Computation.branchModel, Computation.compose, Computation.second,
    Computation.bool, Computation.constant, Checked.parts_pair]
  have canonical : left.model input =
      Library.boolean (DomainAuthority.truth (left.model input)) :=
    (DomainAuthority.boolean_truth (left.model input)).symm
  cases h : DomainAuthority.truth (left.model input) with
  | false =>
    simp only [h] at canonical
    rw [canonical]
    rfl
  | true =>
    simp only [h] at canonical
    rw [canonical]
    exact (DomainAuthority.boolean_truth (right.model input)).symm

/-- Evaluate the second guard first while retaining the original Boolean model. -/
private def swappedBoth (left right : C a .boolean) : C a .boolean where
  code := (both right left).code
  model := (both left right).model
  correct input := by
    rw [(both right left).correct]
    simp only [both_model, Bool.and_comm]

private theorem choose_model (test : C a .boolean) (yes no : C a b) (input : Checked a) :
    (choose test yes no).model input =
      if DomainAuthority.truth (test.model input) then yes.model input else no.model input := by
  simp only [Computation.choose, Computation.branch, Computation.branchModel,
    Computation.compose, Computation.second, Checked.parts_pair]
  have canonical : test.model input =
      Library.boolean (DomainAuthority.truth (test.model input)) :=
    (DomainAuthority.boolean_truth (test.model input)).symm
  cases h : DomainAuthority.truth (test.model input) with
  | false =>
    simp only [h] at canonical
    rw [canonical]
    rfl
  | true =>
    simp only [h] at canonical
    rw [canonical]
    rfl

/-- Once a suffix has a predecessor, do not run another predecessor test.
    Keep the original disjunction model, including arbitrary Boolean inputs. -/
private def accumulatedEither (test acc : C a .boolean) : C a .boolean where
  code := (either acc test).code
  model := (either test acc).model
  correct input := by
    rw [(either acc test).correct]
    have disjunction (left right : C a .boolean) :
        (either left right).model input =
          Library.boolean (DomainAuthority.truth (left.model input) ||
            DomainAuthority.truth (right.model input)) := by
      simp only [Computation.either, choose_model, Computation.bool, Computation.constant]
      cases h : DomainAuthority.truth (left.model input) <;>
        simp [h, DomainAuthority.boolean_truth] <;> rfl
    rw [disjunction, disjunction, Bool.or_comm]

private def sameOwner (a b : C x Row) : C x .boolean :=
  both (equal (num a .tenant) (num b .tenant)) (equal (num a .subject) (num b .subject))
private def sameTable (a b : C x Row) : C x .boolean :=
  both (equal (num a .kind) (num b .kind)) (equalBytes (name a) (name b))
private def sameId (a b : C x Row) : C x .boolean :=
  swappedBoth (sameTable a b) (equal (num a .id) (num b .id))

private def sameIdModel (left right : Checked Row) : Checked .boolean :=
  Library.boolean
    ((decide ((sf .kind).model left.parts.1 = (sf .kind).model right.parts.1) &&
      decide (left.parts.2.parts.1 = right.parts.2.parts.1)) &&
      decide ((sf .id).model left.parts.1 = (sf .id).model right.parts.1))

private theorem sameId_model (left right : C a Row) (input : Checked a) :
    (sameId left right).model input = sameIdModel (left.model input) (right.model input) := by
  -- Eliminate decisions before rewriting their projected arguments: simplifying
  -- the propositions first leaves the original dependent instances behind.
  simp only [sameId, swappedBoth, both_model, sameTable, sameIdModel,
    num, name, Computation.equal, Computation.equalBytes, Computation.equality,
    Computation.binary, fst, snd, Computation.compose, Computation.pair,
    Computation.first, Computation.second, DomainAuthority.truth_boolean]
  apply congrArg Library.boolean
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [Checked.parts_pair]

private def isQueue (r : C a Row) := equal (num r .kind) (number 0)
private def isStatus (r : C a Row) (status : Nat) := equal (num r .status) (number status)
private def authorized (r : C a Row) := (facts r).compose authority
/-- Principal authentication and bounded live ancestry do not inspect a target
    row or source policy. Those checks occur only after the relevant lookup. -/
private def principal : C DomainAuthority.Facts .boolean :=
  both (fst identity) ((fst (snd (snd identity))).compose
    ⟨DomainAuthority.ancestry, fun x => Library.boolean (DomainAuthority.ancestryPermitted x),
      DomainAuthority.ancestry_spec⟩)
private def principalAuthorized (r : C a Row) := (facts r).compose principal
private def sameImmutable (a b : C x Row) : C x .boolean :=
  both (sameOwner a b)
    (both (equal (num a .target) (num b .target))
      (choose (isQueue a)
        (both (equalBytes (key a) (key b)) (both (equal (num a .payload) (num b .payload))
          (both (equal (num a .version) (num b .version)) (equal (num a .due) (num b .due)))))
        (both (equal (num a .checkpoint) (num b .origin)) (equal (num a .due) (originDue b)))))
private def findRow (x : C a Input) : C a (.option Row) :=
  fold (rows x) none
    (choose (sameId (fst identity) (template ((snd (snd identity)).compose x)))
      (right (fst identity)) (fst (snd identity)))
/-- Share the computed replacement across the entire fold, including its tests.
    This still replaces every match, including duplicate IDs. On an empty table
    the total replacement computation now runs once rather than not at all;
    exact credits change with the program and are never estimated by the model. -/
private def replaceShared (items : C a (.list item)) (next : C a item)
    (same : {context : Ty} → C context item → C context item → C context .boolean)
    (model : Checked item → Checked item → Checked .boolean)
    (specification : ∀ {context} (left right : C context item) (input : Checked context),
      (same left right).model input = model (left.model input) (right.model input)) :
    C a (.list item) where
  code := (bind next
    (fold ((snd identity).compose items) empty
      (let outer := snd (snd identity)
       let saved := fst outer
       cons (choose (same (fst identity) saved) saved (fst identity))
         (fst (snd identity))))).code
  model := (fold items empty
    (cons (choose (same (fst identity) ((snd (snd identity)).compose next))
      ((snd (snd identity)).compose next) (fst identity)) (fst (snd identity)))).model
  correct input := by
    rw [(bind next
      (fold ((snd identity).compose items) empty
        (let outer := snd (snd identity)
         let saved := fst outer
         cons (choose (same (fst identity) saved) saved (fst identity))
           (fst (snd identity))))).correct]
    simp only [Computation.bind, Computation.fold, Computation.cons,
      choose_model, specification, fst, snd, empty, Computation.constant,
      Computation.compose, Computation.first, Computation.second,
      Computation.identity, id, Checked.parts_pair]
    rfl

private def replaceRow (x : C a Input) (next : C a Row) : C a (.list Row) :=
  replaceShared (rows x) next sameId sameIdModel sameId_model
private def nextOrdinal : C Input N :=
  fold (rows identity) (number 0)
    (choose (sameTable (fst identity) (template (snd (snd identity))))
      (choose (le (add (num (fst identity) .ordinal) (number 1)) (fst (snd identity)))
        (fst (snd identity)) (add (num (fst identity) .ordinal) (number 1)))
      (fst (snd identity)))
private def newRow (x : C a Input) (ordinal : C a N) : C a Row :=
  let r := template x
  let snapshot := mkSnapshot fun f => match f with
    | .name | .key | .generation | .status | .token | .expires | .attempts | .cycle => number 0
    | .ordinal => choose (isQueue r) ordinal (number 0)
    | .origin => choose (isQueue r) (number 0) (num r .checkpoint)
    | _ => num r f
  rowParts snapshot (name r) (key r) (currentHistory x) (num r .due) none (facts r) (compensation r)
private def duplicateOrConflict : C (.product Row Input) Result :=
  let old := fst identity
  let x := snd identity
  choose (sameOwner (template x) old)
    (choose (both (equalBytes (currentHistory x) (history old)) (sameImmutable (template x) old))
      (result 2 (state x) (right old)) (error 12 x))
    (error 10 x)
private def insertRow : C Input Result :=
  bind nextOrdinal
    (let ordinal := fst identity
     let x := snd identity
     choose (either (negate (isQueue (template x))) (le ordinal (number DomainWork.machineMax)))
       (bind (newRow x ordinal)
         (let next := fst identity; let input := snd (snd identity)
          result 1 (pair (cons next (rows input)) (events input)) (right next)))
       (error 15 x))
private def keyValid : C Bytes .boolean :=
  fold identity (pair (number 0) (bool true))
    (pair (add (fst (fst (snd identity))) (number 1))
      (both (snd (fst (snd identity)))
        (smallLe (fst identity) (small 255)))) |>.compose
    (both (snd identity) (both (le (number 1) (fst identity)) (le (fst identity) (number 128))))

/-- runtime/work.rs enqueue and schedule, including immutable origin schedule
    comparison and global (not producer-local) queue ordinal allocation. -/
def enqueue : C Input Result :=
  let x : C Input Input := identity
  let r := template x
  choose (both (le (num r .id) (number DomainWork.machineMax))
      (both (le (num r .target) (number DomainWork.machineMax)) (le (num r .due) (number DomainWork.machineMax))))
    (choose (either (isQueue r) (equal (num r .kind) (number 1)))
      (choose (either (negate (isQueue r)) (equal (num r .version) (time x .version)))
        (choose (either (negate (isQueue r)) ((key r).compose keyValid))
          (choose (authorized r)
            (branch (findRow x) ((snd identity).compose insertRow) duplicateOrConflict)
            (error 10 x)) (error 14 x)) (error 13 x)) (error 14 x)) (error 14 x)

/-- Read authorization is supplied for status; history mismatch does not hide
    historical status, unlike claim/finalization. Serialized output is retained. -/
private def statusBody : C Input Result :=
  branch (findRow identity) (error 11 (snd identity))
    (let old := fst identity; let x := snd identity
     choose (both (sameOwner old (template x)) (authorized old))
       (result 3 (state x) (right old)) (error 10 x))
def status : C Input Result :=
  choose (principalAuthorized (template identity)) statusBody (error 10 identity)


/-- Prove the guard permutation with abstract computations before instantiating
    the complete row comparators; their implementations need not be unfolded. -/
private def predecessorGuards (table owner sameKey before active : C a .boolean) :
    C a .boolean where
  code := (both active (both sameKey (both before (both owner table)))).code
  model := (both table (both owner (both sameKey (both before active)))).model
  correct input := by
    rw [(both active (both sameKey (both before (both owner table)))).correct]
    simp only [both_model, DomainAuthority.truth_boolean,
      Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-- Reject inactive rows and different ordering keys before comparing ordinals.
    Only the P0 evaluation order changes; retain the original Boolean model.
    Exact step/cell counts are derived from the reordered program, not preserved
    from the old program or replaced by an adapter estimate. -/
private def predecessor (earlier candidate : C a Row) : C a .boolean :=
  predecessorGuards (sameTable earlier candidate) (sameOwner earlier candidate)
    (equalBytes (key earlier) (key candidate))
    (le (add (num earlier .ordinal) (number 1)) (num candidate .ordinal))
    (either (isStatus earlier 0) (isStatus earlier 1))
private def blocked : C (.product Row Input) .boolean :=
  fold (rows (snd identity)) (bool false)
    (either (predecessor (fst identity) (fst (snd (snd identity)))) (fst (snd identity)))
/-- Readiness precedes complete names; blocking remains strictly last.
    The model deliberately retains the original guard tree. The proof uses
    abstract predicates, so neither uniqueness nor nonempty tables is needed. -/
private def eligibilityGuards
    (table owner queue queueStatus due jobStatus jobDue clear : C a .boolean) :
    C a .boolean where
  code := (choose queue
    (both queueStatus (both due (both table (both owner clear))))
    (both jobStatus (both jobDue (both table owner)))).code
  model := (both table (both owner
    (choose queue (both due (both queueStatus clear)) (both jobDue jobStatus)))).model
  correct input := by
    rw [(choose queue
      (both queueStatus (both due (both table (both owner clear))))
      (both jobStatus (both jobDue (both table owner)))).correct]
    simp only [both_model, choose_model]
    cases h : DomainAuthority.truth (queue.model input) <;>
      simp [h, DomainAuthority.truth_boolean,
        Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

private def eligible : C (.product Row Input) .boolean :=
  let r := fst identity; let x := snd identity
  let expired := le (num r .expires) (time x .now)
  let due := le (num r .due) (time x .now)
  eligibilityGuards (sameTable r (template x)) (sameOwner r (template x)) (isQueue r)
    (either (isStatus r 0) (both (isStatus r 1) expired)) due
    (either (either (isStatus r 0) (isStatus r 7))
      (both expired (either (isStatus r 1) (either (isStatus r 4) (isStatus r 6)))))
    (either due (both (isStatus r 4) expired)) (negate blocked)
private def before (a b : C x Row) : C x .boolean :=
  either (le (add (num a .due) (number 1)) (num b .due))
    (both (equal (num a .due) (num b .due))
      (choose (isQueue a) (le (num a .ordinal) (num b .ordinal)) (le (num a .id) (num b .id))))

private abbrev BinaryKey := Ty.list Library.BinaryNatural.type
private abbrev CachedRow :=
  Ty.product Row (.product BinaryKey (.product .boolean N))
private abbrev CachedInput := Ty.product (.list CachedRow) Input

private def binaryKeyModel (bytes : Checked Bytes) : Checked BinaryKey :=
  Library.sequence ((Library.sequenceValues bytes).map
    (fun value => Library.BinaryNatural.encode value.asNat))

/-- Convert complete keys once per selection, not once per predecessor test.
    The existing converter handles arbitrary Nat atoms without a byte bound. -/
private def binaryKey : C Bytes BinaryKey where
  code := Library.map DomainStorage.Verified.authorityNatural.code
  model := binaryKeyModel
  correct bytes := by
    have mapped := Library.map_spec DomainStorage.Verified.authorityNatural.code
      (Library.sequenceValues bytes)
    rw [Library.sequence_sequenceValues] at mapped
    refine mapped.trans ?_
    unfold binaryKeyModel
    congr 1
    apply List.map_congr_left
    intro value _
    exact DomainStorage.Verified.authorityNatural.correct value

private theorem natural_eta (value : Checked .nat) :
    Checked.nat value.asNat = value := by
  obtain ⟨value, typed⟩ := value
  cases typed
  rfl

private theorem binaryKeyModel_injective : Function.Injective binaryKeyModel := by
  intro left right same
  have decoded := congrArg (fun value => Library.sequence
    ((Library.sequenceValues value).map
      (fun atom => Checked.nat (Library.BinaryNatural.value atom)))) same
  simpa only [binaryKeyModel, Library.sequenceValues_sequence, List.map_map,
    Function.comp_def, Library.BinaryNatural.value_encode, natural_eta,
    List.map_id', Library.sequence_sequenceValues] using decoded

/-- Row-local predecessor fields are invariant throughout one selection.
    Cache activity and the strict ordinal bound as well as the complete key:
    each is otherwise recomputed in every candidate's full-table scan. -/
private def cacheRow : C Row CachedRow :=
  pair identity (pair ((key identity).compose binaryKey)
    (pair (either (isStatus identity 0) (isStatus identity 1))
      (add (num identity .ordinal) (number 1))))

private def cacheRows : C Input (.list CachedRow) :=
  fold (rows identity) empty
    (cons ((fst identity).compose cacheRow) (fst (snd identity)))

private theorem cacheRows_model (input : Checked Input) :
    cacheRows.model input = Library.sequence
      ((Library.sequenceValues ((rows identity).model input)).map cacheRow.model) := by
  have mapped (values : List (Checked Row)) :
      values.foldr (fun head acc => Library.sequence
        (cacheRow.model head :: Library.sequenceValues acc)) (Library.sequence []) =
        Library.sequence (values.map cacheRow.model) := by
    induction values with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.foldr_cons, List.map_cons, ih, Library.sequenceValues_sequence]
  exact mapped (Library.sequenceValues ((rows identity).model input))

private def cachedPredecessor : C (.product CachedRow CachedRow) .boolean :=
  let left := fst (fst identity)
  let right := fst (snd identity)
  predecessorGuards (sameTable left right) (sameOwner left right)
    ((pair (fst (snd (fst identity))) (fst (snd (snd identity)))).compose
      (equality (Library.sequenceEquality Library.BinaryNatural.equality)))
    (le (snd (snd (snd (fst identity)))) (num right .ordinal))
    (fst (snd (snd (fst identity))))

private theorem cachedPredecessor_model (left right : Checked Row) :
    cachedPredecessor.model (.pair (cacheRow.model left) (cacheRow.model right)) =
      (predecessor (fst identity) (snd identity)).model (.pair left right) := by
  simp only [cachedPredecessor, predecessor, predecessorGuards, sameTable,
    sameOwner, isStatus, num, name, key, both_model, Computation.either,
    choose_model, Computation.bool, Computation.equal, Computation.equalBytes,
    Computation.le, Computation.add, Computation.number,
    Computation.equality, Computation.binary, cacheRow, Computation.compose,
    Computation.pair, Computation.identity, Computation.constant,
    binaryKey, fst, snd, Computation.first, Computation.second]
  apply congrArg Library.boolean
  apply Bool.eq_iff_iff.mpr
  simp only [DomainAuthority.truth_boolean, Bool.and_eq_true, decide_eq_true_eq]
  simp only [id_eq, Checked.parts_pair, binaryKeyModel_injective.eq_iff]
  rfl

private def predecessorValue (left right : Checked Row) : Checked .boolean :=
  (predecessor (fst identity) (snd identity)).model (.pair left right)

private theorem predecessor_model (left right : C a Row) (input : Checked a) :
    (predecessor left right).model input =
      predecessorValue (left.model input) (right.model input) := by
  simp only [predecessorValue, predecessor, predecessorGuards, sameTable,
    sameOwner, isStatus, num, name, key, both_model, Computation.either,
    choose_model, Computation.bool, Computation.equal, Computation.equalBytes,
    Computation.le, Computation.add, Computation.number,
    Computation.equality, Computation.binary, Computation.compose,
    Computation.pair, Computation.identity, Computation.constant,
    fst, snd, Computation.first, Computation.second]
  apply congrArg Library.boolean
  apply Bool.eq_iff_iff.mpr
  simp only [DomainAuthority.truth_boolean, Bool.and_eq_true, decide_eq_true_eq]
  simp only [id_eq, Checked.parts_pair]
  rfl

private def cachedBlocked : C (.product CachedRow CachedInput) .boolean :=
  fold (fst (snd identity)) (bool false)
    (accumulatedEither ((pair (fst identity) (fst (snd (snd identity)))).compose cachedPredecessor)
      (fst (snd identity)))

private theorem cachedBlocked_model (candidate : Checked Row) (input : Checked Input) :
    cachedBlocked.model (.pair (cacheRow.model candidate)
      (.pair (cacheRows.model input) input)) = blocked.model (.pair candidate input) := by
  simp only [cachedBlocked, blocked, Computation.fold, accumulatedEither, Computation.either,
    choose_model, Computation.bool, Computation.constant,
    Computation.compose, Computation.pair, Computation.identity,
    fst, snd, Computation.first, Computation.second, id_eq, Checked.parts_pair,
    cacheRows_model, Library.sequenceValues_sequence, List.foldr_map,
    cachedPredecessor_model, predecessor_model]
  rfl

private def cachedEligible : C (.product CachedRow CachedInput) .boolean :=
  let r := fst (fst identity)
  let x := snd (snd identity)
  let expired := le (num r .expires) (time x .now)
  let due := le (num r .due) (time x .now)
  eligibilityGuards (sameTable r (template x)) (sameOwner r (template x)) (isQueue r)
    (either (isStatus r 0) (both (isStatus r 1) expired)) due
    (either (either (isStatus r 0) (isStatus r 7))
      (both expired (either (isStatus r 1) (either (isStatus r 4) (isStatus r 6)))))
    (either due (both (isStatus r 4) expired)) (negate cachedBlocked)

private theorem cachedEligible_model (candidate : Checked Row) (input : Checked Input) :
    cachedEligible.model (.pair (cacheRow.model candidate)
      (.pair (cacheRows.model input) input)) = eligible.model (.pair candidate input) := by
  simp only [cachedEligible, eligible, eligibilityGuards, both_model, choose_model,
    Computation.negate, Computation.bool, Computation.constant, cachedBlocked_model]
  simp only [sameTable, sameOwner, isQueue, isStatus, num, time, timing,
    template, name, both_model, Computation.either, choose_model,
    Computation.bool, Computation.equal, Computation.equalBytes,
    Computation.le, Computation.number, Computation.equality, Computation.binary,
    Computation.pair, Computation.compose, Computation.identity, Computation.constant,
    cacheRow, binaryKey, fst, snd, Computation.first, Computation.second]
  apply congrArg Library.boolean
  apply Bool.eq_iff_iff.mpr
  simp only [DomainAuthority.truth_boolean, Bool.and_eq_true, decide_eq_true_eq]
  simp only [id_eq, Checked.parts_pair]
  rfl

private def beforeValue (left right : Checked Row) : Checked .boolean :=
  (before (fst identity) (snd identity)).model (.pair left right)

private theorem before_model (left right : C a Row) (input : Checked a) :
    (before left right).model input = beforeValue (left.model input) (right.model input) := by
  simp only [beforeValue, before, num, isQueue, both_model, Computation.either,
    choose_model, Computation.bool, Computation.equal, Computation.le,
    Computation.add, Computation.number, Computation.equality, Computation.binary,
    Computation.compose, Computation.pair, Computation.identity, Computation.constant,
    fst, snd, Computation.first, Computation.second]
  simp only [id_eq, Checked.parts_pair]
  rfl

private abbrev Candidate := Ty.sum .unit Row

private def cachedSelectStep : C (.product CachedRow (.product Candidate CachedInput)) Candidate :=
  let head := fst identity; let acc := fst (snd identity); let context := snd (snd identity)
  choose ((pair head context).compose cachedEligible)
    (branch acc (right (fst (fst (snd identity))))
      (let old := fst identity; let outer := snd identity; let candidate := fst (fst outer)
       choose (before candidate old) (right candidate) (right old))) acc

private def cachedSelect : C CachedInput Candidate :=
  fold (fst identity) none cachedSelectStep

private def uncachedSelectStep : C (.product Row (.product Candidate Input)) Candidate :=
  let head := fst identity; let acc := fst (snd identity); let x := snd (snd identity)
  choose ((pair head x).compose eligible)
    (branch acc (right (fst (snd identity)))
      (let old := fst identity; let outer := snd identity; let candidate := fst outer
       choose (before candidate old) (right candidate) (right old))) acc

/-- Retain the original full-table model, including its tie behavior. -/
private def uncachedSelect : C Input Candidate :=
  fold (rows identity) none uncachedSelectStep

private theorem compose_model (f : C a b) (g : C b c) (input : Checked a) :
    (f.compose g).model input = g.model (f.model input) := rfl
private theorem pair_model (f : C a b) (g : C a c) (input : Checked a) :
    (pair f g).model input = .pair (f.model input) (g.model input) := rfl
private theorem fst_model (f : C a (.product b c)) (input : Checked a) :
    (fst f).model input = (f.model input).parts.1 := rfl
private theorem snd_model (f : C a (.product b c)) (input : Checked a) :
    (snd f).model input = (f.model input).parts.2 := rfl
private theorem identity_model (input : Checked a) :
    (identity : C a a).model input = input := rfl
private theorem right_model (f : C a c) (input : Checked a) :
    (right (b := b) f).model input = (.right (f.model input) : Checked (.sum b c)) := rfl
private theorem branch_model (test : C a (.sum l r))
    (yes : C (.product l a) b) (no : C (.product r a) b) (input : Checked a) :
    (branch test yes no).model input =
      Computation.branchModel (test.model input) input yes.model no.model := rfl

private theorem cachedSelectStep_model (head : Checked Row) (acc : Checked Candidate)
    (input : Checked Input) :
    cachedSelectStep.model (.pair (cacheRow.model head)
      (.pair acc (.pair (cacheRows.model input) input))) =
      uncachedSelectStep.model (.pair head (.pair acc input)) := by
  have original (row : Checked Row) : (cacheRow.model row).parts.1 = row := rfl
  cases branch : acc.branch <;>
    simp only [cachedSelectStep, uncachedSelectStep, choose_model,
      compose_model, pair_model, identity_model, fst_model, snd_model,
      Checked.parts_pair, cachedEligible_model, branch_model,
      Computation.branchModel, right_model, before_model, branch, original]

private theorem cachedSelect_model (input : Checked Input) :
    cachedSelect.model (.pair (cacheRows.model input) input) = uncachedSelect.model input := by
  have values : Library.sequenceValues (cacheRows.model input) =
      (Library.sequenceValues ((rows identity).model input)).map cacheRow.model := by
    rw [cacheRows_model, Library.sequenceValues_sequence]
  change (Library.sequenceValues (cacheRows.model input)).foldr
    (fun head acc => cachedSelectStep.model
      (.pair head (.pair acc (.pair (cacheRows.model input) input)))) (.left .unit) =
    (Library.sequenceValues ((rows identity).model input)).foldr
      (fun head acc => uncachedSelectStep.model (.pair head (.pair acc input))) (.left .unit)
  rw [values]
  rw [List.foldr_map]
  simp only [cachedSelectStep_model]

/-- Keep candidate order, tie handling and the original all-input model.
    Cached keys, activity and ordinal bounds are rebuilt against the current
    rows on every selection; cleanup never reuses stale predecessor metadata. -/
def selectCandidate : C Input (.option Row) where
  code := (bind cacheRows cachedSelect).code
  model := uncachedSelect.model
  correct input := by
    rw [(bind cacheRows cachedSelect).correct]
    exact cachedSelect_model input

private def claimInput (r : C a Row) (x : C a Input) : C a DomainWork.Input :=
  let snapshot := mkSnapshot fun f => match f with
    | .name | .key | .generation => number 0
    | .status => choose (isStatus r 7) (number 0) (choose (isStatus r 6) (number 1) (num r f))
    | _ => num r f
  let request := mkTiming fun f => match f with
    | .history | .currentHistory => number 0
    | .tenant => num (template x) .tenant
    | .subject => num (template x) .subject
    | _ => time x f
  pair (facts r) (pair snapshot (pair request empty))
private def applyClaim : C (.product DomainWork.Result (.product Row Input)) Result :=
  branch (fst identity) (error 10 (snd (snd (snd identity))))
    (branch (fst identity)
      (let rejected := fst identity; let outer := snd (snd identity)
       let x := snd (snd outer)
       choose (smallEqual (fst rejected) (small DomainWork.exhausted)) (error 15 x)
         (choose (smallEqual (fst rejected) (small DomainWork.invalidInput)) (error 14 x)
           (choose (smallEqual (fst rejected) (small DomainWork.invalidState)) (error 17 x) (error 18 x))))
      (let prepared := fst identity; let outer := snd (snd identity)
       let old := fst (snd outer); let x := snd (snd outer)
       let snapshot := fst prepared
       let corrected := mkSnapshot fun f => match f with
         | .status => choose (both (either (isStatus old 7) (isStatus old 6))
             (equal (snapshot.compose (sf .status)) (number 1))) (number 6) (snapshot.compose (sf f))
         | _ => snapshot.compose (sf f)
       let next := rowWith old corrected
       let updated := pair (replaceRow x next) (events x)
       choose (either (isStatus next 3) (isStatus next 5))
         (result 0 updated) (result 4 updated (right next))))
private def claimCandidate : C (.product Row Input) Result :=
  let r := fst identity; let x := snd identity
  choose (authorized r)
    (choose (equalBytes (history r) (currentHistory x))
      (choose (either (negate (isQueue r)) (equal (num r .version) (time x .version)))
        (bind ((claimInput r x).compose (work .claim)) applyClaim)
        (error 13 x)) (error 16 x)) (error 10 x)
private def claimStep : C (.product Result Input) Result :=
  let acc := fst identity; let original := snd identity
  choose (smallEqual (fst acc) (small 0))
    (bind (withState original (resultState acc))
      (let x := fst identity
       branch (x.compose selectCandidate) (result 7 (state (fst (snd identity))))
         (let selected := fst identity; let updatedInput := fst (snd identity)
          (pair selected updatedInput).compose claimCandidate))) acc
private def claimLoop : C Input Result :=
  fold (constant (Library.sequence (List.replicate 128 (Checked.unit))))
    (result 0 (state identity))
    ((pair (fst (snd identity)) (snd (snd identity))).compose claimStep)

/-- At most 128 selected rows are processed. Cleanup is committed on idle,
    but any later error rolls the complete local transaction back. -/
private def claimBody : C Input Result :=
  let x : C Input Input := identity
  choose (both (le (number 1) (time x .duration))
      (both (le (time x .duration) (number 86400000))
        (le (add (time x .leaseBase) (time x .duration)) (number DomainWork.machineMax))))
    (bind claimLoop
      (let outcome := fst identity; let original := snd identity
       choose (smallLe (fst outcome) (small 9))
         (choose (smallEqual (fst outcome) (small 7)) (result 0 (resultState outcome)) outcome)
         (pair (fst outcome) (pair (state original) (pair none none))))) (error 14 x)
/-- For table-wide operations the template facts describe current principal
    authority; each selected row separately carries freshly bound target facts. -/
def claim : C Input Result :=
  choose (principalAuthorized (template identity)) claimBody (error 10 identity)

private def eventKey (e : C a Event) := fst e
private def eventRow (e : C a Event) := fst (snd e)
private def eventFacts (e : C a Event) := fst (snd (snd e))
private def delivered (e : C a Event) := snd (snd (snd e))
private def findEvent : C Input (.option Event) :=
  fold (events identity) none
    (choose (equalBytes (eventKey (fst identity)) (eventId (snd (snd identity))))
      (right (fst identity)) (fst (snd identity)))
private def markDelivered (x : C a Input) : C a (.list Event) :=
  fold (events x) empty
    (let e := fst identity; let input := (snd (snd identity)).compose x
     cons (choose (equalBytes (eventKey e) (eventId input))
       (pair (eventKey e) (pair (eventRow e) (pair (eventFacts e) (bool true)))) e)
       (fst (snd identity)))
private def outboxEnvelope (payload : C a Row) (x : C a Input) : C a Row :=
  let descriptor := template x
  let snapshot := mkSnapshot fun f => match f with
    | .kind | .period => number 0
    | .maxAttempts => num descriptor .maxAttempts
    | _ => num payload f
  rowParts snapshot (name descriptor) (key payload) (currentHistory x)
    (num payload .due) none (facts payload) none

/-- Enqueue and delivery bit share ONE successor. Failure leaves both tables
    unchanged, including a previously undelivered source. Delivered sources are
    still authorized and deduplicated (source does not reject their replay). -/
private def fromOutboxBody : C Input Result :=
  choose ((eventId identity).compose keyValid)
    (branch findEvent (error 11 (snd identity))
      (let e := fst identity; let x := snd identity
       choose (both ((eventFacts e).compose authority) (sameOwner (eventRow e) (template x)))
         (bind ((withTemplate x (outboxEnvelope (eventRow e) x)).compose enqueue)
           (let published := fst identity; let original := snd (snd identity)
            choose (either (smallEqual (fst published) (small 1)) (smallEqual (fst published) (small 2)))
              (pair (fst published) (pair (pair (fst (resultState published)) (markDelivered original))
                (pair (disclosed published) none)))
              (pair (fst published) (pair (state original) (pair none none)))))
         (error 10 x))) (error 14 identity)
def fromOutbox : C Input Result :=
  choose (principalAuthorized (template identity)) fromOutboxBody (error 10 identity)

private def sagaBeginInput (r : C a Row) : C a DomainSaga.Input :=
  let snapshot := pair (pair (small 0) (small 0))
    (pair (pair (small 0) (small 0))
      (pair (small 0) (pair (choose (isStatus r 2) (small 0) (small 1)) (small 0))))
  let request := pair (pair (small 0) (small 0)) (pair (pair (small 0) (small 0)) (pair (small 0) (small 0)))
  pair (facts r) (pair snapshot request)

private def compensationPrepared : C (.product Row Input) Result :=
  let row := fst identity
  let original := snd identity
  let next := rowWith row (mkSnapshot fun f => match f with
    | .status => number 7
    | .attempts => number 0
    | .due => time original .now
    | _ => num row f)
  result 5 (pair (replaceRow original next) (events original))
    (right next) (right (right row))

private def compensationBegin : C (.product Row Input) Result :=
  bind ((sagaBeginInput (fst identity)).compose (saga .begin))
    (branch (fst identity)
      (error 10 (snd (snd (snd identity))))
      (branch (fst identity)
        (error 17 (snd (snd (snd (snd identity)))))
        ((snd (snd (snd identity))).compose compensationPrepared)))

/-- Saga's begin phase computes permission to emit, while this wrapper binds the
    emitted command to the FULL job identity and binary production counters.
    It never routes production clocks/counters through Saga's unary encoding. -/
private def compensationBody : C Input Result :=
  branch (findRow identity) (error 11 (snd identity))
    (let old := fst identity; let x := snd identity
     choose (both (sameOwner old (template x)) (authorized old))
       (choose (equalBytes (history old) (currentHistory x))
         (choose (both (equal (num old .kind) (number 1)) (equal (num old .period) (number 0)))
           (branch (compensation old) (error 17 (snd (snd identity)))
             ((snd identity).compose compensationBegin))
           (error 17 x))
         (error 16 x))
       (error 10 x))
def requestCompensation : C Input Result :=
  choose (principalAuthorized (template identity)) compensationBody (error 10 identity)

inductive Operation where
  | enqueue | schedule | status | claim | fromOutbox | requestCompensation
  deriving DecidableEq, Repr

private def operationBody : Operation → C Input Result
  | .enqueue => choose (isQueue (template identity)) enqueue (error 14 identity)
  | .schedule => choose (equal (num (template identity) .kind) (number 1)) enqueue (error 14 identity)
  | .status => status
  | .claim => claim
  | .fromOutbox => choose (isQueue (template identity)) fromOutbox (error 14 identity)
  | .requestCompensation => requestCompensation
def algorithm (op : Operation) : C Input Result :=
  choose (principalAuthorized (template identity)) (operationBody op) (error 10 identity)

abbrev Implementation := Operation → PureFunction Input Result
def definition : Module.Definition Implementation :=
  ⟨⟨"domain.work.lifecycle", 1⟩, fun op => (algorithm op).code⟩
def specification : Module.Specification Implementation :=
  ⟨definition.identity, fun impl => ∀ op x, (impl op).meaning x = (algorithm op).model x⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ op => (algorithm op).correct⟩
def client : Implementation :=
  (Module.importDefinition definition specification certificate True.intro).val
theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = (algorithm op).model x :=
  Module.import_sound definition specification certificate True.intro op x
theorem client_executes (op : Operation) (x : Checked Input) (world : World [] .unit)
    (extraSteps extraCells : Nat) :
    evaluate ((client op).steps x + extraSteps) ((client op).cells x + extraCells)
      (client op).code (Environment.empty.cons x) world =
      .success ((algorithm op).model x) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client op).executes x world

abbrev LifecycleRequest := Ty.product Row (.product DomainWork.RequestTy (.product Bytes Bytes))
abbrev LifecycleResult := Ty.product .nat (.product (.option Row) (.option Command))
def lifecyclePacket (op : Operation) :
    C (.product State LifecycleRequest) (.product State LifecycleResult) :=
  let x : C (.product State LifecycleRequest) (.product State LifecycleRequest) := identity
  let request := snd x
  let input := pair (fst request) (pair (fst (snd request))
    (pair (fst (snd (snd request))) (pair (snd (snd (snd request))) (fst x))))
  bind (input.compose ⟨client op, (algorithm op).model, client_spec op⟩)
    (pair (resultState (fst identity)) (pair (fst (fst identity)) (snd (snd (fst identity)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lifecycle_silent (op : Operation) :
    Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (lifecyclePacket op).code.code) = true := by cases op <;> rfl
def lifecyclePublication (op : Operation) :
    Term [State, LifecycleRequest] event [] LifecycleResult :=
  AtomicPreparation.code (lifecyclePacket op).code (lifecycle_silent op)
theorem lifecycle_publication_executes (op : Operation)
    (world : World [State, LifecycleRequest] event) (extraSteps extraCells : Nat) :
    evaluate ((lifecyclePacket op).code.steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((lifecyclePacket op).code.cells (AtomicPreparation.input world) + 14 + extraCells)
      (lifecyclePublication op) Environment.empty world =
      .success ((lifecyclePacket op).model (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world ((lifecyclePacket op).model (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells := by
  rw [← (lifecyclePacket op).correct]
  exact AtomicPreparation.executes _ (lifecycle_silent op) world extraSteps extraCells

/- Work-specific business/receipt/audit composition. Unlike the keyed transfer
   API, Work neither creates a keyed receipt nor an outbox event. Inbox replay
   skips ONLY the effect/audit; the current work row still becomes terminal.
   Current authority, producer, full history, token/expiry and final expiry are
   checked before historical receipt disclosure and before the single put.
   The concrete effects below are examples/durable-orders.ral:13-27, not a
   generic callback success flag. JSON row serialization remains the adapter's
   injective mapping of the complete typed Orders output, not a hash. -/
abbrev EffectIdentity := Ty.product .nat (.product Bytes
  (.product N (.product N (.product N (.product N Bytes)))))
abbrev Receipt := Ty.product EffectIdentity Orders
abbrev Audit := Ty.product EffectIdentity (.product Orders Orders)
abbrev WorkState := Ty.product Row (.product Orders (.product (.list Receipt) (.list Audit)))
abbrev WorkRequest := Ty.product DomainWork.RequestTy
  (.product Bytes (.product Bytes DomainAuthority.Facts))
abbrev WorkInput := Ty.product WorkState WorkRequest
abbrev WorkResult := Ty.sum .nat (.product .boolean Orders)
abbrev WorkOutput := Ty.product WorkState WorkResult

inductive Finalize where
  | ack | finish | compensate
  deriving DecidableEq, Repr

private def workRow (x : C a WorkInput) := fst (fst x)
private def order (x : C a WorkInput) := fst (snd (fst x))
private def receipts (x : C a WorkInput) := fst (snd (snd (fst x)))
private def auditRows (x : C a WorkInput) := snd (snd (snd (fst x)))
private def workTiming (x : C a WorkInput) := fst (snd x)
private def claimedHistory (x : C a WorkInput) := fst (snd (snd x))
private def durableHistory (x : C a WorkInput) := fst (snd (snd (snd x)))
private def currentFacts (x : C a WorkInput) := snd (snd (snd (snd x)))
private def workTime (x : C a WorkInput) (f : DomainWork.RequestField) :=
  (workTiming x).compose (rf f)
private def workError (reason : Nat) (x : C a WorkInput) : C a WorkOutput :=
  pair (fst x) (left (small reason))
private def argument (op : Finalize) (r : C a Row) : C a N :=
  num r (if op = .ack then .payload else .checkpoint)
private def effectIdentity (op : Finalize) (r : C a Row) : C a EffectIdentity :=
  pair (small (match op with | .ack => 0 | .finish => 1 | .compensate => 2))
    (pair (name r) (pair (num r .id) (pair (num r .target)
      (pair (argument op r) (pair (num r (if op = .ack then .version else .cycle)) (history r))))))
private def identityEquality : Library.Equality EffectIdentity :=
  TransactionData.productEquality Library.natEquality
    (TransactionData.productEquality (Library.sequenceEquality Library.natEquality)
      (TransactionData.productEquality TransactionData.binaryEquality
        (TransactionData.productEquality TransactionData.binaryEquality
          (TransactionData.productEquality TransactionData.binaryEquality
            (TransactionData.productEquality TransactionData.binaryEquality
              (Library.sequenceEquality Library.natEquality))))))
private def identitiesEqual (a b : C x EffectIdentity) : C x .boolean :=
  (pair a b).compose (Computation.equality identityEquality)
/-- The receipt key is q/name/id or j|c/name/id/cycle. Other identity fields
    are compared after lookup; a mismatched effect cannot hide as a new key. -/
private def receiptKeyEqual (a b : C x EffectIdentity) : C x .boolean :=
  both (smallEqual (fst a) (fst b))
    (both (equalBytes (fst (snd a)) (fst (snd b)))
      (both (equal (fst (snd (snd a))) (fst (snd (snd b))))
        (choose (smallEqual (fst a) (small 0)) (bool true)
          (equal (fst (snd (snd (snd (snd (snd a))))))
            (fst (snd (snd (snd (snd (snd b))))))))))
private def findReceipt (op : Finalize) : C WorkInput (.option Receipt) :=
  fold (receipts identity) none
    (choose (receiptKeyEqual (fst (fst identity)) (effectIdentity op (workRow (snd (snd identity)))))
      (right (fst identity)) (fst (snd identity)))
private def subtract (a b : C x N) : C x N :=
  (pair a b).compose (binary Library.BinaryNaturalSubtract.subtract
    (fun a b => Library.BinaryNatural.encode (Library.BinaryNatural.value a - Library.BinaryNatural.value b))
    Library.BinaryNaturalSubtract.subtract_checked)
private def effect (op : Finalize) : C WorkInput (.option Orders) :=
  let x : C WorkInput WorkInput := identity
  let old := order x
  let stock := fst old; let reserved := fst (snd old); let completed := snd (snd old)
  let q := argument op (workRow x)
  let valid := both (le q (number 100))
    (both (le stock (number 100)) (both (le reserved (number 100))
      (both (le completed (number 100)) (equal (add stock (add reserved completed)) (number 100)))))
  let available := match op with | .ack => stock | .finish => reserved | .compensate => completed
  let next := match op with
    | .ack => pair (subtract stock q) (pair (add reserved q) completed)
    | .finish => pair stock (pair (subtract reserved q) (add completed q))
    | .compensate => pair (add stock q) (pair reserved (subtract completed q))
  choose (both valid (le q available)) (right next) none

private def finishPreparation (op : Finalize) : C WorkInput DomainWork.Result :=
  let x : C WorkInput WorkInput := identity
  let r := workRow x
  let s := mkSnapshot fun f => match f with
    | .name | .key | .generation => number 0
    | .status => if op = .compensate then number 1 else num r f
    | _ => num r f
  let request := mkTiming fun f => match f with
    | .history | .currentHistory => number 0
    | _ => workTime x f
  let workInput := pair (currentFacts x) (pair s (pair request empty))
  workInput.compose (work (if op = .ack then .ack else .finish))

private def publishEffect (op : Finalize) (audited replay : Bool)
    (x : C a WorkInput) (prepared : C a DomainWork.SnapshotTy) (out : C a Orders) : C a WorkOutput :=
  let r := workRow x
  let nextSnapshot := if op = .compensate then
      mkSnapshot (fun f => if f = .status then number 8 else prepared.compose (sf f))
    else prepared
  let nextRow := rowParts nextSnapshot (name r) (key r) (history r) (originDue r)
    (right out) (facts r) (compensation r)
  let id := effectIdentity op r
  let nextReceipts := if replay then receipts x else cons (pair id out) (receipts x)
  let nextAudits := if audited && !replay then cons (pair id (pair (order x) out)) (auditRows x) else auditRows x
  let nextBusiness := if replay then order x else out
  pair (pair nextRow (pair nextBusiness (pair nextReceipts nextAudits))) (right (pair (bool replay) out))

/-- On receipt replay the emitted terminal successor keeps the CURRENT target
    state, inbox and audit list. The historical output is disclosed/stored in
    the work row, not written back over a subsequently changed business row. -/
theorem replay_preserves_effect_receipt_audit (op : Finalize) (audited : Bool)
    (x : Checked WorkInput) (prepared : Checked DomainWork.SnapshotTy) (out : Checked Orders) :
    let next := (publishEffect op audited true (constant x) (constant prepared)
      (constant out) : C .unit WorkOutput).code.meaning .unit
    next.parts.1.parts.2.parts.1 = x.parts.1.parts.2.parts.1 ∧
    next.parts.1.parts.2.parts.2 = x.parts.1.parts.2.parts.2 ∧
    next.parts.2 = .right (.pair (Library.boolean true) out) := by
  dsimp only
  rw [Computation.correct]
  constructor
  · rfl
  constructor
  · cases audited <;>
      exact Domain.FiniteHistoryCore.pair_eta x.parts.1.parts.2.parts.2
  · rfl

/-- Fresh effect, receipt and mandatory audit describe the SAME before/after
    values; the unaudited schema parameter changes only audit insertion. -/
theorem fresh_effect_receipt_audit (op : Finalize) (audited : Bool)
    (x : Checked WorkInput) (prepared : Checked DomainWork.SnapshotTy) (out : Checked Orders) :
    let id := (effectIdentity op (workRow (constant x)) : C .unit EffectIdentity).model .unit
    let next := (publishEffect op audited false (constant x) (constant prepared)
      (constant out) : C .unit WorkOutput).code.meaning .unit
    next.parts.1.parts.2.parts.1 = out ∧
    next.parts.1.parts.2.parts.2.parts.1 =
      Library.sequence (.pair id out :: Library.sequenceValues x.parts.1.parts.2.parts.2.parts.1) ∧
    next.parts.1.parts.2.parts.2.parts.2 =
      (if audited then Library.sequence
        (.pair id (.pair x.parts.1.parts.2.parts.1 out) ::
          Library.sequenceValues x.parts.1.parts.2.parts.2.parts.2)
       else x.parts.1.parts.2.parts.2.parts.2) := by
  dsimp only
  rw [Computation.correct]
  cases audited <;> constructor
  all_goals first | rfl | exact ⟨rfl, rfl⟩

/-- Receipt/effect success is only provisional. Source periodic overflow is
    checked next, followed by the final-time conditional update; every failure
    returns the complete original packet, not a partially applied effect. -/
private def settleEffect (op : Finalize) (audited replay : Bool) :
    C (.product Orders WorkInput) WorkOutput :=
  let x : C (.product Orders WorkInput) WorkInput := snd identity
  let r := workRow x
  let periodicBounds := if op = .finish then
      either (equal (num r .period) (number 0))
        (both (le (add (num r .due) (num r .period)) (number DomainWork.machineMax))
          (le (add (num r .cycle) (number 1)) (number DomainWork.machineMax)))
    else bool true
  choose periodicBounds
    (bind (x.compose (finishPreparation op))
      (branch (fst identity) (workError 10 (snd (snd (snd identity))))
        (branch (fst identity)
          (let rejected := fst identity; let original := snd (snd (snd (snd identity)))
           choose (smallEqual (fst rejected) (small DomainWork.invalidState)) (workError 17 original)
             (choose (smallEqual (fst rejected) (small DomainWork.exhausted)) (workError 15 original)
               (workError 18 original)))
          (let prepared := fst (fst identity)
           let context := snd (snd (snd identity))
           publishEffect op audited replay (snd context) prepared (fst context)))))
    (workError 15 x)

private def effectOrReplay (op : Finalize) (audited : Bool) : C WorkInput WorkOutput :=
  branch (findReceipt op)
    (let x := snd identity
     branch (x.compose (effect op))
       (workError 19 (snd (snd identity)))
       (let out := fst identity; let original := snd (snd identity)
        (pair out original).compose (settleEffect op audited false)))
    (let receipt := fst identity; let x := snd identity
     choose (identitiesEqual (fst receipt) (effectIdentity op (workRow x)))
       ((pair (snd receipt) x).compose (settleEffect op audited true)) (workError 12 x))

/-- Source order: current authority/owner/history, initial token/live phase,
    inbox identity and effect, periodic overflow, then final-time revalidation.
    The imported Work client computes the terminal successor only after the
    receipt/effect stage, never before its observable rejection diagnostics. -/
def finalize (op : Finalize) (audited : Bool) : C WorkInput WorkOutput :=
  let x : C WorkInput WorkInput := identity
  let r := workRow x
  let kind := if op = .ack then isQueue r else equal (num r .kind) (number 1)
  let phase := isStatus r (if op = .compensate then 6 else 1)
  let presentComp := branch (compensation r) (bool false) (bool true)
  let declared := if op = .compensate then both presentComp (equal (num r .period) (number 0)) else bool true
  let initialLease :=
    both (equal (num r .token) (workTime x .token))
      (both (le (add (workTime x .now) (number 1)) (num r .expires))
        (if op = .ack then
          both (isStatus r 1) (equal (num r .version) (workTime x .version))
         else either (isStatus r 1) (either (isStatus r 4) (isStatus r 6))))
  choose ((currentFacts x).compose authority)
    (choose (both (equal (num r .tenant) (workTime x .tenant)) (equal (num r .subject) (workTime x .subject)))
      (choose (both (equalBytes (history r) (claimedHistory x)) (equalBytes (history r) (durableHistory x)))
        (choose kind
          (choose initialLease
            (choose (both phase declared) (effectOrReplay op audited) (workError 17 x))
            (workError 18 x))
          (workError 17 x)) (workError 16 x)) (workError 10 x)) (workError 10 x)

abbrev Finalization := Finalize → Bool → PureFunction WorkInput WorkOutput
def finalizationDefinition : Module.Definition Finalization :=
  ⟨⟨"domain.work.lifecycle.orders.finalization", 1⟩, fun op audited => (finalize op audited).code⟩
def finalizationSpecification : Module.Specification Finalization :=
  ⟨finalizationDefinition.identity, fun impl => ∀ op audited x,
    (impl op audited).meaning x = (finalize op audited).model x⟩
theorem finalizationCertificate : Module.Certificate True finalizationSpecification finalizationDefinition :=
  ⟨fun _ op audited => (finalize op audited).correct⟩
def finalizationClient : Finalization :=
  (Module.importDefinition finalizationDefinition finalizationSpecification finalizationCertificate
    True.intro).val
theorem finalization_spec (op : Finalize) (audited : Bool) (x : Checked WorkInput) :
    (finalizationClient op audited).meaning x = (finalize op audited).model x :=
  Module.import_sound finalizationDefinition finalizationSpecification finalizationCertificate
    True.intro op audited x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem finalization_silent (op : Finalize) (audited : Bool) :
    Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (finalizationClient op audited).code) = true := by
  cases op <;> cases audited <;> rfl

def publication (op : Finalize) (audited : Bool) :
    Term [WorkState, WorkRequest] event [] WorkResult :=
  AtomicPreparation.code (finalizationClient op audited) (finalization_silent op audited)
theorem publication_executes (op : Finalize) (audited : Bool)
    (world : World [WorkState, WorkRequest] event) (extraSteps extraCells : Nat) :
    evaluate ((finalizationClient op audited).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((finalizationClient op audited).cells (AtomicPreparation.input world) + 14 + extraCells)
      (publication op audited) Environment.empty world =
      .success ((finalize op audited).model (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world ((finalize op audited).model (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells := by
  rw [← finalization_spec]
  exact AtomicPreparation.executes _ (finalization_silent op audited) world extraSteps extraCells
theorem publication_before_put (op : Finalize) (audited : Bool)
    (world : World [WorkState, WorkRequest] event) :
    evaluate ((finalizationClient op audited).steps (AtomicPreparation.input world) + 14)
      ((finalizationClient op audited).cells (AtomicPreparation.input world) + 14)
      (publication op audited) Environment.empty world = .resource .steps world 0 4 :=
  AtomicPreparation.before_put_exhaustion _ (finalization_silent op audited) world
theorem publication_after_put (op : Finalize) (audited : Bool)
    (world : World [WorkState, WorkRequest] event) :
    evaluate ((finalizationClient op audited).steps (AtomicPreparation.input world) + 15)
      ((finalizationClient op audited).cells (AtomicPreparation.input world) + 14)
      (publication op audited) Environment.empty world = .resource .steps
        (AtomicPreparation.commit world
          ((finalizationClient op audited).meaning (AtomicPreparation.input world)).parts.1) 0 2 :=
  AtomicPreparation.after_put_exhaustion _ (finalization_silent op audited) world
theorem publication_short_cells (op : Finalize) (audited : Bool)
    (world : World [WorkState, WorkRequest] event) :
    evaluate ((finalizationClient op audited).steps (AtomicPreparation.input world) + 19)
      ((finalizationClient op audited).cells (AtomicPreparation.input world) + 11)
      (publication op audited) Environment.empty world = .resource .cells world 4 1 :=
  AtomicPreparation.publication_credit_refusal _ (finalization_silent op audited) world

/-- Arithmetic law for the actual source reserve transition, not an effect bit. -/
theorem reserve_conservation (stock reserved completed q : Nat)
    (conserved : stock + reserved + completed = 100) (available : q ≤ stock) :
    (stock - q) + (reserved + q) + completed = 100 := by omega
theorem complete_conservation (stock reserved completed q : Nat)
    (conserved : stock + reserved + completed = 100) (available : q ≤ reserved) :
    stock + (reserved - q) + (completed + q) = 100 := by omega
theorem reverse_conservation (stock reserved completed q : Nat)
    (conserved : stock + reserved + completed = 100) (available : q ≤ completed) :
    (stock + q) + reserved + (completed - q) = 100 := by omega

/-- Full identities remain disjoint at the command level. -/
theorem compensation_command_distinct (forward compensation : Checked Row) :
    (Checked.left forward : Checked Command) ≠ Checked.right compensation := by
  intro h
  have impossible := congrArg Checked.branch h
  cases impossible

/- Scope: source tables, schema descriptors and authority snapshots must be
   authenticated and complete; IDs/scalars and UTF-8/JSON adapters injective;
   the host must provide BEGIN IMMEDIATE serialization, rollback on preparation
   errors, final conditional-update revalidation, and durable commit. A local
   publication is not proof of any of these facts. TransactionData.classify and
   unknown_not_retry govern external acknowledgement; no local success, resource
   failure after put, or missing rollback acknowledgement authorizes a new effect.
   There is no liveness/fairness, network delivery or cryptographic claim. -/

end Ral.DomainWorkLifecycle
