import Ral.DomainCollectionData
import Ral.SequenceTraversal
import Ral.OrderedCollection
import Ral.SignedCompare

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainCollection

open PureTerm Library SnapshotData DomainCollectionData

/-- Collection keys require exact equality-compatible ordering. A preorder
    remains appropriate for relational row sorting, but cannot certify map
    matching or one group per distinct key. This is a proof, never an allow flag. -/
structure KeyOrder (key : Ty) extends Order key where
  antisymm : ∀ x y, le x y = true → le y x = true → x = y

theorem KeyOrder.equal_iff (order : KeyOrder key) (x y : Checked key) :
    x = y ↔ order.le x y = true ∧ order.le y x = true := by
  constructor
  · intro equal
    subst y
    exact ⟨order.toOrder.reflexive x, order.toOrder.reflexive x⟩
  · intro both
    exact order.antisymm x y both.1 both.2

theorem identity_spec (x : Checked a) : (PureFunction.identity a).meaning x = x := rfl

/-- Shared left-to-right traversal. The loop bound is the ACTUAL input length;
    no caller supplies fuel or an intermediate-overflow witness. -/
def leftStep (step : PureFunction (.product state item) state) (context : List Ty) :
    PureTerm (.nat :: .product (.list item) state :: context) (.product (.list item) state) :=
  cases (unroll (first (ref (.successor .zero))))
    (ref (.successor (.successor .zero)))
    (pair (second (ref .zero))
      (call step (pair (second (ref (.successor (.successor .zero)))) (first (ref .zero)))))

def foldLeft (step : PureFunction (.product state item) state) :
    PureFunction (.product state (.list item)) state :=
  (second (natFold (call (length item) (second (ref .zero)))
    (pair (second (ref .zero)) (first (ref .zero)))
    (leftStep step [.product state (.list item)]))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem left_loop (step : PureFunction (.product state item) state)
    (env : Environment context) (values : List (Checked item)) (acc : Checked state) (index : Nat) :
    (natLoopRun (leftStep step context) env values.length index (.pair (sequence values) acc)).value =
      .pair (sequence []) (values.foldl (fun s x => step.meaning (.pair s x)) acc) := by
  induction values generalizing acc index with
  | nil => rfl
  | cons x xs ih =>
    change (natLoopRun (leftStep step context) env xs.length (index + 1)
      (.pair (sequence xs) (step.meaning (.pair acc x)))).value = _
    exact ih _ _

set_option backward.isDefEq.respectTransparency.types false in
theorem foldLeft_spec (step : PureFunction (.product state item) state)
    (values : List (Checked item)) (acc : Checked state) :
    (foldLeft step).meaning (.pair acc (sequence values)) =
      values.foldl (fun s x => step.meaning (.pair s x)) acc := by
  simp only [foldLeft, toFunction_meaning, second_value, natFold_value, call_value,
    first_value, ref_value, Environment.cons, Checked.parts_pair, length_spec,
    Checked.asNat_nat, pair_value]
  erw [left_loop]
  rfl

/-- Eliminate an optional accumulator before invoking the supplied operation.
    These abstract equations avoid unfolding a concrete binary provider. -/
def optionStep (step : PureFunction (.product state item) (.option state)) :
    PureFunction (.product (.option state) item) (.option state) :=
  (cases (first (ref .zero)) (left (literal .unit))
    (call step (pair (ref .zero) (second (ref (.successor .zero)))))).toFunction

theorem optionStep_none (step : PureFunction (.product state item) (.option state)) (x : Checked item) :
    (optionStep step).meaning (.pair (.left .unit) x) = .left .unit := rfl

theorem optionStep_some (step : PureFunction (.product state item) (.option state))
    (s : Checked state) (x : Checked item) :
    (optionStep step).meaning (.pair (.right s) x) = step.meaning (.pair s x) := rfl

theorem optionStep_optional (step : PureFunction (.product state item) (.option state))
    (acc : Option (Checked state)) (x : Checked item) :
    (optionStep step).meaning (.pair (Library.optional acc) x) =
      match acc with
      | none => .left .unit
      | some value => step.meaning (.pair value x) := by
  cases acc <;> rfl

theorem optional_some_value (value : Checked item) :
    Library.optional (some value) = (.right value : Checked (.option item)) := rfl

/-- None cannot be resurrected by a later negative value. -/
def signedStepCode : PureFunction (.product (.option Binary.word) Binary.word) (.option Binary.word) :=
  optionStep SignedWord.i64Client.val

theorem signedStepCode_spec (acc : Option (List Bool)) (word : List Bool) :
    signedStepCode.meaning (.pair (Library.optional (acc.map Binary.encode)) (Binary.encode word)) =
      Library.optional ((signedStep acc word).map Binary.encode) := by
  cases acc with
  | none => exact optionStep_none SignedWord.i64Client.val _
  | some acc =>
    simp only [signedStepCode, optionStep_optional, Option.map_some]
    simpa only [Checked.parts_pair, signedStep, Option.bind_some, Binary.decode_encode] using
      SignedWord.i64Client_spec (.pair (Binary.encode acc) (Binary.encode word))

def signedFold : PureFunction (.list Binary.word) (.option Binary.word) :=
  (fork (constant (b := .option Binary.word) (.right (Binary.encode zeroWord))) (PureFunction.identity _)).compose
    (foldLeft signedStepCode)

theorem signed_fold_acc (words : List (List Bool)) (acc : Option (List Bool)) :
    (words.map Binary.encode).foldl (fun s x => signedStepCode.meaning (.pair s x))
      (Library.optional (acc.map Binary.encode)) = Library.optional ((foldWords acc words).map Binary.encode) := by
  induction words generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, signedStepCode_spec]
    exact ih (signedStep acc x)

theorem signedFold_spec (words : List (List Bool)) :
    signedFold.meaning (sequence (words.map Binary.encode)) =
      Library.optional ((foldWords (some zeroWord) words).map Binary.encode) := by
  simp only [signedFold, PureFunction.compose_meaning, fork_spec, constant_spec,
    identity_spec, foldLeft_spec]
  exact signed_fold_acc words (some zeroWord)

theorem signedFold_checked (input : Checked (.list Binary.word)) :
    signedFold.meaning input = Library.optional
      ((foldWords (some zeroWord) ((sequenceValues input).map Binary.decode)).map Binary.encode) := by
  have law := signedFold_spec ((sequenceValues input).map Binary.decode)
  have encoded : ((sequenceValues input).map Binary.decode).map Binary.encode = sequenceValues input := by
    induction sequenceValues input with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, Binary.encode_decode, ih]
  simpa only [encoded, sequence_sequenceValues] using law

theorem signedFold_prefix_rejection (initialItems suffix : List (List Bool))
    (failure : foldWords (some zeroWord) initialItems = none) :
    signedFold.meaning (sequence ((initialItems ++ suffix).map Binary.encode)) = .left .unit := by
  rw [signedFold_spec, prefix_failure_rejects initialItems suffix failure]
  rfl

abbrev GroupList (key : Ty) := Ty.list (.product key .nat)

/-- Count bounds are the declared nominal Count range, checked on every change.
    The static certificate countMax ≤ i64::MAX connects natural counts to i64;
    no signed sequence fold is implemented with this natural counter. -/
def newGroup (key : Ty) (capacity countMax : Nat) :
    PureFunction (.product key (GroupList key)) (.option (GroupList key)) :=
  choose (conjunction (le (plus ((snd _ _).compose (length _)) (number 1)) (number capacity))
    (constant (boolean (decide (1 ≤ countMax)))))
    (right (sequenceCons (pair (first (ref .zero)) (literal (.nat 1)))
      (second (ref .zero)))).toFunction (constant (.left .unit))

def incrementGroup (key : Ty) (countMax : Nat) :
    PureFunction (.product (.product key .nat) (GroupList key)) (.option (GroupList key)) :=
  choose (le (plus ((fst _ _).compose (snd _ _)) (number 1)) (number countMax))
    (right (sequenceCons
      (pair (first (first (ref .zero))) (successor (second (first (ref .zero)))))
      (second (ref .zero)))).toFunction (constant (.left .unit))

/-- Generic list elimination keeps dependent environments abstract while proving
    the two constructor equations; consumers supply actual P0 branches. -/
def listCases (empty : PureFunction ctx output)
    (cons : PureFunction (.product (.product item (.list item)) ctx) output) :
    PureFunction (.product ctx (.list item)) output :=
  (cases (unroll (second (ref .zero)))
    (call empty (first (ref (.successor .zero))))
    (call cons (pair (ref .zero) (first (ref (.successor .zero)))))).toFunction

theorem listCases_nil (empty : PureFunction ctx output)
    (cons : PureFunction (.product (.product item (.list item)) ctx) output) (c : Checked ctx) :
    (listCases empty cons).meaning (.pair c (sequence [])) = empty.meaning c := rfl

theorem listCases_cons (empty : PureFunction ctx output)
    (cons : PureFunction (.product (.product item (.list item)) ctx) output)
    (c : Checked ctx) (x : Checked item) (xs : List (Checked item)) :
    (listCases empty cons).meaning (.pair c (sequence (x :: xs))) =
      cons.meaning (.pair (.pair x (sequence xs)) c) := rfl

def groupCons (eq : Equality key) (capacity countMax : Nat) :
    PureFunction (.product (.product (.product key .nat) (GroupList key)) key) (.option (GroupList key)) :=
  let keyCode := snd (.product (.product key .nat) (GroupList key)) key
  let previous := fst (.product (.product key .nat) (GroupList key)) key
  let keyOfHead := previous.compose ((fst _ _).compose (fst _ _))
  let original : PureFunction (.product (.product (.product key .nat) (GroupList key)) key) (GroupList key) :=
    (sequenceCons (first (first (ref .zero))) (second (first (ref .zero)))).toFunction
  choose ((fork keyCode keyOfHead).compose eq.compare)
    (previous.compose (incrementGroup key countMax))
    ((fork keyCode original).compose (newGroup key capacity countMax))

def groupUpdate (eq : Equality key) (capacity countMax : Nat) :
    PureFunction (.product (GroupList key) key) (.option (GroupList key)) :=
  (fork (snd _ _) (fst _ _)).compose
    (listCases
      ((fork (PureFunction.identity key) (constant (b := GroupList key) (sequence []))).compose
        (newGroup key capacity countMax))
      (groupCons eq capacity countMax))

def groupStepCode (eq : Equality key) (capacity countMax : Nat) :
    PureFunction (.product (.option (GroupList key)) key) (.option (GroupList key)) :=
  optionStep (groupUpdate eq capacity countMax)

theorem newGroup_spec (capacity countMax : Nat) (value : Checked key) (groups : Groups key) :
    (newGroup key capacity countMax).meaning (.pair value (encodeGroups groups)) =
      if groups.length + 1 ≤ capacity ∧ 1 ≤ countMax then
        .right (encodeGroups ((value, 1) :: groups)) else .left .unit := by
  unfold newGroup
  erw [choose_spec]
  simp only [conjunction_spec, le_spec, plus_spec, PureFunction.compose_meaning,
    snd_spec, Checked.parts_pair, encodeGroups, length_spec, List.length_map,
    number, constant_spec, Checked.asNat_nat, DomainAuthority.truth_boolean,
    Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

theorem incrementGroup_spec (countMax : Nat) (last : Checked key) (count : Nat) (rest : Groups key) :
    (incrementGroup key countMax).meaning (.pair (encodeGroup (last, count)) (encodeGroups rest)) =
      if count + 1 ≤ countMax then .right (encodeGroups ((last, count + 1) :: rest)) else .left .unit := by
  unfold incrementGroup
  erw [choose_spec]
  simp only [le_spec, plus_spec, PureFunction.compose_meaning, fst_spec, snd_spec,
    encodeGroup, Checked.parts_pair, number, constant_spec, Checked.asNat_nat,
    DomainAuthority.truth_boolean, decide_eq_true_eq]
  split <;> rfl

theorem groupCons_spec (eq : Equality key) (capacity countMax : Nat)
    (value last : Checked key) (count : Nat) (rest : Groups key) :
    (groupCons eq capacity countMax).meaning
      (.pair (.pair (encodeGroup (last, count)) (encodeGroups rest)) value) =
      if value = last then
        (incrementGroup key countMax).meaning (.pair (encodeGroup (last, count)) (encodeGroups rest))
      else (newGroup key capacity countMax).meaning
        (.pair value (encodeGroups ((last, count) :: rest))) := by
  unfold groupCons
  erw [choose_spec]
  simp only [PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    encodeGroup, Checked.parts_pair, eq.correct, DomainAuthority.truth_boolean, decide_eq_true_eq]
  split <;> rfl

/-- Exact transition equation exposes duplicate multiplicities and both failures. -/
theorem groupStepCode_spec (eq : Equality key) (capacity countMax : Nat)
    (acc : Option (Groups key)) (value : Checked key) :
    (groupStepCode eq capacity countMax).meaning
      (.pair (Library.optional (acc.map encodeGroups)) value) =
      Library.optional ((groupStep (fun a b => decide (a = b)) capacity countMax acc value).map encodeGroups) := by
  cases acc with
  | none => exact optionStep_none (groupUpdate eq capacity countMax) _
  | some groups =>
    simp only [groupStepCode, optionStep_optional, Option.map_some]
    unfold groupUpdate
    erw [PureFunction.compose_meaning, fork_spec, snd_spec, fst_spec]
    cases groups with
    | nil =>
      erw [listCases_nil]
      simp only [PureFunction.compose_meaning, fork_spec, constant_spec, identity_spec, Checked.parts_pair]
      erw [newGroup_spec capacity countMax value ([] : Groups key)]
      simp only [groupStep, Option.bind_some, List.length_nil, Nat.zero_add]
      split <;> rfl
    | cons entry rest =>
      rcases entry with ⟨last, count⟩
      erw [listCases_cons]
      simp only [Checked.parts_pair]
      erw [groupCons_spec eq capacity countMax value last count rest,
        newGroup_spec capacity countMax value ((last, count) :: rest),
        incrementGroup_spec countMax last count rest]
      simp only [groupStep, Option.bind_some, decide_eq_true_eq]
      split <;> split <;> rfl

def reverseGroups (key : Ty) : PureFunction (.option (GroupList key)) (.option (GroupList key)) :=
  (cases (ref .zero) (left (literal .unit))
    (right (call (Traversal.reverseClient (.product key .nat)).val (ref .zero)))).toFunction

def group (order : KeyOrder key) (eq : Equality key) (capacity countMax : Nat)
    (_countFits : countMax ≤ 2 ^ 63 - 1) :
    PureFunction (.list key) (.option (GroupList key)) :=
  (sort order.toOrder).compose ((fork (constant (b := .option (GroupList key)) (.right (sequence [])))
    (PureFunction.identity _)).compose
      ((foldLeft (groupStepCode eq capacity countMax)).compose (reverseGroups key)))

theorem group_fold (eq : Equality key) (capacity countMax : Nat)
    (values : List (Checked key)) (acc : Option (Groups key)) :
    values.foldl (fun s x => (groupStepCode eq capacity countMax).meaning (.pair s x))
      (Library.optional (acc.map encodeGroups)) = Library.optional
      ((values.foldl (groupStep (fun a b => decide (a = b)) capacity countMax) acc).map encodeGroups) := by
  induction values generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, groupStepCode_spec]
    exact ih _

theorem group_spec (order : KeyOrder key) (eq : Equality key) (capacity countMax : Nat)
    (fits : countMax ≤ 2 ^ 63 - 1) (values : List (Checked key)) :
    (group order eq capacity countMax fits).meaning (sequence values) = Library.optional
      ((groupModel order.toOrder (fun a b => decide (a = b)) capacity countMax values).map encodeGroups) := by
  simp only [group, PureFunction.compose_meaning, sort_spec, fork_spec, constant_spec,
    identity_spec, foldLeft_spec]
  rw [show (Checked.right (sequence []) : Checked (.option (GroupList key))) =
    Library.optional ((some ([] : Groups key)).map encodeGroups) from rfl, group_fold]
  unfold groupModel
  cases h : (sortModel order.toOrder values).foldl
    (groupStep (fun a b => decide (a = b)) capacity countMax) (some []) with
  | none => rfl
  | some groups =>
    change Checked.right ((Traversal.reverseClient (.product key .nat)).val.meaning (encodeGroups groups)) = _
    rw [Traversal.reverseClient_spec]
    simp only [encodeGroups, sequenceValues_sequence, ← List.map_reverse]
    rfl

/-- Canonicality is calculated by comparing adjacent keys, including equality.
    The fold carries the actual previous head and never accepts a supplied flag. -/
def canonicalBody (order : Order key) (value : Ty) (context : List Ty) :
    PureTerm (.sum .unit (.product (.product key value)
      (.product (.option key) .boolean)) :: context) (.product (.option key) .boolean) :=
  cases (ref .zero) (pair (left (literal .unit)) (literal (boolean true)))
    (pair (right (first (first (ref .zero))))
      (cases (first (second (ref .zero))) (literal (boolean true))
        (cases (call order.compare (pair (ref .zero)
          (first (first (ref (.successor .zero))))))
          (literal (boolean false))
          (second (second (ref (.successor (.successor .zero))))))))

def canonicalCode (order : Order key) (value : Ty) :
    PureFunction (.list (.product key value)) .boolean :=
  (second (sequenceFold (ref .zero) (canonicalBody order value [_]))).toFunction

abbrev MergeTy (key left right : Ty) := Ty.product (.list (.product key left))
  (.product (.list (.product key right)) (.option (.list (.product key (.product left right)))))

/-- These small selectors keep the merge state explicit at every branch. -/
def mergeLeft (key left right : Ty) : PureFunction (MergeTy key left right) (.list (.product key left)) := fst _ _
def mergeRight (key left right : Ty) : PureFunction (MergeTy key left right) (.list (.product key right)) :=
  (snd _ _).compose (fst _ _)
def mergeRows (key left right : Ty) : PureFunction (MergeTy key left right)
    (.option (.list (.product key (.product left right)))) := (snd _ _).compose (snd _ _)

def skipLeft (key left right : Ty) : PureFunction (MergeTy key left right) (MergeTy key left right) :=
  fork ((mergeLeft key left right).compose (tail _)) (snd _ _)
def skipRight (key left right : Ty) : PureFunction (MergeTy key left right) (MergeTy key left right) :=
  fork (fst _ _) (fork ((mergeRight key left right).compose (tail _)) (mergeRows key left right))

abbrev MatchInput (key left right : Ty) := Ty.product (.product key left)
  (.product (.product key right) (MergeTy key left right))

def matchState (key left right : Ty) :
    PureFunction (MatchInput key left right) (MergeTy key left right) :=
  (snd _ _).compose (snd _ _)

def matchRow (key left right : Ty) :
    PureFunction (MatchInput key left right) (.product key (.product left right)) :=
  fork ((fst _ _).compose (fst _ _))
    (fork ((fst _ _).compose (snd _ _)) ((snd _ _).compose ((fst _ _).compose (snd _ _))))

/-- Capacity-checked cons, shared by the merge and relational accumulators. -/
def boundedCons (item : Ty) (capacity : Nat) :
    PureFunction (.product item (.list item)) (.option (.list item)) :=
  choose (le (plus ((snd _ _).compose (length item)) (number 1)) (number capacity))
    (right (sequenceCons (first (ref .zero)) (second (ref .zero)))).toFunction
    (constant (.left .unit))

def emitRows (item : Ty) (capacity : Nat) :
    PureFunction (.product item (.option (.list item))) (.option (.list item)) :=
  (cases (second (ref .zero)) (left (literal .unit))
    (call (boundedCons item capacity)
      (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

theorem boundedCons_spec (capacity : Nat) (x : Checked item) (xs : List (Checked item)) :
    (boundedCons item capacity).meaning (.pair x (sequence xs)) =
      if xs.length + 1 ≤ capacity then .right (sequence (x :: xs)) else .left .unit := by
  unfold boundedCons
  erw [choose_spec]
  simp only [le_spec, plus_spec, PureFunction.compose_meaning, snd_spec,
    Checked.parts_pair, length_spec, number, constant_spec, Checked.asNat_nat,
    DomainAuthority.truth_boolean, decide_eq_true_eq]
  split <;> rfl

theorem emitRows_spec (capacity : Nat) (x : Checked item) (xs : Option (List (Checked item))) :
    (emitRows item capacity).meaning (.pair x (Library.optional (xs.map sequence))) =
      Library.optional ((xs.bind fun values =>
        if values.length + 1 ≤ capacity then some (x :: values) else none).map sequence) := by
  cases xs with
  | none => rfl
  | some xs =>
    have reduce : (emitRows item capacity).meaning (.pair x (.right (sequence xs))) =
        (boundedCons item capacity).meaning (.pair x (sequence xs)) := rfl
    erw [reduce, boundedCons_spec]
    simp only [Option.bind_some]
    split <;> rfl

def emitMatch (key left right : Ty) (capacity : Nat) :
    PureFunction (MatchInput key left right) (MergeTy key left right) :=
  fork ((matchState key left right).compose ((mergeLeft key left right).compose (tail _)))
    (fork ((matchState key left right).compose ((mergeRight key left right).compose (tail _)))
      ((fork (matchRow key left right)
        ((matchState key left right).compose (mergeRows key left right))).compose (emitRows _ capacity)))

def mergeBoth (order : Order key) (left right : Ty) (capacity : Nat) :
    PureFunction (MatchInput key left right) (MergeTy key left right) :=
  let lhs := (fst (.product key left) _).compose (fst key left)
  let rhs := (snd (.product key left) _).compose ((fst (.product key right) _).compose (fst key right))
  choose ((fork lhs rhs).compose order.compare)
    (choose ((fork rhs lhs).compose order.compare)
      (emitMatch key left right capacity)
      ((matchState key left right).compose (skipLeft key left right)))
    ((matchState key left right).compose (skipRight key left right))

/-- Abstract callback boundary for head dispatch. Its constructor equations do
    not unfold any key comparator or capacity-checking implementation. -/
def mergeDispatch {left right : Ty}
    (both : PureFunction (MatchInput key left right) (MergeTy key left right)) :
    PureFunction (MergeTy key left right) (MergeTy key left right) :=
  (cases (call (head _) (first (ref .zero)))
    (ref (.successor .zero))
    (cases (call (head _) (first (second (ref (.successor .zero)))))
      (ref (.successor (.successor .zero)))
      (call both (pair (ref (.successor .zero))
        (pair (ref .zero) (ref (.successor (.successor .zero)))))))).toFunction

theorem mergeDispatch_heads {left right : Ty}
    (both : PureFunction (MatchInput key left right) (MergeTy key left right))
    (x : Entry key left) (y : Entry key right) (xs : List (Entry key left)) (ys : List (Entry key right))
    (rows : Option (List (Joined key left right))) :
    (mergeDispatch both).meaning (encodeMerge ⟨x :: xs, y :: ys, rows⟩) =
      both.meaning (.pair (encodeEntry x) (.pair (encodeEntry y)
        (encodeMerge ⟨x :: xs, y :: ys, rows⟩))) := rfl

/-- One iteration consumes a left head, a right head, or both. -/
def mergeStepCode (order : Order key) (left right : Ty) (capacity : Nat) :
    PureFunction (MergeTy key left right) (MergeTy key left right) :=
  mergeDispatch (mergeBoth order left right capacity)

def merge (order : KeyOrder key) (left right : Ty) (capacity : Nat) :
    PureFunction (.product (.list (.product key left)) (.list (.product key right)))
      (.option (.list (.product key (.product left right)))) :=
  choose (conjunction ((fst _ _).compose (canonicalCode order.toOrder left))
    ((snd _ _).compose (canonicalCode order.toOrder right)))
    (cases (second (second (natFold
      (call add (pair (call (length _) (first (ref .zero))) (call (length _) (second (ref .zero)))))
      (pair (first (ref .zero)) (pair (second (ref .zero)) (PureTerm.right (literal (sequence [])))))
      (call (mergeStepCode order.toOrder left right capacity) (ref (.successor .zero))))))
      (PureTerm.left (literal .unit))
      (PureTerm.right (call (Traversal.reverseRows _) (ref .zero)))).toFunction
    (constant (.left .unit))

/-- The computational transition is independently exposed for induction over
    the actual sum-of-lengths bound; no SQL or map-oracle premise occurs. -/
theorem mergeStepCode_spec {left right : Ty} (order : Order key) (capacity : Nat) (s : MergeState key left right) :
    (mergeStepCode order left right capacity).meaning (encodeMerge s) =
      encodeMerge (mergeStep order.le capacity s) := by
  rcases s with ⟨xs, ys, rows⟩
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rcases x with ⟨k, a⟩
      rcases y with ⟨j, b⟩
      rw [mergeStepCode, mergeDispatch_heads]
      unfold mergeBoth
      erw [choose_spec]
      simp only [PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
        Checked.parts_pair, encodeEntry, order.compare_spec, DomainAuthority.truth_boolean]
      cases kj : order.le k j with
      | false =>
        simp only [kj, Bool.false_eq_true, ↓reduceIte]
        simp only [matchState, skipRight, fork_spec, PureFunction.compose_meaning,
          fst_spec, snd_spec, Checked.parts_pair, mergeRight, mergeRows,
          encodeMerge, encodeEntries, List.map_cons, encodeEntry, tail_cons,
          mergeStep, kj, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [kj, ↓reduceIte]
        erw [choose_spec]
        simp only [PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
          Checked.parts_pair, encodeEntry, order.compare_spec, DomainAuthority.truth_boolean]
        cases jk : order.le j k with
        | false =>
          simp only [jk, Bool.false_eq_true, ↓reduceIte]
          simp only [matchState, skipLeft, fork_spec, PureFunction.compose_meaning,
            fst_spec, snd_spec, Checked.parts_pair, mergeLeft, encodeMerge,
            encodeEntries, List.map_cons, encodeEntry, tail_cons,
            mergeStep, kj, jk, Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [jk, ↓reduceIte]
          simp only [emitMatch, matchState, matchRow, fork_spec, PureFunction.compose_meaning,
            fst_spec, snd_spec, Checked.parts_pair, mergeLeft, mergeRight, mergeRows,
            encodeMerge, encodeEntries, List.map_cons, encodeEntry, tail_cons]
          have emitted := emitRows_spec capacity (encodeJoined (k, a, b))
            (rows.map (List.map encodeJoined))
          simp only [Option.map_map, Function.comp_def] at emitted
          erw [emitted]
          simp only [mergeStep, kj, jk, ↓reduceIte, encodeMerge, encodeEntries]
          cases rows with
          | none => rfl
          | some rows =>
            simp only [Option.bind_some, Option.map, List.length_map]
            by_cases room : rows.length + 1 ≤ capacity <;> simp [room]

theorem merge_loop {left right : Ty} (order : Order key) (capacity : Nat) (env : Environment context)
    (count index : Nat) (state : MergeState key left right) :
    (natLoopRun (call (mergeStepCode order left right capacity) (ref (.successor .zero)))
      env count index (encodeMerge state)).value = encodeMerge (mergeRun order.le capacity count state) := by
  rw [natLoop_call_value]
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    rw [repeatValue, mergeStepCode_spec]
    exact ih (mergeStep order.le capacity state)

theorem canonical_loop (order : Order key) (env : Environment context)
    (values : List (Entry key value)) :
    (sequenceFoldRun (canonicalBody order value context) env (values.map encodeEntry)).value =
      .pair (Library.optional (values.head?.map Prod.fst)) (boolean (canonical order.le values)) := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    change ((canonicalBody order value context).run (env.cons (.right (.pair (encodeEntry x)
      (sequenceFoldRun (canonicalBody order value context) env (xs.map encodeEntry)).value)))).value = _
    rw [ih]
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.head?_cons, Option.map_some, optional_some_value]
      simp only [Ty.option, Ty.boolean, canonicalBody, cases_value, pair_value, right_value, first_value,
        second_value, call_value, ref_value, Environment.cons, Checked.parts_pair,
        Checked.branch_right, literal_value]
      erw [order.compare_spec]
      cases h : order.le y.1 x.1 <;>
        simp [encodeEntry, Checked.parts_pair, Checked.branch_left, Checked.branch_right, h, boolean, canonical]

theorem canonicalCode_spec (order : Order key) (values : List (Entry key value)) :
    (canonicalCode order value).meaning (encodeEntries values) = boolean (canonical order.le values) := by
  change (sequenceFoldRun (canonicalBody order value [_])
    (Environment.empty.cons (encodeEntries values))
    (sequenceValues (encodeEntries values))).value.parts.2 = _
  rw [show sequenceValues (encodeEntries values) = values.map encodeEntry from sequenceValues_sequence _,
    canonical_loop]
  rfl

theorem merge_spec {left right : Ty} (order : KeyOrder key) (capacity : Nat)
    (lhs : List (Entry key left)) (rhs : List (Entry key right)) :
    (merge order left right capacity).meaning (.pair (encodeEntries lhs) (encodeEntries rhs)) =
      if canonical order.le lhs && canonical order.le rhs then
        Library.optional ((mergeModel order.le capacity lhs rhs).map fun rows => sequence (rows.map encodeJoined))
      else .left .unit := by
  simp only [merge, choose_spec, conjunction_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, Checked.parts_pair, canonicalCode_spec, DomainAuthority.truth_boolean]
  split
  · simp only [toFunction_meaning, cases_value, second_value, natFold_value, call_value,
      pair_value, first_value, ref_value, Environment.cons, Checked.parts_pair,
      encodeEntries, length_spec, List.length_map, add_spec, Checked.asNat_nat,
      right_value, left_value, literal_value]
    have loop := merge_loop order.toOrder capacity
      (Environment.empty.cons (.pair (encodeEntries lhs) (encodeEntries rhs)))
      (lhs.length + rhs.length) 0 (⟨lhs, rhs, some []⟩ : MergeState key left right)
    erw [loop]
    simp only [encodeMerge, Checked.parts_pair]
    unfold mergeModel
    cases h : (mergeRun order.le capacity (lhs.length + rhs.length)
      (⟨lhs, rhs, some []⟩ : MergeState key left right)).rows with
    | none => rfl
    | some rows =>
      change Checked.right ((Traversal.reverseRows _).meaning (sequence (rows.map encodeJoined))) = _
      rw [Traversal.reverseRows_spec, ← List.map_reverse]
      rfl
  · rfl

theorem merge_rejects_noncanonical {left right : Ty} (order : KeyOrder key) (capacity : Nat)
    (lhs : List (Entry key left)) (rhs : List (Entry key right))
    (invalid : (canonical order.le lhs && canonical order.le rhs) = false) :
    (merge order left right capacity).meaning (.pair (encodeEntries lhs) (encodeEntries rhs)) =
      .left .unit := by
  rw [merge_spec, invalid]
  rfl

def groupDefinition (order : KeyOrder key) (eq : Equality key) (capacity countMax : Nat)
    (fits : countMax ≤ 2 ^ 63 - 1) :
    Module.Definition (PureFunction (.list key) (.option (GroupList key))) :=
  ⟨⟨"domain.collection.group", 1⟩, group order eq capacity countMax fits⟩
def groupSpecification (order : KeyOrder key) (capacity countMax : Nat) :
    Module.Specification (PureFunction (.list key) (.option (GroupList key))) :=
  ⟨⟨"domain.collection.sorted-count-groups", 1⟩, fun f => ∀ values,
    f.meaning (sequence values) = Library.optional
      ((groupModel order.toOrder (fun a b => decide (a = b)) capacity countMax values).map encodeGroups)⟩
theorem groupCertificate (order : KeyOrder key) (eq : Equality key) (capacity countMax : Nat)
    (fits : countMax ≤ 2 ^ 63 - 1) : Module.Certificate True
      (groupSpecification order capacity countMax) (groupDefinition order eq capacity countMax fits) :=
  ⟨fun _ => group_spec order eq capacity countMax fits⟩
def groupClient (order : KeyOrder key) (eq : Equality key) (capacity countMax : Nat)
    (fits : countMax ≤ 2 ^ 63 - 1) := Module.importDefinition
  (groupDefinition order eq capacity countMax fits) (groupSpecification order capacity countMax)
  (groupCertificate order eq capacity countMax fits) True.intro

def mergeDefinition (order : KeyOrder key) (left right : Ty) (capacity : Nat) :
    Module.Definition (PureFunction
      (.product (.list (.product key left)) (.list (.product key right)))
      (.option (.list (.product key (.product left right))))) :=
  ⟨⟨"domain.collection.merge-join", 1⟩, merge order left right capacity⟩
def mergeSpecification (order : KeyOrder key) (left right : Ty) (capacity : Nat) :
    Module.Specification (PureFunction
      (.product (.list (.product key left)) (.list (.product key right)))
      (.option (.list (.product key (.product left right))))) :=
  ⟨⟨"domain.collection.checked-sorted-merge", 1⟩, fun f => ∀ lhs rhs,
    f.meaning (.pair (encodeEntries lhs) (encodeEntries rhs)) =
      if canonical order.le lhs && canonical order.le rhs then
        Library.optional ((mergeModel order.le capacity lhs rhs).map fun rows => sequence (rows.map encodeJoined))
      else .left .unit⟩
theorem mergeCertificate (order : KeyOrder key) (left right : Ty) (capacity : Nat) : Module.Certificate True
    (mergeSpecification order left right capacity) (mergeDefinition order left right capacity) :=
  ⟨fun _ => merge_spec order capacity⟩
def mergeClient (order : KeyOrder key) (left right : Ty) (capacity : Nat) := Module.importDefinition
  (mergeDefinition order left right capacity) (mergeSpecification order left right capacity)
  (mergeCertificate order left right capacity) True.intro

/-- Public certificates export the signed fold's mathematical intermediate
    semantics, not merely the evaluator's reflexive equation. -/
def foldDefinition : Module.Definition (PureFunction (.list Binary.word) (.option Binary.word)) :=
  ⟨⟨"domain.collection.signed-fold", 1⟩, signedFold⟩
def foldSpecification : Module.Specification (PureFunction (.list Binary.word) (.option Binary.word)) :=
  ⟨⟨"domain.collection.checked-prefix-fold", 1⟩, fun f => ∀ input,
    f.meaning input = Library.optional
      ((foldWords (some zeroWord) ((sequenceValues input).map Binary.decode)).map Binary.encode)⟩
theorem foldCertificate : Module.Certificate True foldSpecification foldDefinition :=
  ⟨fun _ => signedFold_checked⟩
def foldClient := Module.importDefinition foldDefinition foldSpecification foldCertificate True.intro

/-- A nominal target range is checked after (not instead of) EACH i64 addition.
    Invalid-width range endpoints reject through the signed comparator. -/
def signedLessEqual : PureFunction (.product Binary.word Binary.word) .boolean :=
  ((SignedCompare.client 63).val).compose
    (cases (ref .zero) (literal (boolean false))
      (cases (ref .zero) (literal (boolean true))
        (cases (ref .zero) (literal (boolean true)) (literal (boolean false))))).toFunction

def signedLeModel (lhs rhs : List Bool) : Bool :=
  match SignedCompare.model 63 lhs rhs with
  | some .lt | some .eq => true
  | _ => false

theorem signedLessEqual_spec (lhs rhs : Checked Binary.word) :
    signedLessEqual.meaning (.pair lhs rhs) =
      boolean (signedLeModel (Binary.decode lhs) (Binary.decode rhs)) := by
  unfold signedLessEqual
  rw [PureFunction.compose_meaning]
  erw [SignedCompare.client_spec]
  simp only [Checked.parts_pair]
  unfold signedLeModel
  cases h : SignedCompare.model 63 (Binary.decode lhs) (Binary.decode rhs) with
  | none => rfl
  | some order => cases order <;> rfl

def nominalResult (lower upper : Checked Binary.word) :
    PureFunction (.option Binary.word) (.option Binary.word) :=
  (cases (ref .zero) (left (literal .unit))
    (call (choose (conjunction
      ((fork (constant lower) (PureFunction.identity _)).compose signedLessEqual)
      ((fork (PureFunction.identity _) (constant upper)).compose signedLessEqual))
      (right (ref .zero)).toFunction (constant (.left .unit))) (ref .zero))).toFunction

/-- Nominal checking follows every native checked addition. The zero seed is
    not rejected before a nonempty exact fold; the final filter also validates
    the empty fold's result. Capacity-only source admission is a distinct,
    stronger universal prefix obligation. -/
def nominalWithin (lower upper word : List Bool) : Bool :=
  signedLeModel lower word && signedLeModel word upper

def nominalStep (lower upper : List Bool) (acc : Option (List Bool)) (word : List Bool) :
    Option (List Bool) := (signedStep acc word).filter (nominalWithin lower upper)

def nominalFoldFrom (lower upper : List Bool) (acc : Option (List Bool)) (words : List (List Bool)) :=
  words.foldl (nominalStep lower upper) acc

def nominalFoldModel (lower upper : List Bool) (words : List (List Bool)) :=
  (nominalFoldFrom lower upper (some zeroWord) words).filter (nominalWithin lower upper)

def signedRangeStep (lower upper : Checked Binary.word) :
    PureFunction (.product (.option Binary.word) Binary.word) (.option Binary.word) :=
  signedStepCode.compose (nominalResult lower upper)

def signedFoldRange (lower upper : Checked Binary.word) :
    PureFunction (.list Binary.word) (.option Binary.word) :=
  (fork (constant (b := .option Binary.word) (.right (Binary.encode zeroWord)))
    (PureFunction.identity _)).compose
      ((foldLeft (signedRangeStep lower upper)).compose (nominalResult lower upper))

theorem nominalResult_spec (lower upper : Checked Binary.word) (result : Option (List Bool)) :
    (nominalResult lower upper).meaning (Library.optional (result.map Binary.encode)) =
      Library.optional ((result.filter fun word => signedLeModel (Binary.decode lower) word &&
        signedLeModel word (Binary.decode upper)).map Binary.encode) := by
  cases result with
  | none => rfl
  | some word =>
    simp only [nominalResult, Library.optional, Option.map, toFunction_meaning, cases_value,
      ref_value, Environment.cons, Checked.branch_right, call_value,
      choose_spec, conjunction_spec, PureFunction.compose_meaning, fork_spec,
      constant_spec, identity_spec, signedLessEqual_spec, Binary.decode_encode,
      DomainAuthority.truth_boolean, right_value]
    cases h : signedLeModel (Binary.decode lower) word && signedLeModel word (Binary.decode upper) <;>
      simp [h, Option.filter, Library.optional]

theorem signedRangeStep_spec (lower upper : Checked Binary.word) (acc : Option (List Bool))
    (word : List Bool) :
    (signedRangeStep lower upper).meaning
      (.pair (Library.optional (acc.map Binary.encode)) (Binary.encode word)) =
      Library.optional ((nominalStep (Binary.decode lower) (Binary.decode upper) acc word).map Binary.encode) := by
  simp only [signedRangeStep, PureFunction.compose_meaning, signedStepCode_spec, nominalResult_spec]
  rfl

theorem nominal_fold_acc (lower upper : Checked Binary.word) (words : List (List Bool))
    (acc : Option (List Bool)) :
    (words.map Binary.encode).foldl (fun s x => (signedRangeStep lower upper).meaning (.pair s x))
      (Library.optional (acc.map Binary.encode)) = Library.optional
      ((nominalFoldFrom (Binary.decode lower) (Binary.decode upper) acc words).map Binary.encode) := by
  induction words generalizing acc with
  | nil => rfl
  | cons word rest ih =>
    simp only [List.map_cons, List.foldl_cons, signedRangeStep_spec]
    exact ih (nominalStep (Binary.decode lower) (Binary.decode upper) acc word)

theorem signedFoldRange_words (lower upper : Checked Binary.word) (words : List (List Bool)) :
    (signedFoldRange lower upper).meaning (sequence (words.map Binary.encode)) =
      Library.optional ((nominalFoldModel (Binary.decode lower) (Binary.decode upper) words).map Binary.encode) := by
  simp only [signedFoldRange, PureFunction.compose_meaning, fork_spec, constant_spec,
    identity_spec, foldLeft_spec]
  rw [show (Checked.right (Binary.encode zeroWord) : Checked (.option Binary.word)) =
    Library.optional ((some zeroWord).map Binary.encode) from rfl, nominal_fold_acc, nominalResult_spec]
  rfl

theorem signedFoldRange_spec (lower upper : Checked Binary.word) (input : Checked (.list Binary.word)) :
    (signedFoldRange lower upper).meaning input =
      Library.optional ((nominalFoldModel (Binary.decode lower) (Binary.decode upper)
        ((sequenceValues input).map Binary.decode)).map Binary.encode) := by
  have law := signedFoldRange_words lower upper ((sequenceValues input).map Binary.decode)
  have encoded : ((sequenceValues input).map Binary.decode).map Binary.encode = sequenceValues input := by
    induction sequenceValues input with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, Binary.encode_decode, ih]
  simpa only [encoded, sequence_sequenceValues] using law

theorem nominalFoldFrom_none (lower upper : List Bool) (words : List (List Bool)) :
    nominalFoldFrom lower upper none words = none := by
  induction words with
  | nil => rfl
  | cons word rest ih => exact ih

theorem nominalFoldFrom_append (lower upper : List Bool) (acc : Option (List Bool))
    (initialItems suffix : List (List Bool)) :
    nominalFoldFrom lower upper acc (initialItems ++ suffix) =
      nominalFoldFrom lower upper (nominalFoldFrom lower upper acc initialItems) suffix :=
  List.foldl_append

theorem nominal_prefix_failure_rejects (lower upper : List Bool) (initialItems suffix : List (List Bool))
    (failed : nominalFoldFrom lower upper (some zeroWord) initialItems = none) :
    nominalFoldModel lower upper (initialItems ++ suffix) = none := by
  unfold nominalFoldModel
  rw [nominalFoldFrom_append, failed, nominalFoldFrom_none]
  rfl

theorem signedFoldRange_prefix_rejection (lower upper : Checked Binary.word)
    (initialItems suffix : List (List Bool))
    (failed : nominalFoldFrom (Binary.decode lower) (Binary.decode upper) (some zeroWord) initialItems = none) :
    (signedFoldRange lower upper).meaning (sequence ((initialItems ++ suffix).map Binary.encode)) = .left .unit := by
  rw [signedFoldRange_words, nominal_prefix_failure_rejects _ _ initialItems suffix failed]
  rfl

private theorem optionFilter_success {α : Type} (value : Option α) (predicate : α → Bool) (result : α)
    (success : value.filter predicate = some result) : value = some result ∧ predicate result = true := by
  cases value with
  | none => cases success
  | some value =>
    cases allowed : predicate value with
    | false => simp only [Option.filter, allowed] at success; cases success
    | true =>
      simp only [Option.filter, allowed] at success
      cases success
      exact ⟨rfl, allowed⟩

/-- Each constructor carries both the native i64 addition and the actual
    nominal range check for that intermediate value, in source iteration order. -/
inductive NominalTrace (lower upper : List Bool) : List Bool → List (List Bool) → List Bool → Prop
  | nil (acc) : NominalTrace lower upper acc [] acc
  | cons (acc word next result rest)
      (addition : SignedWord.checkedAddModel 63 acc word = some next)
      (within : nominalWithin lower upper next = true)
      (tail : NominalTrace lower upper next rest result) :
      NominalTrace lower upper acc (word :: rest) result

theorem nominalFoldFrom_trace (lower upper : List Bool) (words : List (List Bool)) (acc result : List Bool)
    (success : nominalFoldFrom lower upper (some acc) words = some result) :
    NominalTrace lower upper acc words result := by
  induction words generalizing acc with
  | nil => cases success; exact .nil _
  | cons word rest ih =>
    change nominalFoldFrom lower upper (nominalStep lower upper (some acc) word) rest = some result at success
    cases step : nominalStep lower upper (some acc) word with
    | none =>
      rw [step, nominalFoldFrom_none] at success
      cases success
    | some next =>
      have facts := optionFilter_success (signedStep (some acc) word) (nominalWithin lower upper) next step
      have addition : SignedWord.checkedAddModel 63 acc word = some next := facts.1
      apply NominalTrace.cons acc word next result rest addition facts.2
      apply ih next
      rw [step] at success
      exact success

theorem NominalTrace.checked (trace : NominalTrace lower upper acc words result) : CheckedTrace acc words result := by
  induction trace with
  | nil acc => exact .nil acc
  | cons acc word next result rest addition within tail ih =>
    exact .cons acc word next result rest addition ih

theorem nominalFold_success (lower upper : List Bool) (words : List (List Bool)) (result : List Bool)
    (success : nominalFoldModel lower upper words = some result) :
    NominalTrace lower upper zeroWord words result ∧ nominalWithin lower upper result = true := by
  have facts := optionFilter_success (nominalFoldFrom lower upper (some zeroWord) words)
    (nominalWithin lower upper) result success
  exact ⟨nominalFoldFrom_trace lower upper words zeroWord result facts.1, facts.2⟩

theorem signedLeModel_sound (lhs rhs : List Bool) (accepted : signedLeModel lhs rhs = true) :
    lhs.length = 64 ∧ rhs.length = 64 ∧ SignedWord.signedValue lhs ≤ SignedWord.signedValue rhs := by
  cases comparison : SignedCompare.model 63 lhs rhs with
  | none => simp only [signedLeModel, comparison] at accepted; cases accepted
  | some order =>
    cases order with
    | lt =>
      have facts := (SignedCompare.model_some_iff 63 lhs rhs .lt).mp comparison
      have ordered : SignedWord.signedValue lhs < SignedWord.signedValue rhs := facts.2.2
      exact ⟨facts.1, facts.2.1, by omega⟩
    | eq =>
      have facts := (SignedCompare.model_some_iff 63 lhs rhs .eq).mp comparison
      have ordered : SignedWord.signedValue lhs = SignedWord.signedValue rhs := facts.2.2
      exact ⟨facts.1, facts.2.1, by omega⟩
    | gt => simp only [signedLeModel, comparison] at accepted; cases accepted

theorem nominalWithin_sound (lower upper word : List Bool) (accepted : nominalWithin lower upper word = true) :
    lower.length = 64 ∧ upper.length = 64 ∧ word.length = 64 ∧
      SignedWord.signedValue lower ≤ SignedWord.signedValue word ∧
      SignedWord.signedValue word ≤ SignedWord.signedValue upper := by
  have checks : signedLeModel lower word = true ∧ signedLeModel word upper = true := by
    simpa only [nominalWithin, Bool.and_eq_true] using accepted
  have low := signedLeModel_sound lower word checks.1
  have high := signedLeModel_sound word upper checks.2
  exact ⟨low.1, high.2.1, low.2.1, low.2.2, high.2.2⟩

end Ral.DomainCollection
