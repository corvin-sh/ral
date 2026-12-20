import Ral.LibrarySort
import Ral.LibraryEquality
import Ral.SignedWord
import Ral.SnapshotData

namespace Ral.DomainCollectionData

open Library

/-- The failure state is absorbing: checking only the final sum is unsound. -/
def signedStep (acc : Option (List Bool)) (word : List Bool) : Option (List Bool) :=
  acc.bind fun previous => SignedWord.checkedAddModel 63 previous word

def foldWords (initial : Option (List Bool)) (words : List (List Bool)) : Option (List Bool) :=
  words.foldl signedStep initial

def zeroWord : List Bool := List.replicate 64 false

theorem foldWords_none (words : List (List Bool)) : foldWords none words = none := by
  induction words with
  | nil => rfl
  | cons x xs ih => exact ih

theorem foldWords_append (initial : Option (List Bool)) (initialItems suffix : List (List Bool)) :
    foldWords initial (initialItems ++ suffix) = foldWords (foldWords initial initialItems) suffix := by
  exact List.foldl_append

theorem prefix_failure_rejects (initialItems suffix : List (List Bool))
    (failure : foldWords (some zeroWord) initialItems = none) :
    foldWords (some zeroWord) (initialItems ++ suffix) = none := by
  rw [foldWords_append, failure, foldWords_none]

/-- Exact successful intermediate additions, in source iteration order. -/
inductive CheckedTrace : List Bool → List (List Bool) → List Bool → Prop
  | nil (acc) : CheckedTrace acc [] acc
  | cons (acc x next result rest)
      (addition : SignedWord.checkedAddModel 63 acc x = some next)
      (tail : CheckedTrace next rest result) : CheckedTrace acc (x :: rest) result

theorem foldWords_trace (words : List (List Bool)) (acc result : List Bool)
    (success : foldWords (some acc) words = some result) : CheckedTrace acc words result := by
  induction words generalizing acc with
  | nil => cases success; exact .nil _
  | cons x xs ih =>
    cases h : SignedWord.checkedAddModel 63 acc x with
    | none =>
      change foldWords (SignedWord.checkedAddModel 63 acc x) xs = some result at success
      rw [h, foldWords_none] at success
      cases success
    | some next =>
      apply CheckedTrace.cons acc x next result xs h
      apply ih next
      simpa only [foldWords, List.foldl_cons, signedStep, Option.bind_some, h] using success

theorem CheckedTrace.exact (trace : CheckedTrace acc words result) :
    SignedWord.signedValue result = SignedWord.signedValue acc +
      (words.map SignedWord.signedValue).sum := by
  induction trace with
  | nil => simp
  | cons acc x next result rest addition tail ih =>
    have law := SignedWord.success_exact 63 acc x next addition
    simp only [List.map_cons, List.sum_cons]
    rw [ih, law.2.2.2]
    omega

abbrev Groups (key : Ty) := List (Checked key × Nat)

def encodeGroup (entry : Checked key × Nat) : Checked (.product key .nat) :=
  .pair entry.1 (.nat entry.2)
def encodeGroups (groups : Groups key) : Checked (.list (.product key .nat)) :=
  sequence (groups.map encodeGroup)

/-- Accumulation is reversed, so the last group is available in constant time.
    Group and count capacities are checked on EACH insertion/increment. -/
def groupStep (same : Checked key → Checked key → Bool) (capacity countMax : Nat)
    (acc : Option (Groups key)) (value : Checked key) : Option (Groups key) :=
  acc.bind fun groups =>
    match groups with
    | [] => if 1 ≤ capacity ∧ 1 ≤ countMax then some [(value, 1)] else none
    | (last, count) :: rest =>
      if same value last then
        if count + 1 ≤ countMax then some ((last, count + 1) :: rest) else none
      else if groups.length + 1 ≤ capacity ∧ 1 ≤ countMax then
        some ((value, 1) :: groups) else none

def groupModel (order : Order key) (same : Checked key → Checked key → Bool)
    (capacity countMax : Nat) (values : List (Checked key)) : Option (Groups key) :=
  ((sortModel order values).foldl (groupStep same capacity countMax) (some [])).map List.reverse

theorem groupStep_failure (same : Checked key → Checked key → Bool) (capacity countMax : Nat)
    (value : Checked key) : groupStep same capacity countMax none value = none := rfl

def expandGroups (groups : Groups key) : List (Checked key) :=
  groups.flatMap fun entry => List.replicate entry.2 entry.1

/-- Every successful grouping step accounts for precisely one input item.
    The count is a multiplicity, not the number of distinct values. -/
theorem groupStep_expansion (capacity countMax : Nat) (groups result : Groups key)
    (value : Checked key)
    (success : groupStep (fun a b => decide (a = b)) capacity countMax (some groups) value = some result) :
    expandGroups result = value :: expandGroups groups := by
  cases groups with
  | nil =>
    simp only [groupStep, Option.bind_some] at success
    split at success
    · cases success; rfl
    · cases success
  | cons entry rest =>
    rcases entry with ⟨last, count⟩
    simp only [groupStep, Option.bind_some, decide_eq_true_eq] at success
    split at success
    · rename_i same
      subst last
      split at success
      · cases success
        simp [expandGroups, List.replicate_succ]
      · cases success
    · split at success
      · cases success; rfl
      · cases success

def GroupsBounded (capacity countMax : Nat) (groups : Groups key) : Prop :=
  groups.length ≤ capacity ∧ ∀ entry ∈ groups, 1 ≤ entry.2 ∧ entry.2 ≤ countMax

theorem groupStep_bounded (same : Checked key → Checked key → Bool) (capacity countMax : Nat)
    (groups result : Groups key) (value : Checked key)
    (before : GroupsBounded capacity countMax groups)
    (success : groupStep same capacity countMax (some groups) value = some result) :
    GroupsBounded capacity countMax result := by
  cases groups with
  | nil =>
    simp only [groupStep, Option.bind_some] at success
    split at success
    · rename_i fits; cases success
      simpa [GroupsBounded] using fits
    · cases success
  | cons entry rest =>
    rcases entry with ⟨last, count⟩
    simp only [groupStep, Option.bind_some] at success
    split at success
    · split at success
      · rename_i countFits
        cases success
        refine ⟨before.1, ?_⟩
        intro entry member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨by omega, countFits⟩
        · exact before.2 entry (List.mem_cons_of_mem _ member)
      · cases success
    · split at success
      · rename_i fits
        cases success
        refine ⟨fits.1, ?_⟩
        intro entry member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨by omega, fits.2⟩
        · exact before.2 entry member
      · cases success

theorem successful_prefix_exists (initialItems suffix : List (List Bool)) (result : List Bool)
    (success : foldWords (some zeroWord) (initialItems ++ suffix) = some result) :
    ∃ intermediate, foldWords (some zeroWord) initialItems = some intermediate := by
  cases h : foldWords (some zeroWord) initialItems with
  | none =>
    rw [prefix_failure_rejects initialItems suffix h] at success
    cases success
  | some intermediate => exact ⟨intermediate, rfl⟩

/-- Merge consumes exactly the head selected by the key comparison. On equal
    keys it consumes BOTH entries and emits one triple; it never cross-products
    duplicate map keys. Public admission below rejects duplicate/unsorted maps. -/
abbrev Entry (key value : Ty) := Checked key × Checked value
abbrev Joined (key left right : Ty) := Checked key × Checked left × Checked right

structure MergeState (key left right : Ty) where
  lhs : List (Entry key left)
  rhs : List (Entry key right)
  rows : Option (List (Joined key left right))

def mergeStep (le : Checked key → Checked key → Bool) (capacity : Nat)
    (s : MergeState key left right) : MergeState key left right :=
  match s.lhs, s.rhs with
  | (k, a) :: xs, (j, b) :: ys =>
    if le k j then
      if le j k then
        { lhs := xs, rhs := ys, rows := s.rows.bind fun rows =>
            if rows.length + 1 ≤ capacity then some ((k, a, b) :: rows) else none }
      else { s with lhs := xs }
    else { s with rhs := ys }
  | _, _ => s

def mergeRun (le : Checked key → Checked key → Bool) (capacity : Nat) :
    Nat → MergeState key left right → MergeState key left right
  | 0, state => state
  | n + 1, state => mergeRun le capacity n (mergeStep le capacity state)

def mergeModel (le : Checked key → Checked key → Bool) (capacity : Nat)
    (lhs : List (Entry key left)) (rhs : List (Entry key right)) :=
  ((mergeRun le capacity (lhs.length + rhs.length) ⟨lhs, rhs, some []⟩).rows).map List.reverse

/-- A computed strict key check, not an externally supplied sortedness flag. -/
def canonical (le : Checked key → Checked key → Bool) : List (Entry key value) → Bool
  | [] => true
  | [_] => true
  | (k, a) :: (j, b) :: rest => (!le j k) && canonical le ((j, b) :: rest)

def encodeEntry (entry : Entry key value) : Checked (.product key value) := .pair entry.1 entry.2
def encodeEntries (entries : List (Entry key value)) : Checked (.list (.product key value)) :=
  sequence (entries.map encodeEntry)
def encodeJoined (row : Joined key left right) : Checked (.product key (.product left right)) :=
  .pair row.1 (.pair row.2.1 row.2.2)
def encodeMerge (s : MergeState key left right) : Checked
    (.product (.list (.product key left))
      (.product (.list (.product key right)) (.option (.list (.product key (.product left right)))))) :=
  .pair (encodeEntries s.lhs) (.pair (encodeEntries s.rhs)
    (optional (s.rows.map fun rows => sequence (rows.map encodeJoined))))

end Ral.DomainCollectionData
