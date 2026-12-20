import Ral.RetentionRecords
import Ral.DomainEvolution
import Ral.AtomicPreparation

namespace Ral.TableConstraintData
open PureTerm Library SnapshotData

@[simp] theorem identity_spec (x : Checked a) :
    (PureFunction.identity a).meaning x = x := rfl

/-- A specification paired with executable P0 code, not a wire Boolean. -/
structure Check (a : Ty) where
  model : Checked a → Bool
  code : PureFunction a .boolean
  correct : ∀ x, code.meaning x = boolean (model x)

namespace Check

def pull (f : PureFunction a b) (p : Check b) : Check a where
  model x := p.model (f.meaning x)
  code := f.compose p.code
  correct x := by simp only [PureFunction.compose_meaning, p.correct]

def yes (a : Ty) : Check a := ⟨fun _ => true, constant (boolean true), fun _ => rfl⟩
def no (a : Ty) : Check a := ⟨fun _ => false, constant (boolean false), fun _ => rfl⟩
def neg (p : Check a) : Check a where
  model x := !(p.model x)
  code := choose p.code (constant (boolean false)) (constant (boolean true))
  correct x := by
    simp only [choose_spec, p.correct, DomainAuthority.truth_boolean, constant_spec]
    cases p.model x <;> rfl

def both (p q : Check a) : Check a where
  model x := p.model x && q.model x
  code := conjunction p.code q.code
  correct x := by simp only [conjunction_spec, p.correct, q.correct, DomainAuthority.truth_boolean]

def either (p q : Check a) : Check a := neg (both (neg p) (neg q))
def implies (p q : Check a) : Check a := either (neg p) q

def equal (e : Equality b) (f g : PureFunction a b) : Check a where
  model x := decide (f.meaning x = g.meaning x)
  code := (fork f g).compose e.compare
  correct x := by simp only [PureFunction.compose_meaning, fork_spec, e.correct]

def allWith (p : Check (.product ctx item)) : Check (.product ctx (.list item)) where
  model x := (sequenceValues x.parts.2).all (fun r => p.model (.pair x.parts.1 r))
  code := RetentionData.allWith p.code
  correct x := RetentionData.allWith_spec p.code (fun c r => p.model (.pair c r))
    (fun c r => p.correct (.pair c r)) x

def anyWith (p : Check (.product ctx item)) : Check (.product ctx (.list item)) :=
  neg (allWith (neg p))

theorem anyWith_model (p : Check (.product ctx item)) (x : Checked (.product ctx (.list item))) :
    (anyWith p).model x = (sequenceValues x.parts.2).any (fun r => p.model (.pair x.parts.1 r)) := by
  change (!((sequenceValues x.parts.2).all (fun r => !(p.model (.pair x.parts.1 r))))) = _
  induction sequenceValues x.parts.2 with
  | nil => rfl
  | cons h t ih => simp [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not, ih]

def every (p : Check item) : Check (.list item) :=
  pull (fork (constant Checked.unit) (PureFunction.identity _))
    (allWith (pull (snd _ _) p))

def numberIs (f : PureFunction a BinaryNatural.type) (n : Nat) : Check a :=
  equal BinaryNatural.equality f (constant (BinaryNatural.encode n))

def bounded (upper : Nat) : Check RetentionData.Signed :=
  ⟨RetentionRecords.bounded upper, RetentionRecords.boundCode upper, RetentionRecords.boundCode_spec upper⟩

def pairEquality {left right : Ty} (a : Equality left) (b : Equality right) :
    Equality (.product left right) where
  compare := (both
    (equal a ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _)))
    (equal b ((fst _ _).compose (snd _ _)) ((snd _ _).compose (snd _ _)))).code
  correct x y := by
    simp only [both, conjunction_spec, equal, PureFunction.compose_meaning, fork_spec,
      fst_spec, snd_spec, Checked.parts_pair, a.correct, b.correct, DomainAuthority.truth_boolean]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h, k⟩; rw [← pair_eta x, ← pair_eta y, h, k]
    · intro h; subst y; exact ⟨rfl, rfl⟩

/-- Full structural equality for signed values: no narrowing to host integers. -/
private theorem signedCases (x : Checked RetentionData.Signed) :
    (∃ n, x = Checked.left n) ∨ (∃ n, x = Checked.right n) := by
  obtain ⟨raw, typed⟩ := x
  cases typed with
  | left h => exact .inl ⟨⟨_, h⟩, rfl⟩
  | right h => exact .inr ⟨⟨_, h⟩, rfl⟩

def signedEquality : Equality RetentionData.Signed where
  compare := (cases (first (ref .zero))
    (cases (second (ref (.successor .zero)))
      (call BinaryNatural.equality.compare (pair (ref (.successor .zero)) (ref .zero)))
      (literal (boolean false)))
    (cases (second (ref (.successor .zero))) (literal (boolean false))
      (call BinaryNatural.equality.compare (pair (ref (.successor .zero)) (ref .zero))))).toFunction
  correct x y := by
    rcases signedCases x with ⟨a, hx⟩ | ⟨a, hx⟩ <;>
      rcases signedCases y with ⟨b, hy⟩ | ⟨b, hy⟩ <;> subst x <;> subst y
    · simp only [toFunction_meaning, cases_value, first_value, second_value, ref_value,
        Environment.cons, Checked.parts_pair, Checked.branch_left, call_value, pair_value]
      rw [BinaryNatural.equality.correct]
      have h : (Checked.left a : Checked RetentionData.Signed) = Checked.left b ↔ a = b := by
        constructor
        · intro h; simpa only [Checked.branch_left, Sum.inl.injEq] using congrArg Checked.branch h
        · intro h; cases h; rfl
      simp only [h]
    · have h : (Checked.left a : Checked RetentionData.Signed) ≠ Checked.right b := by
        intro h; have h := congrArg Checked.branch h; cases h
      change boolean false = boolean (decide _)
      simp only [h, decide_false]
    · have h : (Checked.right a : Checked RetentionData.Signed) ≠ Checked.left b := by
        intro h; have h := congrArg Checked.branch h; cases h
      change boolean false = boolean (decide _)
      simp only [h, decide_false]
    · simp only [toFunction_meaning, cases_value, first_value, second_value, ref_value,
        Environment.cons, Checked.parts_pair, Checked.branch_right, call_value, pair_value]
      rw [BinaryNatural.equality.correct]
      have h : (Checked.right a : Checked RetentionData.Signed) = Checked.right b ↔ a = b := by
        constructor
        · intro h; simpa only [Checked.branch_right, Sum.inr.injEq] using congrArg Checked.branch h
        · intro h; cases h; rfl
      simp only [h]

end Check

/-- A declared UNIQUE key. `participates` is false for rows outside its table or
    tuples containing SQL NULL. Tuple equality is complete, never a hash. The
    concrete source instances below have NOT NULL scalar fields. -/
structure Key (row : Ty) where
  type : Ty
  equality : Equality type
  project : PureFunction row type
  participates : Check row

namespace Key

def matchingKey (k : Key row) : Check (.product row row) :=
  Check.both (Check.pull (snd _ _) k.participates)
    (Check.equal k.equality ((fst _ _).compose k.project) ((snd _ _).compose k.project))

def one (k : Key row) : Check (.product (.list row) row) :=
  Check.implies (Check.pull (snd _ _) k.participates)
    (Check.numberIs
      (((fork (snd _ _) (fst _ _)).compose (RetentionData.filterWith k.matchingKey.code)).compose
        (BinaryNatural.length row)) 1)

def unique (k : Key row) : Check (.list row) :=
  Check.pull (fork (PureFunction.identity _) (PureFunction.identity _)) (Check.allWith k.one)

/-- This theorem exposes the actual all-pairs/count algorithm, including NULL
    exemption and duplicate physical entries (which must not be skipped as self). -/
theorem unique_model (k : Key row) (rows : List (Checked row)) :
    k.unique.model (sequence rows) = rows.all (fun r =>
      !(k.participates.model r) || decide
        ((rows.filter (fun s => k.participates.model s &&
          decide (k.project.meaning r = k.project.meaning s))).length = 1)) := by
  simp only [unique, Check.pull, Check.allWith, fork_spec, identity_spec,
    Checked.parts_pair, sequenceValues_sequence, one, Check.implies, Check.either,
    Check.neg, Check.both, Check.numberIs, Check.equal, snd_spec,
    PureFunction.compose_meaning, fst_spec,
    RetentionData.filterWith_spec k.matchingKey.code (fun r s => k.matchingKey.model (.pair r s))
      (fun r s => k.matchingKey.correct (.pair r s)),
    BinaryNatural.length_spec, constant_spec]
  congr 1
  funext r
  simp only [matchingKey, Check.both, Check.pull, Check.equal, snd_spec, fst_spec,
    PureFunction.compose_meaning, Checked.parts_pair]
  rw [Bool.not_and, Bool.not_not, Bool.not_not]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact BinaryNatural.encode_injective (of_decide_eq_true h)
  · intro h
    exact decide_eq_true_eq.mpr (congrArg BinaryNatural.encode h)

end Key

/-- FK comparison uses the declared target tuple order. Nullable source tuples
    bypass the existence search, precisely SQLite MATCH SIMPLE, not MATCH FULL. -/
def foreign (source target : Key row) (sameType : source.type = target.type) : Check (.list row) := by
  let sourceProject : PureFunction row target.type := sameType ▸ source.project
  let matchTarget := Check.both (Check.pull (snd _ _) target.participates)
    (Check.equal target.equality ((fst _ _).compose sourceProject) ((snd _ _).compose target.project))
  let one := Check.implies (Check.pull (snd _ _) source.participates)
    (Check.pull (fork (snd _ _) (fst _ _)) (Check.anyWith matchTarget))
  exact Check.pull (fork (PureFunction.identity _) (PureFunction.identity _)) (Check.allWith one)

/-- All declared constraints are compiled into P0 conjunctions. No catalog flag
    from the caller can waive a check. Empty lists mean no declared constraints. -/
def allChecks : List (Check a) → Check a
  | [] => Check.yes a
  | p :: ps => Check.both p (allChecks ps)

abbrev Input (row : Ty) := Ty.product (.list row) (.product (.list row) (.list row))
abbrev Output (row : Ty) := Ty.product (.list row) .nat

def beforeCode : PureFunction (Input row) (.list row) := fst _ _
def afterCode : PureFunction (Input row) (.list row) := (snd _ _).compose (fst _ _)
def participantsCode : PureFunction (Input row) (.list row) := (snd _ _).compose (snd _ _)

/-- A complete snapshot under one lock and atomic publication are adapter
    premises. Canonical decoding preserves signed values, exact text/bytes, SQL
    NULL, field and tuple order; schema authenticity is not proved by this code.
    `participants` contains physical (table,id) occurrences, not logical roles. -/
structure Schema (row : Ty) where
  physical : Key row
  rowValid : Check row
  /-- Ordered as (proposed survivor, previous row) at the same physical key.
      Deleted rows have no survivor; deletion is not an owner/tenant change. -/
  ownerPreserved : Check (.product row row)
  tenantPreserved : Check (.product row row)
  uniques : List (Key row)
  foreignKeys : List (Check (.list row))

end Ral.TableConstraintData
