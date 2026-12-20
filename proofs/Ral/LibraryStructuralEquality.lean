import Ral.SnapshotData

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.Library.StructuralEquality

open PureTerm SnapshotData

/-- Structural equality preserves the actual product and fixed-word payloads. -/
def unitEquality : Equality .unit where
  compare := constant (boolean true)
  correct x y := by
    obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y
    cases hx; cases hy; rfl

def boolEquality : Equality .boolean where
  compare := Binary.boolBinary (fun a b => boolean (a == b))
  correct x y := by
    rw [← Binary.boolean_decodeBit x, ← Binary.boolean_decodeBit y]
    cases Binary.decodeBit x <;> cases Binary.decodeBit y <;> rfl

def productEquality {left right : Ty} (a : Equality left) (b : Equality right) : Equality (.product left right) where
  compare := conjunction
    ((fork ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _))).compose a.compare)
    ((fork ((fst _ _).compose (snd _ _)) ((snd _ _).compose (snd _ _))).compose b.compare)
  correct x y := by
    simp only [conjunction_spec, PureFunction.compose_meaning, fork_spec, fst_spec,
      snd_spec, Checked.parts_pair, a.correct, b.correct, DomainAuthority.truth_boolean]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hb⟩
      rw [← pair_eta x, ← pair_eta y, ha, hb]
    · intro h; cases h; exact ⟨rfl, rfl⟩

def fixedEquality : (width : Nat) → Equality (FixedWord.type width)
  | 0 => unitEquality
  | n + 1 => productEquality boolEquality (fixedEquality n)

end Ral.Library.StructuralEquality
