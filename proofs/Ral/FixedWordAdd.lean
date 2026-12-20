import Ral.FixedWordData
import Ral.BinaryWord
import Ral.Module

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.Library.FixedWord

open PureTerm

/-- Direct typed ripple carry. No temporary zip list, bit list, or width conversion. -/
def carryAddBody : (width : Nat) →
    PureTerm [.product (type width) (type width)] (type (width + 1))
  | 0 => literal (.pair (boolean false) .unit)
  | width + 1 =>
    bind (call (carryAddBody width).toFunction
      (pair (second (first (ref .zero))) (second (second (ref .zero)))))
      (bind (call Binary.fullAdder
        (pair (first (first (ref (.successor .zero))))
          (pair (first (second (ref (.successor .zero)))) (first (ref .zero)))))
        (pair (first (ref .zero))
          (pair (second (ref .zero)) (second (ref (.successor .zero))))))

def carryAdd (width : Nat) :
    PureFunction (.product (type width) (type width)) (type (width + 1)) :=
  (carryAddBody width).toFunction

private theorem fullAdder_checked (a b carry : Checked .boolean) :
    Binary.fullAdder.meaning (.pair a (.pair b carry)) =
      Binary.encodePair (Binary.fullBit (Binary.decodeBit a) (Binary.decodeBit b)
        (Binary.decodeBit carry)) := by
  simpa only [Binary.encodePair, Binary.boolean_decodeBit] using
    Binary.fullAdder_spec (Binary.decodeBit a) (Binary.decodeBit b) (Binary.decodeBit carry)

private theorem carryAddBody_succ (width : Nat) (lhs rhs : Checked (type (width + 1))) :
    ((carryAddBody (width + 1)).run (Environment.empty.cons (.pair lhs rhs))).value =
      let tail := ((carryAddBody width).run
        (Environment.empty.cons (.pair lhs.parts.2 rhs.parts.2))).value
      let next := Binary.fullAdder.meaning (.pair lhs.parts.1 (.pair rhs.parts.1 tail.parts.1))
      .pair next.parts.1 (.pair next.parts.2 tail.parts.2) := by
  simp only [carryAddBody, bind_value, call_value, toFunction_meaning,
    pair_value, first_value, second_value, ref_value, type, Binary.bitPair,
    Environment.cons, Checked.parts_pair]

private theorem decode_pair (width : Nat) (head : Checked .boolean) (tail : Checked (type width)) :
    decode (width + 1) (.pair head tail) = Binary.decodeBit head :: decode width tail := rfl

/-- Both projections agree with the independent ripple model used by the integer proof. -/
theorem carryAddBody_parts (width : Nat) (lhs rhs : Checked (type width)) :
    let result := ((carryAddBody width).run (Environment.empty.cons (.pair lhs rhs))).value
    Binary.decodeBit result.parts.1 = (addModel width lhs rhs).1 ∧
      decode width result.parts.2 = (addModel width lhs rhs).2 := by
  induction width with
  | zero => exact ⟨rfl, rfl⟩
  | succ width ih =>
    have tail := ih lhs.parts.2 rhs.parts.2
    simp only [carryAddBody_succ, fullAdder_checked, Binary.encodePair,
      Checked.parts_pair, decode_pair, Binary.decodeBit_boolean]
    simp only [addModel, pairs, decode, List.zip_cons_cons, Binary.addModel,
      Binary.addBit] at tail ⊢
    rw [tail.1, tail.2]
    exact ⟨rfl, rfl⟩

theorem carryAdd_parts (width : Nat) (lhs rhs : Checked (type width)) :
    let result := (carryAdd width).meaning (.pair lhs rhs)
    Binary.decodeBit result.parts.1 = (addModel width lhs rhs).1 ∧
      decode width result.parts.2 = (addModel width lhs rhs).2 :=
  carryAddBody_parts width lhs rhs

/-- The extra leading bit retains the carry: the result is the full mathematical sum. -/
theorem carryAdd_exact (width : Nat) (lhs rhs : Checked (type width)) :
    value (width + 1) ((carryAdd width).meaning (.pair lhs rhs)) =
      value width lhs + value width rhs := by
  have parts := carryAdd_parts width lhs rhs
  simp only [value, decode, Binary.value, decode_length]
  rw [parts.1, parts.2]
  exact addModel_conservation width lhs rhs

theorem carryAdd_executes (width : Nat) (lhs rhs : Checked (type width)) (world : World [] .unit) :
    evaluate ((carryAdd width).steps (.pair lhs rhs) + extraSteps)
      ((carryAdd width).cells (.pair lhs rhs) + extraCells)
      (carryAdd width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success ((carryAdd width).meaning (.pair lhs rhs)) world extraSteps extraCells :=
  ((carryAdd width).correct (.pair lhs rhs) world).execute

def carryDefinition (width : Nat) :
    Module.Definition (PureFunction (.product (type width) (type width)) (type (width + 1))) :=
  ⟨⟨"fixed-word.direct-carry-add", 1⟩, carryAdd width⟩

def carrySpecification (width : Nat) :
    Module.Specification (PureFunction (.product (type width) (type width)) (type (width + 1))) :=
  ⟨⟨"fixed-word.full-sum", 1⟩, fun function => ∀ lhs rhs,
    value (width + 1) (function.meaning (.pair lhs rhs)) = value width lhs + value width rhs⟩

theorem carryCertificate (width : Nat) :
    Module.Certificate True (carrySpecification width) (carryDefinition width) :=
  ⟨fun _ => carryAdd_exact width⟩

def carryClient (width : Nat) :=
  Module.importDefinition (carryDefinition width) (carrySpecification width) (carryCertificate width) True.intro

end Ral.Library.FixedWord
