import Ral.BinaryWordData

namespace Ral.Library.Binary

open PureTerm

/-- Width specializes the P0 syntax structurally. Ordinary calls retain the
    callee's shared value/steps/cells result.
    Zero width requires both tails empty; no suffix is silently truncated. -/
def zipBody : (width : Nat) →
    PureTerm [.product word word] (.option (.list bitPair))
  | 0 =>
    cases (unroll (first (ref .zero)))
      (cases (unroll (second (ref (.successor .zero))))
        (right (literal (encodePairs [])))
        (left (literal .unit)))
      (left (literal .unit))
  | width + 1 =>
    cases (unroll (first (ref .zero)))
      (left (literal .unit))
      (cases (unroll (second (ref (.successor .zero))))
        (left (literal .unit))
        (cases (call (zipBody width).toFunction
          (pair (second (ref (.successor .zero))) (second (ref .zero))))
          (left (literal .unit))
          (right (sequenceCons
            (pair (first (ref (.successor (.successor .zero))))
              (first (ref (.successor .zero))))
            (ref .zero)))))

def zipWords (width : Nat) :
    PureFunction (.product word word) (.option (.list bitPair)) :=
  (zipBody width).toFunction

theorem zipWords_meaning_exact (width : Nat) (input : Checked (.product word word)) :
    (zipWords width).meaning input =
      ((zipBody width).run (Environment.empty.cons input)).value := rfl

theorem zipWords_steps_exact (width : Nat) (input : Checked (.product word word)) :
    (zipWords width).steps input =
      ((zipBody width).run (Environment.empty.cons input)).steps := rfl

theorem zipWords_cells_exact (width : Nat) (input : Checked (.product word word)) :
    (zipWords width).cells input =
      ((zipBody width).run (Environment.empty.cons input)).cells := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem zipBody_spec (width : Nat) (lhs rhs : List Bool) :
    ((zipBody width).run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      optional ((zipModel width lhs rhs).map encodePairs) := by
  induction width generalizing lhs rhs with
  | zero => cases lhs <;> cases rhs <;> rfl
  | succ width ih =>
    cases lhs with
    | nil => rfl
    | cons a as =>
      cases rhs with
      | nil => rfl
      | cons b bs =>
        simp only [zipBody]
        simp only [PureTerm.cases, unroll, first, second, ref, call, toFunction,
          literal, left, right, sequenceCons, pair, roll, Environment.cons,
          encode, List.map, sequence, Checked.parts, Checked.unroll,
          Checked.branch, Checked.pair, Checked.roll, Checked.right,
          word, bitPair, Ty.list, Ty.boolean, Ty.option, Desc.instantiate]
        erw [ih]
        change _ = optional (((zipModel width as bs).map (fun rest => (a, b) :: rest)).map encodePairs)
        cases zipModel width as bs <;> rfl

theorem zipWords_spec (width : Nat) (lhs rhs : List Bool) :
    (zipWords width).meaning (.pair (encode lhs) (encode rhs)) =
      optional ((zipModel width lhs rhs).map encodePairs) := by
  rw [zipWords_meaning_exact]
  exact zipBody_spec width lhs rhs

theorem zipWords_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    (zipWords width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encodePairs (lhs.zip rhs)) := by
  rw [zipWords_spec, zipModel_valid width lhs rhs leftWidth rightWidth]
  rfl

theorem zipWords_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    (zipWords width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [zipWords_spec, zipModel_invalid width lhs rhs invalid]
  rfl

/-- A finite truth table is compiled to ordinary P0 sum elimination. -/
def boolUnary (table : Bool → Checked output) : PureFunction .boolean output :=
  (cases (ref .zero) (literal (table true)) (literal (table false))).toFunction

def boolBinary (table : Bool → Bool → Checked output) : PureFunction bitPair output :=
  (cases (first (ref .zero))
    (call (boolUnary (table true)) (second (ref (.successor .zero))))
    (call (boolUnary (table false)) (second (ref (.successor .zero))))).toFunction

theorem boolBinary_spec (table : Bool → Bool → Checked output) (a b : Bool) :
    (boolBinary table).meaning (encodePair (a, b)) = table a b := by
  cases a <;> cases b <;> rfl

def fullAdder : PureFunction (.product .boolean bitPair) bitPair :=
  (cases (first (ref .zero))
    (call (boolBinary (fun b carry => encodePair (fullBit true b carry)))
      (second (ref (.successor .zero))))
    (call (boolBinary (fun b carry => encodePair (fullBit false b carry)))
      (second (ref (.successor .zero))))).toFunction

theorem fullAdder_spec (a b carry : Bool) :
    fullAdder.meaning (.pair (boolean a) (encodePair (b, carry))) =
      encodePair (fullBit a b carry) := by
  cases a <;> cases b <;> cases carry <;> rfl

def addStep : PureFunction (.product bitPair sumResult) sumResult :=
  (bind (call fullAdder
      (pair (first (first (ref .zero)))
        (pair (second (first (ref .zero))) (first (second (ref .zero))))))
    (pair (first (ref .zero))
      (sequenceCons (second (ref .zero))
        (second (second (ref (.successor .zero))))))).toFunction

theorem addStep_spec (bits : Bool × Bool) (rest : Bool × List Bool) :
    addStep.meaning (.pair (encodePair bits) (encodeSum rest)) =
      encodeSum (addBit bits rest) := by
  rcases bits with ⟨a, b⟩
  rcases rest with ⟨carry, sum⟩
  cases a <;> cases b <;> cases carry <;> rfl

def addBody (context : List Ty) :
    PureTerm (.sum .unit (.product bitPair sumResult) :: context) sumResult :=
  cases (ref .zero) (literal (encodeSum (false, [])))
    (call addStep (ref .zero))

def addPairs : PureFunction (.list bitPair) sumResult :=
  (sequenceFold (ref .zero) (addBody [.list bitPair])).toFunction

theorem addPairs_loop (env : Environment context) (bits : List (Bool × Bool)) :
    (sequenceFoldRun (addBody context) env (bits.map encodePair)).value =
      encodeSum (addModel bits) := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    change addStep.meaning (.pair (encodePair bit)
      (sequenceFoldRun (addBody context) env (rest.map encodePair)).value) = _
    rw [ih]
    exact addStep_spec bit (addModel rest)

theorem addPairs_spec (bits : List (Bool × Bool)) :
    addPairs.meaning (encodePairs bits) = encodeSum (addModel bits) := by
  change (sequenceFoldRun (addBody [.list bitPair])
    (Environment.empty.cons (encodePairs bits)) (sequenceValues (encodePairs bits))).value = _
  rw [show sequenceValues (encodePairs bits) = bits.map encodePair from
    sequenceValues_sequence _]
  exact addPairs_loop _ _

def compareStep : PureFunction (.product bitPair ordering) ordering :=
  (cases (first (first (ref .zero)))
    (cases (second (first (ref (.successor .zero))))
      (second (ref (.successor (.successor .zero))))
      (literal (encodeOrdering .gt)))
    (cases (second (first (ref (.successor .zero))))
      (literal (encodeOrdering .lt))
      (second (ref (.successor (.successor .zero)))))).toFunction

theorem compareStep_spec (bits : Bool × Bool) (rest : Ordering) :
    compareStep.meaning (.pair (encodePair bits) (encodeOrdering rest)) =
      encodeOrdering (compareBit bits.1 bits.2 rest) := by
  rcases bits with ⟨a, b⟩
  cases a <;> cases b <;> rfl

def compareBody (context : List Ty) :
    PureTerm (.sum .unit (.product bitPair ordering) :: context) ordering :=
  cases (ref .zero) (literal (encodeOrdering .eq)) (call compareStep (ref .zero))

def comparePairs : PureFunction (.list bitPair) ordering :=
  (sequenceFold (ref .zero) (compareBody [.list bitPair])).toFunction

theorem comparePairs_loop (env : Environment context) (bits : List (Bool × Bool)) :
    (sequenceFoldRun (compareBody context) env (bits.map encodePair)).value =
      encodeOrdering (compareModel bits) := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    change compareStep.meaning (.pair (encodePair bit)
      (sequenceFoldRun (compareBody context) env (rest.map encodePair)).value) = _
    rw [ih]
    exact compareStep_spec bit (compareModel rest)

theorem comparePairs_spec (bits : List (Bool × Bool)) :
    comparePairs.meaning (encodePairs bits) = encodeOrdering (compareModel bits) := by
  change (sequenceFoldRun (compareBody [.list bitPair])
    (Environment.empty.cons (encodePairs bits)) (sequenceValues (encodePairs bits))).value = _
  rw [show sequenceValues (encodePairs bits) = bits.map encodePair from
    sequenceValues_sequence _]
  exact comparePairs_loop _ _

/-- Option mapping is executable sum elimination, including the rejection path. -/
def mapOption (function : PureFunction a b) : PureFunction (.option a) (.option b) :=
  (cases (ref .zero) (left (literal .unit)) (right (call function (ref .zero)))).toFunction

theorem mapOption_spec (function : PureFunction a b) (input : Option (Checked a)) :
    (mapOption function).meaning (optional input) = optional (input.map function.meaning) := by
  cases input <;> rfl

def add (width : Nat) : PureFunction (.product word word) (.option sumResult) :=
  (zipWords width).compose (mapOption addPairs)

def compare (width : Nat) : PureFunction (.product word word) (.option ordering) :=
  (zipWords width).compose (mapOption comparePairs)

theorem add_spec (width : Nat) (lhs rhs : List Bool) :
    (add width).meaning (.pair (encode lhs) (encode rhs)) =
      optional ((zipModel width lhs rhs).map (fun bits => encodeSum (addModel bits))) := by
  simp only [add, PureFunction.compose_meaning, zipWords_spec, mapOption_spec, Option.map_map]
  cases zipModel width lhs rhs with
  | none => rfl
  | some bits => exact congrArg (fun result => Checked.right result) (addPairs_spec bits)

theorem compare_spec (width : Nat) (lhs rhs : List Bool) :
    (compare width).meaning (.pair (encode lhs) (encode rhs)) =
      optional ((zipModel width lhs rhs).map (fun bits => encodeOrdering (compareModel bits))) := by
  simp only [compare, PureFunction.compose_meaning, zipWords_spec, mapOption_spec, Option.map_map]
  cases zipModel width lhs rhs with
  | none => rfl
  | some bits => exact congrArg (fun result => Checked.right result) (comparePairs_spec bits)

theorem add_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    (add width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encodeSum (addModel (lhs.zip rhs))) ∧
    (addModel (lhs.zip rhs)).2.length = width ∧
    bitValue (addModel (lhs.zip rhs)).1 * 2 ^ width + value (addModel (lhs.zip rhs)).2 =
      value lhs + value rhs := by
  have same : lhs.length = rhs.length := leftWidth.trans rightWidth.symm
  have projections := zip_projections lhs rhs same
  have zippedLength : (lhs.zip rhs).length = width := (zip_length lhs rhs same).trans leftWidth
  constructor
  · rw [add_spec, zipModel_valid width lhs rhs leftWidth rightWidth]
    rfl
  constructor
  · rw [addModel_length, zippedLength]
  · simpa only [zippedLength, projections.1, projections.2] using
      addModel_conservation (lhs.zip rhs)

theorem compare_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    (compare width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encodeOrdering (compareModel (lhs.zip rhs))) ∧
    (compareModel (lhs.zip rhs) = .lt ↔ value lhs < value rhs) ∧
    (compareModel (lhs.zip rhs) = .eq ↔ value lhs = value rhs) ∧
    (compareModel (lhs.zip rhs) = .gt ↔ value rhs < value lhs) := by
  have same : lhs.length = rhs.length := leftWidth.trans rightWidth.symm
  have projections := zip_projections lhs rhs same
  constructor
  · rw [compare_spec, zipModel_valid width lhs rhs leftWidth rightWidth]
    rfl
  · simpa only [projections.1, projections.2] using compareModel_spec (lhs.zip rhs)

theorem add_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    (add width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [add_spec, zipModel_invalid width lhs rhs invalid]
  rfl

theorem compare_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    (compare width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [compare_spec, zipModel_invalid width lhs rhs invalid]
  rfl

/-- Total checked-input laws follow from the representation inverse; encoded
    examples are not a restriction on the operator's domain. -/
theorem add_checked (width : Nat) (lhs rhs : Checked word) :
    (add width).meaning (.pair lhs rhs) =
      optional ((zipModel width (decode lhs) (decode rhs)).map
        (fun bits => encodeSum (addModel bits))) := by
  simpa only [encode_decode] using add_spec width (decode lhs) (decode rhs)

theorem compare_checked (width : Nat) (lhs rhs : Checked word) :
    (compare width).meaning (.pair lhs rhs) =
      optional ((zipModel width (decode lhs) (decode rhs)).map
        (fun bits => encodeOrdering (compareModel bits))) := by
  simpa only [encode_decode] using compare_spec width (decode lhs) (decode rhs)

theorem zero_width_add :
    (add 0).meaning (.pair (encode []) (encode [])) =
      .right (encodeSum (false, [])) := rfl

theorem zero_width_compare :
    (compare 0).meaning (.pair (encode []) (encode [])) = .right (encodeOrdering .eq) := rfl

theorem zipWords_checked (width : Nat) (lhs rhs : Checked word) :
    (zipWords width).meaning (.pair lhs rhs) =
      optional ((zipModel width (decode lhs) (decode rhs)).map encodePairs) := by
  simpa only [encode_decode] using zipWords_spec width (decode lhs) (decode rhs)

theorem zero_width_zip :
    (zipWords 0).meaning (.pair (encode []) (encode [])) = .right (encodePairs []) := rfl

/-- Short and long operands are both rejected, including a nonempty operand
    at zero width. No rejection is confused with a machine resource failure. -/
theorem width_rejected (width : Nat) (lhs rhs : List Bool)
    (outside : lhs.length < width ∨ width < lhs.length ∨
      rhs.length < width ∨ width < rhs.length) :
    (zipWords width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit ∧
    (add width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit ∧
    (compare width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  have invalid : lhs.length ≠ width ∨ rhs.length ≠ width := by omega
  exact ⟨zipWords_invalid width lhs rhs invalid,
    add_invalid width lhs rhs invalid, compare_invalid width lhs rhs invalid⟩

theorem zipWords_executes (width : Nat) (lhs rhs : Checked word) (world : World [] .unit) :
    evaluate ((zipWords width).steps (.pair lhs rhs) + extraSteps)
      ((zipWords width).cells (.pair lhs rhs) + extraCells)
      (zipWords width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success ((zipWords width).meaning (.pair lhs rhs)) world extraSteps extraCells :=
  ((zipWords width).correct (.pair lhs rhs) world).execute

/-- Costs below are the exact existing CEK step/cumulative-cell certificates.
    They are not physical allocations, native timing, or production operation charges. -/
theorem add_executes (width : Nat) (lhs rhs : Checked word) (world : World [] .unit) :
    evaluate ((add width).steps (.pair lhs rhs) + extraSteps)
      ((add width).cells (.pair lhs rhs) + extraCells)
      (add width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success ((add width).meaning (.pair lhs rhs)) world extraSteps extraCells :=
  ((add width).correct (.pair lhs rhs) world).execute

theorem compare_executes (width : Nat) (lhs rhs : Checked word) (world : World [] .unit) :
    evaluate ((compare width).steps (.pair lhs rhs) + extraSteps)
      ((compare width).cells (.pair lhs rhs) + extraCells)
      (compare width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success ((compare width).meaning (.pair lhs rhs)) world extraSteps extraCells :=
  ((compare width).correct (.pair lhs rhs) world).execute

end Ral.Library.Binary
