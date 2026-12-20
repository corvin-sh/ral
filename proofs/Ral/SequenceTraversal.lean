import Ral.LibrarySequence
import Ral.Module

namespace Ral.Library.Traversal

open PureTerm

/-- The existing Library.length construction, retained as a shared-run body. -/
private def countBody (item : Ty) : PureTerm [.list item] .nat :=
  sequenceFold (ref .zero) (lengthBody item [.list item])

private theorem countBody_spec (values : List (Checked item)) :
    ((countBody item).run (Environment.empty.cons (sequence values))).value =
      .nat values.length :=
  length_spec values

/-- Unconsumed suffix and reversed prefix accumulator. -/
def reverseState (item : Ty) : Ty := .product (.list item) (.list item)

/-- Consume at most one head; exhausted input preserves the state. No numeric
    predecessor, subtraction, or magnitude comparison occurs in this step. -/
def reverseStep (item : Ty) (context : List Ty) :
    PureTerm (.nat :: reverseState item :: context) (reverseState item) :=
  cases (unroll (first (ref (.successor .zero))))
    (ref (.successor (.successor .zero)))
    (pair (second (ref .zero))
      (sequenceCons (first (ref .zero))
        (second (ref (.successor (.successor .zero))))))

set_option backward.isDefEq.respectTransparency.types false in
/-- Arbitrary-count invariant, including exhaustion and a nonempty accumulator. -/
theorem prefix_loop (env : Environment context) (values acc : List (Checked item))
    (count index : Nat) :
    (natLoopRun (reverseStep item context) env count index
      (.pair (sequence values) (sequence acc))).value =
      .pair (sequence (values.drop count))
        (sequence ((values.take count).reverse ++ acc)) := by
  induction count generalizing values acc index with
  | zero => rfl
  | succ count ih =>
    cases values with
    | nil =>
      change (natLoopRun (reverseStep item context) env count (index + 1)
        (.pair (sequence []) (sequence acc))).value = .pair (sequence []) (sequence acc)
      rw [ih]
      simp only [List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append]
    | cons head rest =>
      change (natLoopRun (reverseStep item context) env count (index + 1)
        (.pair (sequence rest) (sequence (head :: acc)))).value =
          .pair (sequence (rest.drop count))
            (sequence ((head :: rest.take count).reverse ++ acc))
      rw [ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

set_option backward.isDefEq.respectTransparency.types false in
theorem reverse_loop (env : Environment context) (values acc : List (Checked item))
    (index : Nat) :
    (natLoopRun (reverseStep item context) env values.length index
      (.pair (sequence values) (sequence acc))).value =
      .pair (sequence []) (sequence (values.reverse ++ acc)) := by
  induction values generalizing index acc with
  | nil => rfl
  | cons head rest ih =>
    change (natLoopRun (reverseStep item context) env rest.length (index + 1)
      (.pair (sequence rest) (sequence (head :: acc)))).value = _
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Two structural traversals, both bounded by this list's actual length.
    The P0 syntax is independent of the length and contents of the input. -/
def reverseBody (item : Ty) : PureTerm [.list item] (.list item) :=
  second (natFold (call (countBody item).toFunction (ref .zero))
    (pair (ref .zero) (literal (sequence [])))
    (reverseStep item [.list item]))

set_option backward.isDefEq.respectTransparency.types false in
theorem reverseBody_spec (values : List (Checked item)) :
    ((reverseBody item).run (Environment.empty.cons (sequence values))).value =
      sequence values.reverse := by
  simp only [reverseBody, second_value, natFold_value, call_value, toFunction_meaning,
    ref_value, Environment.cons, countBody_spec, Checked.asNat_nat,
    pair_value, literal_value]
  erw [reverse_loop]
  simp only [List.append_nil, Checked.parts_pair]

theorem reverseBody_checked (input : Checked (.list item)) :
    ((reverseBody item).run (Environment.empty.cons input)).value =
      sequence (sequenceValues input).reverse := by
  simpa only [sequence_sequenceValues] using reverseBody_spec (sequenceValues input)

def reverseRows (item : Ty) : PureFunction (.list item) (.list item) :=
  (reverseBody item).toFunction

theorem reverseRows_spec (values : List (Checked item)) :
    (reverseRows item).meaning (sequence values) = sequence values.reverse :=
  reverseBody_spec values

theorem reverseRows_checked (input : Checked (.list item)) :
    (reverseRows item).meaning input = sequence (sequenceValues input).reverse :=
  reverseBody_checked input

/-- Count-bounded prefix traversal followed by length-bounded reversal of only
    the accumulated prefix. The syntax does not depend on the count or list.
    Callers must bound untrusted counts; exhaustion still executes the remaining
    natFold iterations. This is not a native-runtime efficiency claim. -/
def takeRowsBody (item : Ty) : PureTerm [.product .nat (.list item)] (.list item) :=
  call (reverseBody item).toFunction
    (second (natFold (first (ref .zero))
      (pair (second (ref .zero)) (literal (sequence [])))
      (reverseStep item [.product .nat (.list item)])))

set_option backward.isDefEq.respectTransparency.types false in
theorem takeRowsBody_spec (count : Nat) (values : List (Checked item)) :
    ((takeRowsBody item).run
      (Environment.empty.cons (.pair (.nat count) (sequence values)))).value =
      sequence (values.take count) := by
  simp only [takeRowsBody, call_value, toFunction_meaning, second_value, natFold_value,
    first_value, ref_value, Environment.cons, Checked.parts_pair,
    Checked.asNat_nat, pair_value, literal_value]
  erw [prefix_loop]
  simp only [Checked.parts_pair, List.append_nil, reverseBody_spec, List.reverse_reverse]

def takeRows (item : Ty) : PureFunction (.product .nat (.list item)) (.list item) :=
  (takeRowsBody item).toFunction

theorem takeRows_spec (count : Nat) (values : List (Checked item)) :
    (takeRows item).meaning (.pair (.nat count) (sequence values)) =
      sequence (values.take count) :=
  takeRowsBody_spec count values

theorem takeRows_zero (values : List (Checked item)) :
    (takeRows item).meaning (.pair (.nat 0) (sequence values)) = sequence [] := by
  rw [takeRows_spec]
  rfl

theorem takeRows_oversized (count : Nat) (values : List (Checked item))
    (covers : values.length ≤ count) :
    (takeRows item).meaning (.pair (.nat count) (sequence values)) = sequence values := by
  rw [takeRows_spec, List.take_of_length_le covers]

/-- Decoded output has precisely the original prefix order. -/
theorem takeRows_order (count : Nat) (values : List (Checked item)) :
    sequenceValues ((takeRows item).meaning (.pair (.nat count) (sequence values))) =
      values.take count := by
  rw [takeRows_spec, sequenceValues_sequence]

private theorem nat_eta (value : Checked .nat) : Checked.nat value.asNat = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

private theorem pair_eta (value : Checked (.product a b)) :
    Checked.pair value.parts.1 value.parts.2 = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

theorem takeRows_checked (input : Checked (.product .nat (.list item))) :
    (takeRows item).meaning input =
      sequence ((sequenceValues input.parts.2).take input.parts.1.asNat) := by
  simpa only [sequence_sequenceValues, nat_eta, pair_eta] using
    takeRows_spec input.parts.1.asNat (sequenceValues input.parts.2)

/-- Exact logical CEK costs, projected from the same shared run as the value;
    these are not measurements of host allocations or elapsed time. -/
theorem reverseRows_steps_exact (input : Checked (.list item)) :
    (reverseRows item).steps input =
      ((reverseBody item).run (Environment.empty.cons input)).steps := rfl

theorem reverseRows_cells_exact (input : Checked (.list item)) :
    (reverseRows item).cells input =
      ((reverseBody item).run (Environment.empty.cons input)).cells := rfl

theorem takeRows_steps_exact (input : Checked (.product .nat (.list item))) :
    (takeRows item).steps input =
      ((takeRowsBody item).run (Environment.empty.cons input)).steps := rfl

theorem takeRows_cells_exact (input : Checked (.product .nat (.list item))) :
    (takeRows item).cells input =
      ((takeRowsBody item).run (Environment.empty.cons input)).cells := rfl

theorem reverseRows_executes (input : Checked (.list item)) (world : World [] .unit) :
    evaluate ((reverseRows item).steps input + extraSteps)
      ((reverseRows item).cells input + extraCells)
      (reverseRows item).code (Environment.empty.cons input) world =
      .success (sequence (sequenceValues input).reverse) world extraSteps extraCells := by
  rw [← reverseRows_checked]
  exact ((reverseRows item).correct input world).execute

theorem takeRows_executes (input : Checked (.product .nat (.list item)))
    (world : World [] .unit) :
    evaluate ((takeRows item).steps input + extraSteps)
      ((takeRows item).cells input + extraCells)
      (takeRows item).code (Environment.empty.cons input) world =
      .success (sequence ((sequenceValues input.parts.2).take input.parts.1.asNat))
        world extraSteps extraCells := by
  rw [← takeRows_checked]
  exact ((takeRows item).correct input world).execute

def reverseDefinition (item : Ty) : Module.Definition
    (PureFunction (.list item) (.list item)) :=
  ⟨⟨"sequence.reverse", 1⟩, reverseRows item⟩

def reverseSpecification (item : Ty) : Module.Specification
    (PureFunction (.list item) (.list item)) :=
  ⟨⟨"sequence.reverse-list", 1⟩, fun function => ∀ input,
    function.meaning input = sequence (sequenceValues input).reverse⟩

theorem reverseCertificate (item : Ty) :
    Module.Certificate True (reverseSpecification item) (reverseDefinition item) :=
  ⟨fun _ => reverseRows_checked⟩

def reverseClient (item : Ty) := Module.importDefinition
  (reverseDefinition item) (reverseSpecification item) (reverseCertificate item) True.intro

theorem reverseClient_spec (input : Checked (.list item)) :
    (reverseClient item).val.meaning input = sequence (sequenceValues input).reverse :=
  (reverseClient item).property.2 input

theorem reverseClient_executes (input : Checked (.list item)) (world : World [] .unit) :
    evaluate ((reverseClient item).val.steps input + extraSteps)
      ((reverseClient item).val.cells input + extraCells)
      (reverseClient item).val.code (Environment.empty.cons input) world =
      .success (sequence (sequenceValues input).reverse) world extraSteps extraCells := by
  rw [← reverseClient_spec]
  exact ((reverseClient item).val.correct input world).execute

def takeRowsDefinition (item : Ty) : Module.Definition
    (PureFunction (.product .nat (.list item)) (.list item)) :=
  ⟨⟨"sequence.take", 1⟩, takeRows item⟩

def takeRowsSpecification (item : Ty) : Module.Specification
    (PureFunction (.product .nat (.list item)) (.list item)) :=
  ⟨⟨"sequence.take-list", 1⟩, fun function => ∀ input,
    function.meaning input =
      sequence ((sequenceValues input.parts.2).take input.parts.1.asNat)⟩

theorem takeRowsCertificate (item : Ty) :
    Module.Certificate True (takeRowsSpecification item) (takeRowsDefinition item) :=
  ⟨fun _ => takeRows_checked⟩

def takeRowsClient (item : Ty) := Module.importDefinition
  (takeRowsDefinition item) (takeRowsSpecification item) (takeRowsCertificate item) True.intro

theorem takeRowsClient_spec (input : Checked (.product .nat (.list item))) :
    (takeRowsClient item).val.meaning input =
      sequence ((sequenceValues input.parts.2).take input.parts.1.asNat) :=
  (takeRowsClient item).property.2 input

theorem takeRowsClient_executes (input : Checked (.product .nat (.list item)))
    (world : World [] .unit) :
    evaluate ((takeRowsClient item).val.steps input + extraSteps)
      ((takeRowsClient item).val.cells input + extraCells)
      (takeRowsClient item).val.code (Environment.empty.cons input) world =
      .success (sequence ((sequenceValues input.parts.2).take input.parts.1.asNat))
        world extraSteps extraCells := by
  rw [← takeRowsClient_spec]
  exact ((takeRowsClient item).val.correct input world).execute

end Ral.Library.Traversal
