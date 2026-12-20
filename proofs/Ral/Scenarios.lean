import Ral.Observe

set_option maxRecDepth 4096

namespace Ral

def initial : World [.nat] .nat := ⟨Environment.empty.cons (Checked.nat 3), []⟩

def runScenario (source : Raw) (steps : Nat := 10000) (cells : Nat := 10000) : Observation :=
  match runRaw [.nat] .nat source steps cells initial with
  | .error error => .rejected error
  | .ok execution => observe execution.outcome

def number (n : Nat) : Raw := .literal .nat (.nat n)
def add (x y : Raw) : Raw := .natFold x y (.successor (.variable 1))

def listNil : Value := .roll (.left .unit)
def listCons (head : Nat) (rest : Value) : Value := .roll (.right (.pair (.nat head) rest))
def listInput : Raw := .literal (.list .nat) (listCons 5 (listCons 8 listNil))
def listLength : Raw := .fold .nat listInput (.cases (.variable 0) (number 0) (.successor (.second (.variable 0))))
def listSum : Raw := .fold .nat listInput (.cases (.variable 0) (number 0) (add (.first (.variable 0)) (.second (.variable 0))))

def treeLeaf : Value := .roll (.left .unit)
def treeBranch (label : Nat) (lhs rhs : Value) : Value := .roll (.right (.pair (.nat label) (.pair lhs rhs)))
def treeInput : Raw := .literal (.tree .nat) (treeBranch 5 (treeBranch 7 treeLeaf treeLeaf) treeLeaf)
def treeSize : Raw := .fold .nat treeInput
  (.cases (.variable 0) (number 0)
    (.successor (add (.first (.second (.variable 0))) (.second (.second (.variable 0))))))

def failureProgram : Raw :=
  .bind (.put 0 (number 7)) (.bind (.emit (.get 0)) (.fail .nat 9))

theorem failure_keeps_effects :
    runScenario failureProgram = .failure 9 [.nat 7] [.nat 7] := by decide

theorem steps_keep_published_prefix :
    runScenario failureProgram 9 = .resource .steps [.nat 7] [.nat 7] := by decide

theorem cells_refuse_publication_before_effect :
    runScenario failureProgram 100 8 = .resource .cells [.nat 7] [] := by decide

theorem list_fold_result : runScenario listSum = .success .nat (.nat 13) [.nat 3] [] := by decide

theorem tree_fold_result : runScenario treeSize = .success .nat (.nat 2) [.nat 3] [] := by decide

theorem shadowed_substitution :
    runScenario (.bind (number 5) (.bind (number 7) (add (.variable 1) (.variable 0)))) =
      .success .nat (.nat 12) [.nat 3] [] := by decide

def scenarios : List (String × Raw × Nat × Nat × Observation) := [
  ("zero", number 0, 100, 100, .success .nat (.nat 0) [.nat 3] []),
  ("successor", .successor (number 9), 100, 100, .success .nat (.nat 10) [.nat 3] []),
  ("nat-fold-zero", add (number 0) (number 7), 100, 100, .success .nat (.nat 7) [.nat 3] []),
  ("nat-fold-positive", add (number 4) (number 7), 100, 100, .success .nat (.nat 11) [.nat 3] []),
  ("pair-projection", .first (.pair (number 4) (.literal .unit .unit)), 100, 100, .success .nat (.nat 4) [.nat 3] []),
  ("lazy-sum-case", .cases (.left .unit (number 5)) (.variable 0) (.fail .nat 99), 100, 100, .success .nat (.nat 5) [.nat 3] []),
  ("right-sum-case", .cases (.right .unit (number 6)) (.fail .nat 99) (.variable 0), 100, 100, .success .nat (.nat 6) [.nat 3] []),
  ("closed-function", .call .nat (.successor (.variable 0)) (number 4), 100, 100, .success .nat (.nat 5) [.nat 3] []),
  ("lexical-shadow", .bind (number 5) (.bind (number 7) (add (.variable 1) (.variable 0))), 200, 200, .success .nat (.nat 12) [.nat 3] []),
  ("generic-list-length", listLength, 1000, 1000, .success .nat (.nat 2) [.nat 3] []),
  ("generic-list-sum", listSum, 1000, 1000, .success .nat (.nat 13) [.nat 3] []),
  ("generic-binary-tree", treeSize, 1000, 1000, .success .nat (.nat 2) [.nat 3] []),
  ("unroll-recursive", .unroll (.roll (.constant .nat) (number 8)), 100, 100, .success .nat (.nat 8) [.nat 3] []),
  ("failure-effects", failureProgram, 100, 100, .failure 9 [.nat 7] [.nat 7]),
  ("step-prefix", failureProgram, 9, 100, .resource .steps [.nat 7] [.nat 7]),
  ("cell-prefix", failureProgram, 100, 8, .resource .cells [.nat 7] []),
  ("zero-steps", number 1, 0, 100, .resource .steps [.nat 3] []),
  ("zero-cells", number 1, 100, 0, .resource .cells [.nat 3] []),
  ("unbound", .variable 0, 100, 100, .rejected (.unboundVariable 0)),
  ("false-literal", .literal .nat .unit, 100, 100, .rejected (.invalidLiteral .nat)),
  ("wrong-successor", .successor (.literal .unit .unit), 100, 100, .rejected (.typeMismatch .nat .unit)),
  ("wrong-projection", .first (number 1), 100, 100, .rejected .expectedProduct),
  ("wrong-case", .cases (number 1) (number 2) (number 3), 100, 100, .rejected .expectedSum),
  ("wrong-fold", .fold .nat (number 1) (number 2), 100, 100, .rejected .expectedRecursive),
  ("wrong-algebra", .fold .nat listInput (.literal .unit .unit), 100, 100, .rejected (.typeMismatch .nat .unit)),
  ("captured-static-function", .bind (number 5) (.call .nat (.variable 1) (.variable 0)), 100, 100, .rejected (.unboundVariable 1)),
  ("unknown-store", .get 1, 100, 100, .rejected (.unknownAddress 1)),
  ("wrong-store-type", .put 0 (.literal .unit .unit), 100, 100, .rejected (.typeMismatch .nat .unit)),
  ("wrong-event-type", .emit (.literal .unit .unit), 100, 100, .rejected (.typeMismatch .nat .unit)),
  ("uninhabited-recursive-literal", .literal (.mu .recursive) (.roll .unit), 100, 100, .rejected (.invalidLiteral (.mu .recursive)))
]

end Ral

def main : IO Unit := do
  for (name, source, steps, cells, expected) in Ral.scenarios do
    let actual := Ral.runScenario source steps cells
    if actual != expected then
      throw (IO.userError s!"{name}: expected {reprStr expected}, got {reprStr actual}")
    IO.println s!"{name}: {reprStr actual}"
