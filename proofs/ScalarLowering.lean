import Std

/-!
A closed, typed Bool/i64/enum-ordinal core for the scalar lowering. `RustExpr` is an
operational model of emitted Rust expression forms, not of SQLite.
The source/target ASTs and evaluators are distinct. Nominal enum typing,
exhaustiveness, and valid encoded input domains are enforced by the source
checker/structural validator and trusted runtime, not inferred from Lean's
ordinal representation. Rust syntax/stdlib, printing/reification, rustc,
Z3 and adapters remain separate premises.
-/
namespace ScalarLowering

inductive Scalar where
  | int (value : Int)
  | bool (value : Bool)
  deriving DecidableEq, Repr

inductive Op where
  | add | sub | mul | lt | le | gt | ge | eq | ne | and | or
  deriving DecidableEq, Repr

inductive SourceExpr where
  | int (value : Int)
  | bool (value : Bool)
  | slot (index : Nat) (boolean : Bool)
  | neg (inner : SourceExpr)
  | not (inner : SourceExpr)
  | binary (op : Op) (left right : SourceExpr)
  | ite (condition yes no : SourceExpr)
  | call (index : Nat) (args : List SourceExpr)
  | enumCase (ordinal : Nat)
  | enumMatch (size : Nat) (scrutinee : SourceExpr) (arms : List (Nat × SourceExpr))
  | contract (pre : List (String × SourceExpr)) (body : SourceExpr)
      (post : List (String × SourceExpr))
  deriving Repr

-- Distinct syntax for the admitted Rust forms; `arith` corresponds to
-- std::ops::{Add,Sub,Mul}, `neg` to std::ops::Neg, `slot true` to != 0.
inductive RustExpr where
  | int (value : Int)
  | bool (value : Bool)
  | slot (index : Nat) (boolean : Bool)
  | neg (inner : RustExpr)
  | not (inner : RustExpr)
  | arithmetic (op : Op) (left right : RustExpr)
  | comparison (op : Op) (left right : RustExpr)
  | shortCircuit (op : Op) (left right : RustExpr)
  | ite (condition yes no : RustExpr)
  | call (index : Nat) (args : List RustExpr)
  | contract (pre : List (String × RustExpr)) (body : RustExpr)
      (post : List (String × RustExpr))
  | enumCase (ordinal : Nat)
  | enumMatch (size : Nat) (scrutinee : RustExpr) (arms : List (Nat × RustExpr))
  deriving Repr

-- These are model observations, not a claim that a native Rust panic or SQL
-- error has this shape. Invalid domains are rejected at ingress/checking.
inductive Failure where
  | evaluation       -- malformed scalar type/operator
  | arithmetic       -- checked i64 overflow
  | invalidSlot | invalidEnum | invalidCall | fuel
  | require (name : String) | ensure (name : String)
  | guard (name : String) | invalidField
  deriving DecidableEq, Repr

private def i64 (n : Int) : Except Failure Int :=
  if -(2 ^ 63) ≤ n ∧ n ≤ 2 ^ 63 - 1 then .ok n else .error .arithmetic

private def sourceOp (op : Op) (left right : Scalar) : Except Failure Scalar :=
  match op, left, right with
  | .add, .int a, .int b => .int <$> i64 (a + b)
  | .sub, .int a, .int b => .int <$> i64 (a - b)
  | .mul, .int a, .int b => .int <$> i64 (a * b)
  | .lt, .int a, .int b => .ok (.bool (a < b))
  | .le, .int a, .int b => .ok (.bool (a ≤ b))
  | .gt, .int a, .int b => .ok (.bool (a > b))
  | .ge, .int a, .int b => .ok (.bool (a ≥ b))
  | .eq, a, b => .ok (.bool (a == b))
  | .ne, a, b => .ok (.bool (a != b))
  | .and, .bool a, .bool b => .ok (.bool (a && b))
  | .or, .bool a, .bool b => .ok (.bool (a || b))
  | _, _, _ => .error .evaluation

private def rustOp (op : Op) (left right : Scalar) : Except Failure Scalar :=
  match op, left, right with
  | .add, .int a, .int b => .int <$> i64 (a + b)
  | .sub, .int a, .int b => .int <$> i64 (a - b)
  | .mul, .int a, .int b => .int <$> i64 (a * b)
  | .lt, .int a, .int b => .ok (.bool (a < b))
  | .le, .int a, .int b => .ok (.bool (a ≤ b))
  | .gt, .int a, .int b => .ok (.bool (a > b))
  | .ge, .int a, .int b => .ok (.bool (a ≥ b))
  | .eq, a, b => .ok (.bool (a == b))
  | .ne, a, b => .ok (.bool (a != b))
  | .and, .bool a, .bool b => .ok (.bool (a && b))
  | .or, .bool a, .bool b => .ok (.bool (a || b))
  | _, _, _ => .error .evaluation

private theorem op_preservation (op : Op) (a b : Scalar) :
    sourceOp op a b = rustOp op a b := by
  cases op <;> cases a <;> cases b <;> rfl

private def readSlot (env : List Int) (index : Nat) (boolean : Bool) : Except Failure Scalar := do
  let some n := env[index]? | .error .invalidSlot
  if boolean then .ok (.bool (n != 0)) else .ok (.int n)

-- Enum ordinals use the native closed-enum i64 encoding. An invalid ordinal
-- fails rather than selecting an arbitrary arm.
private def selectArm {α : Type} (size : Nat) (ordinal : Int)
    (arms : List (Nat × α)) : Except Failure α :=
  if ordinal < 0 ∨ ordinal ≥ size then .error .invalidEnum
  else match arms.find? (fun arm => (arm.1 : Int) == ordinal) with
    | some arm => .ok arm.2
    | none => .error .invalidEnum

private theorem selectArm_map {α β : Type} (f : α → β)
    (size : Nat) (ordinal : Int) (arms : List (Nat × α)) :
    selectArm size ordinal (arms.map (fun (n, e) => (n, f e))) =
      (selectArm size ordinal arms).map f := by
  by_cases h : ordinal < 0 ∨ ordinal ≥ size
  · simp [selectArm, h, Except.map]
  · cases found : arms.find? (fun arm => (arm.1 : Int) == ordinal) <;>
      simp [selectArm, h, found, Except.map, Function.comp_def]

private theorem except_map_bind {α β γ : Type} (value : Except Failure α)
    (f : α → β) (g : β → Except Failure γ) :
    (do let result ← value.map f; g result) =
      (do let input ← value; g (f input)) := by
  cases value <;> rfl

private def checkOrdered {α : Type} (eval : α → Except Failure Scalar)
    (failure : String → Failure) : List (String × α) → Except Failure Unit
  | [] => .ok ()
  | (name, expr) :: rest => do
      match ← eval expr with
      | .bool true => checkOrdered eval failure rest
      | .bool false => .error (failure name)
      | _ => .error .evaluation

-- Each node consumes one unit of fuel; acyclicity supplies a sufficient
-- finite bound for admitted closed call graphs. The theorem covers every fuel.
def sourceEval (functions : List (Nat × SourceExpr)) : Nat → SourceExpr → List Int → Except Failure Scalar
  | 0, _, _ => .error .fuel
  | fuel + 1, .int n, _ => .ok (.int n)
  | fuel + 1, .bool b, _ => .ok (.bool b)
  | fuel + 1, .slot index boolean, env => readSlot env index boolean
  | fuel + 1, .neg inner, env => do
      let .int n ← sourceEval functions fuel inner env | .error .evaluation
      .int <$> i64 (-n)
  | fuel + 1, .not inner, env => do
      let .bool b ← sourceEval functions fuel inner env | .error .evaluation
      .ok (.bool (!b))
  | fuel + 1, .binary op left right, env => do
      let a ← sourceEval functions fuel left env
      match op, a with
      | .and, .bool false => .ok (.bool false)
      | .or, .bool true => .ok (.bool true)
      | _, _ => do
          let b ← sourceEval functions fuel right env
          sourceOp op a b
  | fuel + 1, .ite condition yes no, env => do
      let .bool choose ← sourceEval functions fuel condition env | .error .evaluation
      if choose then sourceEval functions fuel yes env else sourceEval functions fuel no env
  | fuel + 1, .enumCase ordinal, _ => .ok (.int ordinal)
  | fuel + 1, .enumMatch size scrutinee arms, env => do
      let .int ordinal ← sourceEval functions fuel scrutinee env | .error .evaluation
      let branch ← selectArm size ordinal arms
      sourceEval functions fuel branch env
  | fuel + 1, .call index args, env => do
      let values ← args.mapM (fun e => sourceEval functions fuel e env)
      let some (arity, body) := functions[index]? | .error .invalidCall
      if values.length != arity then .error .invalidCall
      else sourceEval functions fuel body (values.map fun
        | .int n => n
        | .bool b => if b then 1 else 0)
  | fuel + 1, .contract pre body post, env => do
      checkOrdered (fun e => sourceEval functions fuel e env) .require pre
      let value ← sourceEval functions fuel body env
      let result := match value with
        | .int n => n
        | .bool b => if b then 1 else 0
      checkOrdered (fun e => sourceEval functions fuel e (env ++ [result])) .ensure post
      .ok value

def rustEval (functions : List (Nat × RustExpr)) : Nat → RustExpr → List Int → Except Failure Scalar
  | 0, _, _ => .error .fuel
  | fuel + 1, .int n, _ => .ok (.int n)
  | fuel + 1, .bool b, _ => .ok (.bool b)
  | fuel + 1, .slot index boolean, env => readSlot env index boolean
  | fuel + 1, .neg inner, env => do
      let .int n ← rustEval functions fuel inner env | .error .evaluation
      .int <$> i64 (-n)
  | fuel + 1, .not inner, env => do
      let .bool b ← rustEval functions fuel inner env | .error .evaluation
      .ok (.bool (!b))
  | fuel + 1, .arithmetic op left right, env => do
      let a ← rustEval functions fuel left env
      let b ← rustEval functions fuel right env
      rustOp op a b
  | fuel + 1, .comparison op left right, env => do
      let a ← rustEval functions fuel left env
      let b ← rustEval functions fuel right env
      rustOp op a b
  | fuel + 1, .shortCircuit op left right, env => do
      let a ← rustEval functions fuel left env
      match op, a with
      | .and, .bool false => .ok (.bool false)
      | .or, .bool true => .ok (.bool true)
      | _, _ => do
          let b ← rustEval functions fuel right env
          rustOp op a b
  | fuel + 1, .ite condition yes no, env => do
      let .bool choose ← rustEval functions fuel condition env | .error .evaluation
      if choose then rustEval functions fuel yes env else rustEval functions fuel no env
  | fuel + 1, .enumCase ordinal, _ => .ok (.int ordinal)
  | fuel + 1, .enumMatch size scrutinee arms, env => do
      let .int ordinal ← rustEval functions fuel scrutinee env | .error .evaluation
      let branch ← selectArm size ordinal arms
      rustEval functions fuel branch env
  | fuel + 1, .call index args, env => do
      let values ← args.mapM (fun e => rustEval functions fuel e env)
      let some (arity, body) := functions[index]? | .error .invalidCall
      if values.length != arity then .error .invalidCall
      else rustEval functions fuel body (values.map fun
        | .int n => n
        | .bool b => if b then 1 else 0)
  | fuel + 1, .contract pre body post, env => do
      checkOrdered (fun e => rustEval functions fuel e env) .require pre
      let value ← rustEval functions fuel body env
      let result := match value with
        | .int n => n
        | .bool b => if b then 1 else 0
      checkOrdered (fun e => rustEval functions fuel e (env ++ [result])) .ensure post
      .ok value

def lower : SourceExpr → RustExpr
  | .int n => .int n
  | .bool b => .bool b
  | .slot i b => .slot i b
  | .neg inner => .neg (lower inner)
  | .not inner => .not (lower inner)
  | .binary op left right =>
      match op with
      | .add | .sub | .mul => .arithmetic op (lower left) (lower right)
      | .and | .or => .shortCircuit op (lower left) (lower right)
      | _ => .comparison op (lower left) (lower right)
  | .ite condition yes no => .ite (lower condition) (lower yes) (lower no)
  | .call index args => .call index (args.map lower)
  | .contract pre body post =>
      .contract (pre.map fun arm => (arm.1, lower arm.2)) (lower body)
        (post.map fun arm => (arm.1, lower arm.2))
  | .enumCase ordinal => .enumCase ordinal
  | .enumMatch size scrutinee arms =>
      .enumMatch size (lower scrutinee) (arms.map fun arm => (arm.1, lower arm.2))
termination_by e => sizeOf e
decreasing_by
  all_goals
    first
    | (solve | decreasing_tactic)
    | rename_i membership
      have h := List.sizeOf_lt_of_mem membership
      cases arm
      simp at h
      simp_wf
      omega

-- Checked intermediate overflow is rejected on both sides; native arithmetic
-- still relies on the verifier/Z3 to establish safety at every reachable node.
theorem expression_preservation (functions : List (Nat × SourceExpr))
    (fuel : Nat) (e : SourceExpr) (env : List Int) :
    sourceEval functions fuel e env =
      rustEval (functions.map fun (n, body) => (n, lower body)) fuel (lower e) env := by
  induction fuel generalizing e env with
  | zero => cases e <;> rfl
  | succ fuel ih =>
      have list_eq (xs : List SourceExpr) (callEnv : List Int) :
          xs.mapM (fun a => sourceEval functions fuel a callEnv) =
            (xs.map lower).mapM (fun a =>
              rustEval (functions.map fun (n, body) => (n, lower body)) fuel a callEnv) := by
        induction xs with
        | nil => rfl
        | cons a rest rec =>
            simp only [List.map_cons, List.mapM_cons]
            rw [ih, rec]
      have checks_eq (xs : List (String × SourceExpr)) (callEnv : List Int)
          (failure : String → Failure) :
          checkOrdered (fun a => sourceEval functions fuel a callEnv) failure xs =
            checkOrdered (fun a =>
              rustEval (functions.map fun (n, body) => (n, lower body)) fuel a callEnv)
                failure (xs.map fun (name, a) => (name, lower a)) := by
        induction xs with
        | nil => rfl
        | cons pair rest rec =>
            obtain ⟨name, a⟩ := pair
            simp only [List.map_cons, checkOrdered]
            rw [ih, rec]
      cases e with
      | int n => simp only [sourceEval, rustEval, lower]
      | bool b => simp only [sourceEval, rustEval, lower]
      | slot i b => simp only [sourceEval, rustEval, lower]
      | neg inner => simp only [sourceEval, rustEval, lower, ih]
      | not inner => simp only [sourceEval, rustEval, lower, ih]
      | binary op left right =>
          cases op <;> simp only [sourceEval, lower, rustEval, ih, op_preservation]
      | ite condition yes no =>
          simp only [sourceEval, lower, rustEval, ih]
      | call index args =>
          simp only [sourceEval, rustEval, lower, List.getElem?_map]
          rw [list_eq args env]
          cases h : functions[index]? with
          | none => simp [h]
          | some pair =>
              obtain ⟨arity, body⟩ := pair
              simp [h, ih]
      | contract pre body post =>
          simp only [sourceEval, rustEval, lower]
          simp only [checks_eq]
          simp only [ih]
      | enumCase ordinal => simp only [sourceEval, rustEval, lower]
      | enumMatch size scrutinee arms =>
          simp [sourceEval, rustEval, lower, ih, selectArm_map,
            except_map_bind, Function.comp_def]
-- Equality of Except results preserves the *first* named failure, not just
-- the successful return value or an undifferentiated absence of a value.
theorem expression_failure_preservation (functions : List (Nat × SourceExpr))
    (fuel : Nat) (e : SourceExpr) (env : List Int) (reason : Failure) :
    (sourceEval functions fuel e env = .error reason) ↔
      (rustEval (functions.map fun (n, body) => (n, lower body)) fuel
        (lower e) env = .error reason) := by
  rw [expression_preservation]



-- Runtime callbacks receive valid old rows/arguments in declaration order.
-- Guards are checked before any write. An evaluated false guard has its name;
-- a failed arithmetic intermediate is distinct from guard rejection.
def sourceGuards (functions : List (Nat × SourceExpr)) (fuel : Nat)
    (guards : List (String × SourceExpr)) (env : List Int) : Except Failure Unit :=
  checkOrdered (fun e => sourceEval functions fuel e env) .guard guards

def targetGuards (functions : List (Nat × RustExpr)) (fuel : Nat)
    (guards : List (String × RustExpr)) (env : List Int) : Except Failure Unit :=
  checkOrdered (fun e => rustEval functions fuel e env) .guard guards

private def scalarSlot : Scalar → Int
  | .int n => n
  | .bool b => if b then 1 else 0

-- Every update reads the same old row and arguments; out is written only after
-- all `next_i` have been computed. `none` copies the unchanged old field.
def sourceFields (functions : List (Nat × SourceExpr)) (fuel : Nat) :
    List (Option SourceExpr) → List Int → List Int → Except Failure (List Int)
  | [], [], _ => .ok []
  | update :: updates, old :: olds, env => do
      let next ← match update with
        | none => .ok old
        | some e => scalarSlot <$> sourceEval functions fuel e env
      let tail ← sourceFields functions fuel updates olds env
      .ok (next :: tail)
  | _, _, _ => .error .invalidField

def targetFields (functions : List (Nat × RustExpr)) (fuel : Nat) :
    List (Option RustExpr) → List Int → List Int → Except Failure (List Int)
  | [], [], _ => .ok []
  | update :: updates, old :: olds, env => do
      let next ← match update with
        | none => .ok old
        | some e => scalarSlot <$> rustEval functions fuel e env
      let tail ← targetFields functions fuel updates olds env
      .ok (next :: tail)
  | _, _, _ => .error .invalidField

private theorem guards_preservation (functions : List (Nat × SourceExpr))
    (fuel : Nat) (guards : List (String × SourceExpr)) (env : List Int) :
    sourceGuards functions fuel guards env =
      targetGuards (functions.map fun (n, body) => (n, lower body)) fuel
        (guards.map fun (name, e) => (name, lower e)) env := by
  simp only [sourceGuards, targetGuards]
  induction guards with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨name, e⟩ := item
      simp only [List.map_cons, checkOrdered]
      rw [expression_preservation, ih]

private theorem fields_preservation (functions : List (Nat × SourceExpr))
    (fuel : Nat) (updates : List (Option SourceExpr)) (old env : List Int) :
    sourceFields functions fuel updates old env =
      targetFields (functions.map fun (n, body) => (n, lower body)) fuel
        (updates.map fun e => e.map lower) old env := by
  induction updates generalizing old with
  | nil => cases old <;> rfl
  | cons update rest ih =>
      cases old with
      | nil => cases update <;> rfl
      | cons value values =>
          cases update with
          | none => simp [sourceFields, targetFields, ih]
          | some e => simp [sourceFields, targetFields, expression_preservation, ih]

def sourceAction (functions : List (Nat × SourceExpr)) (fuel : Nat)
    (guards : List (String × SourceExpr))
    (updates : List (Option SourceExpr)) (old args : List Int) : Except Failure (List Int) := do
  let env := old ++ args
  sourceGuards functions fuel guards env
  sourceFields functions fuel updates old env

def targetAction (functions : List (Nat × RustExpr)) (fuel : Nat)
    (guards : List (String × RustExpr))
    (updates : List (Option RustExpr)) (old args : List Int) : Except Failure (List Int) := do
  let env := old ++ args
  targetGuards functions fuel guards env
  targetFields functions fuel updates old env

theorem action_preservation (functions : List (Nat × SourceExpr)) (fuel : Nat)
    (guards : List (String × SourceExpr))
    (updates : List (Option SourceExpr)) (old args : List Int) :
    sourceAction functions fuel guards updates old args =
      targetAction (functions.map fun (n, body) => (n, lower body)) fuel
        (guards.map fun (name, e) => (name, lower e))
        (updates.map fun e => e.map lower) old args := by
  simp only [sourceAction, targetAction, guards_preservation, fields_preservation]
theorem action_failure_preservation (functions : List (Nat × SourceExpr))
    (fuel : Nat) (guards : List (String × SourceExpr))
    (updates : List (Option SourceExpr)) (old args : List Int) (reason : Failure) :
    (sourceAction functions fuel guards updates old args = .error reason) ↔
      (targetAction (functions.map fun (n, body) => (n, lower body)) fuel
        (guards.map fun (name, e) => (name, lower e))
        (updates.map fun e => e.map lower) old args = .error reason) := by
  rw [action_preservation]


-- Native `validate_row` is an explicit predicate premise. Its implementation,
-- parser/typechecker correspondence and Rust/SQLite refinement remain trusted.
def checkedSourceAction (valid : List Int → Bool) (functions : List (Nat × SourceExpr))
    (fuel : Nat) (guards : List (String × SourceExpr))
    (updates : List (Option SourceExpr)) (old args : List Int) : Except Failure (List Int) :=
  match sourceAction functions fuel guards updates old args with
  | .error reason => .error reason
  | .ok next => if valid next then .ok next else .error .invalidField

def checkedTargetAction (valid : List Int → Bool) (functions : List (Nat × RustExpr))
    (fuel : Nat) (guards : List (String × RustExpr))
    (updates : List (Option RustExpr)) (old args : List Int) : Except Failure (List Int) :=
  match targetAction functions fuel guards updates old args with
  | .error reason => .error reason
  | .ok next => if valid next then .ok next else .error .invalidField

theorem checked_action_preservation (valid : List Int → Bool)
    (functions : List (Nat × SourceExpr)) (fuel : Nat)
    (guards : List (String × SourceExpr)) (updates : List (Option SourceExpr))
    (old args : List Int) :
    checkedSourceAction valid functions fuel guards updates old args =
      checkedTargetAction valid (functions.map fun (n, body) => (n, lower body)) fuel
        (guards.map fun (name, e) => (name, lower e))
        (updates.map fun e => e.map lower) old args := by
  simp only [checkedSourceAction, checkedTargetAction, action_preservation]
theorem checked_action_failure_preservation (valid : List Int → Bool)
    (functions : List (Nat × SourceExpr)) (fuel : Nat)
    (guards : List (String × SourceExpr)) (updates : List (Option SourceExpr))
    (old args : List Int) (reason : Failure) :
    (checkedSourceAction valid functions fuel guards updates old args = .error reason) ↔
      (checkedTargetAction valid (functions.map fun (n, body) => (n, lower body)) fuel
        (guards.map fun (name, e) => (name, lower e))
        (updates.map fun e => e.map lower) old args = .error reason) := by
  rw [checked_action_preservation]


#print axioms expression_preservation
#print axioms expression_failure_preservation
#print axioms action_failure_preservation
#print axioms action_preservation
#print axioms checked_action_preservation
#print axioms checked_action_failure_preservation
end ScalarLowering
