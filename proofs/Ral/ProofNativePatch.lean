namespace Ral.ProofNative.Source.BytePatch

/- A closed fragment for a read/patch/write pipeline. The AST supplies the
limits, operands, guard and exits. Library calls use the separately pinned
Cursor specification. This is a denotation of this fragment, not a second
verdict about arbitrary Core or the host implementation. -/

inductive Operand where
  | next | literal (n : Nat)
  deriving DecidableEq

structure Plan where
  inputLimit : Nat
  slots : Nat
  initial : Operand
  index : Operand
  item : Operand
  remaining : Nat
  size : Nat
  badExit : Nat
  outputLimit : Nat
  outputIndex : Nat
  exitCode : Nat
  deriving DecidableEq

private def operand : Tree → Option Operand
  | .call "Cursor.read" _ [] [.name "cursor"] => some .next
  | .atom "Int" s => s.toNat?.map Operand.literal
  | _ => none

private def target : Tree → Bool
  | .borrow true (.field (.name "out") "data") => true
  | _ => false

private def operands (body : Tree) : Option (Operand × Operand × Operand) := do
  let .block [.discard a,.ret b] := body | none
  let .call "append_to" _ ["Int"] [dst,x] := a | none
  let .call "set_at" _ ["Int"] [dst',i,y] := b | none
  guard (target dst && target dst')
  return (← operand x,← operand i,← operand y)

private def literal : Tree → Option Nat
  | .atom "Int" s => s.toNat?
  | _ => none

private def guards (t : Tree) : Option (Nat × Nat × Nat) := do
  let .cond (.operator "||" [first,second]) (.block [.ret code]) (.block []) := t | none
  let .operator "!=" [.call "Cursor.remaining" _ [] [.borrow false (.name "cursor")],r] := first | none
  let .operator "!=" [.name "size",s] := second | none
  return (← literal r,← literal s,← literal code)

/-- Consume both complete bodies, including all effects after the write.
No unknown statement, hidden argument, alternate branch or trailing effect
can disappear during projection. Source line metadata is immaterial. -/
def project (units : List UnitSource) : Option Plan := do
  let [lib,app] := units | none
  guard (lib.owner == "Cursor" && app.owner == "ProofNative" && app.imports == ["stdlib/cursor.ral"])
  let [patch,entry] := app.functions | none
  guard (patch.name == "patch" && patch.result == "Int" && entry.name == "main" && entry.isPublic &&
    entry.params.isEmpty && entry.result == "Int" && patch.params ==
      [⟨"cursor","Cursor.Cursor","exclusive"⟩,⟨"out","ProofNative.Output","exclusive"⟩])
  let (x,i,y) ← operands patch.body
  let .block [a,b,c,d,e,f,g,.ret code] := entry.body | none
  let .decl "cursor" "Cursor.Cursor" (.call "Cursor.new" _ [] [.call "read" _ [] [limit]]) := a | none
  let .decl "out" "ProofNative.Output" (.construct "ProofNative.Output" ["data"] [seq]) := b | none
  let .call "seq" _ ["Int"] [cap] := seq | none
  let .decl "size" "Int" (.call "patch" _ [] [.borrow true (.name "cursor"),.borrow true (.name "out")]) := c | none
  let (r,s,bad) ← guards d
  let .decl "result" "Bytes" (.call "bytes" _ [] [n]) := e | none
  let .discard (.call "push_to" _ [] [.borrow true (.name "result"),atExpr]) := f | none
  let .call "at" _ [] [.field (.name "out") "data",j] := atExpr | none
  let .discard (.call "write" _ [] [.borrow false (.name "result")]) := g | none
  return ⟨← literal limit,← literal cap,x,i,y,r,s,bad,← literal n,← literal j,← literal code⟩

structure Answer where
  result : Except String Nat
  stdout : List Nat
  consumed : Nat
  stores : Nat
  attempts : Nat

private def fail (msg : String) (pos attempts : Nat) (stores := 0) : Answer :=
  ⟨.error msg,[],pos,stores,attempts⟩

private def oom (pos attempts : Nat) (stores := 0) : Answer :=
  fail "resource: allocation failed" pos attempts stores

private def short (pos attempts : Nat) : Answer := fail "source: byte cursor exhausted" pos attempts

private def evalOperand (op : Operand) (s : Cursor.State) (attempts : Nat)
    (next : Nat → Cursor.State → Answer) : Answer :=
  match op with
  | .literal v => next v s
  | .next =>
    let r := Cursor.read s
    match r.value with
    | .error _ => short r.state.position attempts
    | .ok v => next v r.state

private def finish (p : Plan) (s : Cursor.State) (xs : List Nat) (size : Nat)
    (attempts : Nat) (deny : Option Nat) : Answer :=
  match Cursor.remaining s with
  | .error _ => fail "source: invalid byte cursor" s.position attempts 1
  | .ok remaining =>
    if remaining != p.remaining || size != p.size then ⟨.ok p.badExit,[],s.position,1,attempts⟩
    else match Access.read xs (.ofNat p.outputIndex) with
      | .error msg => fail msg s.position attempts 1
      | .ok byte =>
        if byte > 255 then fail "bounds: byte outside 0..255" s.position attempts 1
        else if p.outputLimit = 0 then fail "resource: byte builder capacity exhausted" s.position attempts 1
        else if deny = some (attempts+1) then oom s.position (attempts+1) 1
        else ⟨.ok p.exitCode,[byte],s.position,1,attempts+1⟩

/-- In-memory input, sufficient ticks, working output. An overlong input
exceeds the cap in the first chunk, before the first reserve. -/
def run (p : Plan) (input : List Nat) (deny : Option Nat) : Answer :=
  if input.length > p.inputLimit then fail "resource: input too large" 0 0
  else if input ≠ [] ∧ deny = some 1 then oom 0 1
  else
    let n := if input.isEmpty then 0 else 1
    evalOperand p.initial (Cursor.new input) n fun x s =>
      if p.slots = 0 then fail "resource: sequence capacity exhausted" s.position n
      else if deny = some (n+1) then oom s.position (n+1)
      else evalOperand p.index s (n+1) fun i t =>
        evalOperand p.item t (n+1) fun y u =>
          match Access.write [x] (.ofNat i) y with
          | (.error msg,_) => fail msg u.position (n+1)
          | (.ok size,xs) => finish p u xs size (n+1) deny

/-- Independent input/output contract. In particular a missing third byte
wins over an out-of-range index, and a failed final reserve retains the store. -/
def spec (input : List Nat) (deny : Option Nat) : Answer :=
  match input with
  | [] => short 0 0
  | _::_::_::_::_ => fail "resource: input too large" 0 0
  | _::tail =>
    if deny = some 1 then oom 0 1
    else if deny = some 2 then oom 1 2
    else match tail with
      | [i,y] =>
        if i ≠ 0 then fail "bounds: index out of range" 3 2
        else if deny = some 3 then oom 3 3 1
        else ⟨.ok 0,[y],3,1,3⟩
      | _ => short (tail.length+1) 2

def expected : Plan := ⟨3,1,.next,.next,.next,0,1,2,1,0,0⟩

private theorem triple (x i y : Nat) (hy : y ≤ 255) (deny : Option Nat) :
    run expected [x,i,y] deny = spec [x,i,y] deny := by
  by_cases first : deny = some 1
  · simp [run,spec,expected,first]
  by_cases second : deny = some 2
  · simp [run,spec,expected,second,evalOperand,Cursor.new,Cursor.read]
  cases i with
  | zero =>
    simp [run,spec,expected,first,second,evalOperand,Cursor.new,Cursor.read,Access.write,
      finish,Cursor.remaining,Access.read,Nat.not_lt.mpr hy]
  | succ i =>
    have nonneg : ¬ (i : Int) + 1 < 0 := by omega
    simp [run,spec,expected,first,second,evalOperand,Cursor.new,Cursor.read,Access.write,nonneg]

theorem all_inputs (input : List UInt8) (deny : Option Nat) :
    run expected (input.map UInt8.toNat) deny = spec (input.map UInt8.toNat) deny := by
  match input with
  | [] => rfl
  | [x] | [x,_] =>
    simp [run,spec,expected,evalOperand,Cursor.new,Cursor.read]
  | [x,i,y] => exact triple _ _ _ (Nat.le_of_lt_succ (UInt8.toNat_lt y)) deny
  | _::_::_::_::_ =>
    simp [run,spec,expected]

theorem replacement (x y : UInt8) :
    run expected [x.toNat,0,y.toNat] none = ⟨.ok 0,[y.toNat],3,1,3⟩ := by
  exact (all_inputs [x,0,y] none).trans (by rfl)

theorem silent_failure (input : List UInt8) (deny : Option Nat) (msg : String)
    (h : (run expected (input.map UInt8.toNat) deny).result = .error msg) :
    (run expected (input.map UInt8.toNat) deny).stdout = [] := by
  rw [all_inputs] at h ⊢
  generalize input.map UInt8.toNat = xs at *
  unfold spec at *
  split at h <;> simp_all [short,oom,fail]
  repeat' first | split at h <;> simp_all | split <;> simp_all [short,oom,fail]

open Lean (Json toJson)

def checkRun (input : ByteArray) (deny : Option Nat) (obs : Json) : Except String Unit := do
  -- Any fourth byte already violates read(3); never copy a long suffix.
  let a := spec ((input.extract 0 (min 4 input.size)).data.toList.map UInt8.toNat) deny
  let (result,error) := match a.result with
    | .ok n => (toJson n,Json.null)
    | .error e => (Json.null,toJson e)
  for (field,want) in [("result",result),("error",error),("stdout",toJson a.stdout),
      ("loads",toJson (a.consumed + a.stores)),("stores",toJson a.stores),("growth_attempts",toJson a.attempts)] do
    unless (← obs.getObjVal? field) == want do throw s!"contract: byte-patch observation differs at {field}"

end Ral.ProofNative.Source.BytePatch
