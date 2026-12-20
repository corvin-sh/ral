-- Concatenated after ProofNative and ProofNativeMemory by the local verifier.
namespace Ral.ProofNative.Bridge

/-- Compare the two independently defined models at the primitive boundary,
after operand effects. The allocator can fail only when growth is necessary.
`allocations` counts requests, not reallocations. -/
def enter (s : Memory.Store) (aux : Aux) (loan : Nat) (allocationFails : Bool) : World :=
  ⟨s.logical, { aux with allocationAllowed := !(allocationFails && decide (s.logical.length + 1 > s.physicalCapacity)) },
    s.frame, loan⟩

def message (form : Form) : Error → String
  | .tick => "resource: step budget exhausted"
  | .allocation => "resource: allocation failed"
  | .capacity => if form == .push then "resource: byte builder capacity exhausted" else "resource: sequence capacity exhausted"
  | .bytes => "bounds: byte outside 0..255"
  | .negativeIndex => "bounds: negative index"
  | .bounds => "bounds: index out of range"
  | .indexEffect => "index operand failed"
  | .itemEffect => "item operand failed"

def result (form : Form) : Except Error Int → Except String Int
  | .error e => .error (message form e)
  | .ok n => .ok n

def request (form : Form) (i x : Int) : Memory.Request :=
  { op := match form with | .append => .append | .set => .set | .push => .push
    index := i, value := x }

def primitive (form : Form) (limits : Limits) (w : World) (i x : Int) : Outcome Int :=
  match form with
  | .append => appendPrimitive limits w x
  | .push => pushPrimitive limits w x
  | .set => setPrimitive limits w i x

/-- Both sides agree on first error or returned length, initialized contents
and the disjoint frame. The schedule side also retains the exclusive token
and charges exactly one tick, including resource failures. Physical capacity
itself is not an observable of the schedule. -/
theorem primitive_agreement (form : Form) (s : Memory.Store) (aux : Aux) (loan : Nat)
    (allocationFails : Bool) (i x : Int) :
    let out := primitive form ⟨s.limit, Memory.budget, s.itemBytes⟩ (enter s aux loan allocationFails) i x
    let mem := Memory.resourceTransition s (request form i x) (aux.fuel != 0) allocationFails
    result form out.value = mem.1 ∧ out.world.target = mem.2.logical ∧ out.world.frame = mem.2.frame ∧
      out.world.loan = loan ∧ out.world.aux.ticks = aux.ticks + 1 := by
  have hp (v : Int × List Int) : (pure v : Except String (Int × List Int)) = .ok v := rfl
  cases form with
  | set =>
    by_cases hn : i < 0
    · by_cases ht : aux.fuel = 0 <;>
        simp [primitive, enter, setPrimitive, tick, bind, failure, success, result, message,
          Memory.resourceTransition, request, Memory.attempt, ht, hn]
    have hi : s.logical.length ≤ i.toNat ↔ (s.logical.length : Int) ≤ i := by omega
    by_cases ht : aux.fuel = 0 <;> by_cases hb : (s.logical.length : Int) ≤ i <;>
      simp [primitive, enter, setPrimitive, tick, bind, success, failure, result, message,
        Memory.resourceTransition, request, Memory.attempt, ht, hn, hi, hb, hp, Memory.located]
  | append =>
    by_cases ht : aux.fuel = 0 <;> by_cases hc : s.logical.length = s.limit <;>
      cases allocationFails <;> by_cases hg : s.logical.length + 1 > s.physicalCapacity <;>
      simp [primitive, enter, appendPrimitive, tick, bind, allocate, success, failure, result,
        message, Memory.resourceTransition, request, Memory.attempt, ht, hc, hg, hp, Memory.located]
  | push =>
    by_cases ht : aux.fuel = 0 <;> by_cases hx : x < 0 <;> by_cases hb : 255 < x <;>
      by_cases hc : s.logical.length = s.limit <;> cases allocationFails <;>
      by_cases hg : s.logical.length + 1 > s.physicalCapacity <;>
      simp [primitive, enter, pushPrimitive, tick, bind, allocate, success, failure, result,
        message, Memory.resourceTransition, request, Memory.attempt, ht, hx, hb, hc, hg, hp, Memory.located]

end Ral.ProofNative.Bridge
