namespace Ral.ProofNative

/-- The witness format for the compiler's ordered native mutation steps. -/
def valid (op : Nat) (steps : List Nat) : Bool :=
  match op with
  | 4 => steps == [1, 3, 4]
  | 5 => steps == [1, 2, 3, 5]
  | 6 => steps == [1, 3, 6]
  | _ => false

theorem valid_append : valid 4 [1, 3, 4] = true := by decide
theorem valid_set : valid 5 [1, 2, 3, 5] = true := by decide
theorem valid_push : valid 6 [1, 3, 6] = true := by decide

inductive Error where
  | indexEffect | itemEffect | tick | allocation | capacity | negativeIndex | bounds | bytes
  deriving DecidableEq, Repr

/-- Expression effects can change scratch, fuel, and tick accounting but cannot
write the target, its exclusive loan, or the disjoint frame. Their failure also
returns the state already reached. -/
structure Aux where
  scratch : Nat
  ticks : Nat
  fuel : Nat
  allocations : Nat
  allocationAllowed : Bool
  deriving DecidableEq, Repr

structure World where
  target : List Int
  aux : Aux
  frame : Nat
  loan : Nat
  deriving DecidableEq, Repr

structure Limits where
  capacity : Nat
  byteLimit : Nat
  itemBytes : Nat
  deriving DecidableEq, Repr

structure EffectResult (α : Type) where
  value : Except Error α
  aux : Aux

abbrev Effect (α : Type) := Aux → EffectResult α

structure Outcome (α : Type) where
  value : Except Error α
  world : World
  deriving Repr

private def success (world : World) (value : α) : Outcome α := ⟨.ok value, world⟩
private def failure (world : World) (err : Error) : Outcome α := ⟨.error err, world⟩

private def bind (first : Outcome α) (next : α → World → Outcome β) : Outcome β :=
  match first.value with
  | .error err => failure first.world err
  | .ok value => next value first.world

/-- The exclusive loan exists before evaluating either operand. `loan` is the
external ownership token; acquiring its local mutable reborrow does not change it. -/
private def borrow (world : World) : Outcome Unit := success world ()

private def eval (effect : Effect α) (world : World) : Outcome α :=
  let result := effect world.aux
  ⟨result.value, { world with aux := result.aux }⟩

/-- Native tick increments its counter even when the budget is exhausted. -/
private def tick (world : World) : Outcome Unit :=
  let counted := { world with aux := { world.aux with ticks := world.aux.ticks + 1 } }
  if world.aux.fuel == 0 then failure counted .tick
  else success { counted with aux := { counted.aux with fuel := world.aux.fuel - 1 } } ()

private def allocate (world : World) : Outcome Unit :=
  if world.aux.allocationAllowed then
    success { world with aux := { world.aux with
      allocations := world.aux.allocations + 1 } } ()
  else failure world .allocation

/-- Native append_to checks capacity before attempting allocation. Byte budget
is a constructor-time condition, not a per-element host check. -/
def appendPrimitive (limits : Limits) (world : World) (item : Int) : Outcome Int :=
  bind (tick world) fun _ afterTick =>
    if afterTick.target.length == limits.capacity then failure afterTick .capacity
    else bind (allocate afterTick) fun _ afterAllocation =>
      let updated := afterAllocation.target ++ [item]
      success { afterAllocation with target := updated } (Int.ofNat updated.length)

/-- Native set_at checks a signed index after ticking, then writes in place;
it does not allocate or check bytes. -/
def setPrimitive (_limits : Limits) (world : World) (index item : Int) : Outcome Int :=
  bind (tick world) fun _ afterTick =>
    if index < 0 then failure afterTick .negativeIndex
    else if index >= Int.ofNat afterTick.target.length then failure afterTick .bounds
    else
      success { afterTick with target := afterTick.target.set index.toNat item }
        (Int.ofNat afterTick.target.length)

/-- Native push_to converts signed i64 to u8 before capacity and allocation. -/
def pushPrimitive (limits : Limits) (world : World) (item : Int) : Outcome Int :=
  bind (tick world) fun _ afterTick =>
    if item < 0 || item > 255 then failure afterTick .bytes
    else if afterTick.target.length == limits.capacity then failure afterTick .capacity
    else bind (allocate afterTick) fun _ afterAllocation =>
      let updated := afterAllocation.target ++ [item]
      success { afterAllocation with target := updated } (Int.ofNat updated.length)

inductive Form where
  | append | set | push
  deriving DecidableEq, Repr

/-- Direct interpretation of the original nested source expression. Effects
are arbitrary functions on the disjoint mutable auxiliary state. -/
def source (limits : Limits) (form : Form) (index : Effect Int)
    (item : Effect Int) (world : World) : Outcome Int :=
  match form with
  | .append =>
      bind (borrow world) fun _ borrowed =>
        bind (eval item borrowed) fun value reached => appendPrimitive limits reached value
  | .set =>
      bind (borrow world) fun _ borrowed =>
        bind (eval index borrowed) fun position afterIndex =>
          bind (eval item afterIndex) fun value reached =>
            setPrimitive limits reached position value
  | .push =>
      bind (borrow world) fun _ borrowed =>
        bind (eval item borrowed) fun value reached => pushPrimitive limits reached value

/-- The plan stores results in fresh temporaries rather than substituting
expressions into a host call. `None` cannot reach a primitive in a well-formed
plan; the interpreter reports it as a failure rather than inventing a value. -/
structure Registers where
  index : Option Int := none
  item : Option Int := none

structure Machine where
  world : World
  registers : Registers := {}
  trace : List Nat := []
  result : Except Error Int := .ok 0

private def advance (machine : Machine) (opcode : Nat) (outcome : Outcome Int)
    (registers : Registers) : Machine :=
  { machine with world := outcome.world, result := outcome.value, trace := machine.trace ++ [opcode], registers := registers }

def step (limits : Limits) (index item : Effect Int) (opcode : Nat)
    (machine : Machine) : Machine :=
  match machine.result with
  | .error _ => machine
  | .ok _ =>
    match opcode with
    | 1 => advance machine 1 (success machine.world 0) machine.registers
    | 2 =>
      let evaluated := eval index machine.world
      match evaluated.value with
      | .error err => advance machine 2 (failure evaluated.world err) machine.registers
      | .ok position =>
          advance machine 2 (success evaluated.world 0)
            { machine.registers with index := some position }
    | 3 =>
      let evaluated := eval item machine.world
      match evaluated.value with
      | .error err => advance machine 3 (failure evaluated.world err) machine.registers
      | .ok value =>
          advance machine 3 (success evaluated.world 0)
            { machine.registers with item := some value }
    | 4 =>
      let outcome := match machine.registers.item with
        | none => failure machine.world .itemEffect
        | some value => appendPrimitive limits machine.world value
      advance machine 4 outcome machine.registers
    | 6 =>
      let outcome := match machine.registers.item with
        | none => failure machine.world .itemEffect
        | some value => pushPrimitive limits machine.world value
      advance machine 6 outcome machine.registers
    | 5 =>
      let outcome := match machine.registers.index, machine.registers.item with
        | some position, some value => setPrimitive limits machine.world position value
        | _, _ => failure machine.world .indexEffect
      advance machine 5 outcome machine.registers
    | _ => advance machine opcode (failure machine.world .indexEffect) machine.registers

def instructions : Form → List Nat
  | .append => [1, 3, 4]
  | .set => [1, 2, 3, 5]
  | .push => [1, 3, 6]

def plan (limits : Limits) (form : Form) (index item : Effect Int)
    (world : World) : Machine :=
  (instructions form).foldl (fun machine opcode => step limits index item opcode machine)
    { world := world }

theorem plan_append_eq (limits : Limits) (index item : Effect Int) (world : World) :
    (plan limits .append index item world).result = (source limits .append index item world).value ∧
    (plan limits .append index item world).world = (source limits .append index item world).world := by
  cases h : item world.aux with
  | mk value aux =>
    cases value <;> simp [plan, instructions, step, advance, source, bind, borrow, eval, h,
      success, failure]

theorem plan_set_eq (limits : Limits) (index item : Effect Int) (world : World) :
    (plan limits .set index item world).result = (source limits .set index item world).value ∧
    (plan limits .set index item world).world = (source limits .set index item world).world := by
  cases hi : index world.aux with
  | mk value aux =>
    cases value with
    | error err =>
      simp [plan, instructions, step, advance, source, bind, borrow, eval, hi,
        success, failure]
    | ok position =>
      cases hv : item aux with
      | mk itemValue finalAux =>
        cases itemValue <;> simp [plan, instructions, step, advance, source, bind, borrow,
          eval, hi, hv, success, failure]

theorem plan_push_eq (limits : Limits) (index item : Effect Int) (world : World) :
    (plan limits .push index item world).result = (source limits .push index item world).value ∧
    (plan limits .push index item world).world = (source limits .push index item world).world := by
  cases h : item world.aux with
  | mk value aux =>
    cases value <;> simp [plan, instructions, step, advance, source, bind, borrow, eval, h,
      success, failure]

/-- Failed index evaluation leaves its already changed auxiliary state
visible and never evaluates the item or invokes the host primitive. -/
theorem set_index_first (limits : Limits) (index item : Effect Int) (world : World)
    (err : Error) (after : Aux)
    (failed : index world.aux = ⟨.error err, after⟩) :
    source limits .set index item world =
      ⟨.error err, { world with aux := after }⟩ := by
  simp [source, bind, borrow, eval, failed, success, failure]

/-- Successful index effects occur before item effects. The item error retains
both effects' auxiliary changes, with the original target and loan intact. -/
theorem set_item_first (limits : Limits) (index item : Effect Int) (world : World)
    (position : Int) (afterIndex afterItem : Aux) (err : Error)
    (indexOk : index world.aux = ⟨.ok position, afterIndex⟩)
    (itemFailed : item afterIndex = ⟨.error err, afterItem⟩) :
    source limits .set index item world =
      ⟨.error err, { world with aux := afterItem }⟩ := by
  simp [source, bind, borrow, eval, indexOk, itemFailed, success, failure]

theorem append_item_first (limits : Limits) (form : Form) (index item : Effect Int)
    (world : World) (after : Aux) (err : Error)
    (isAppend : form = .append ∨ form = .push)
    (itemFailed : item world.aux = ⟨.error err, after⟩) :
    source limits form index item world =
      ⟨.error err, { world with aux := after }⟩ := by
  rcases isAppend with h | h <;> subst form <;>
    simp [source, bind, borrow, eval, itemFailed, success, failure]

/-- Constructors preflight byte budget for the entire capacity. Native
mutations subsequently check only the count or signed byte value. -/
def CollectionSafe (limits : Limits) (world : World) : Prop :=
  world.target.length ≤ limits.capacity ∧
  limits.capacity * limits.itemBytes ≤ limits.byteLimit

theorem collection_bytes (limits : Limits) (world : World)
    (h : CollectionSafe limits world) :
    world.target.length * limits.itemBytes ≤ limits.byteLimit :=
  Nat.le_trans (Nat.mul_le_mul_right limits.itemBytes h.1) h.2

/-- First failure retains the target even though a tick or an earlier operand
may have changed auxiliary state. -/
theorem append_failure_target (limits : Limits) (world : World) (item : Int)
    (err : Error) (failed : (appendPrimitive limits world item).value = .error err) :
    (appendPrimitive limits world item).world.target = world.target := by
  unfold appendPrimitive tick allocate bind success failure at *
  repeat (first | split at * | simp_all)

theorem set_failure_target (limits : Limits) (world : World) (index item : Int)
    (err : Error) (failed : (setPrimitive limits world index item).value = .error err) :
    (setPrimitive limits world index item).world.target = world.target := by
  unfold setPrimitive tick bind success failure at *
  repeat (first | split at * | simp_all)

theorem push_failure_target (limits : Limits) (world : World) (item : Int)
    (err : Error) (failed : (pushPrimitive limits world item).value = .error err) :
    (pushPrimitive limits world item).world.target = world.target := by
  unfold pushPrimitive tick allocate bind success failure at *
  repeat (first | split at * | simp_all)

theorem append_frame (limits : Limits) (world : World) (item : Int) :
    (appendPrimitive limits world item).world.frame = world.frame ∧
    (appendPrimitive limits world item).world.loan = world.loan := by
  unfold appendPrimitive tick allocate bind success failure
  repeat (first | split | simp_all)

theorem set_frame (limits : Limits) (world : World) (index item : Int) :
    (setPrimitive limits world index item).world.frame = world.frame ∧
    (setPrimitive limits world index item).world.loan = world.loan := by
  unfold setPrimitive tick bind success failure
  repeat (first | split | simp_all)

theorem push_frame (limits : Limits) (world : World) (item : Int) :
    (pushPrimitive limits world item).world.frame = world.frame ∧
    (pushPrimitive limits world item).world.loan = world.loan := by
  unfold pushPrimitive tick allocate bind success failure
  repeat (first | split | simp_all)

theorem append_safe (limits : Limits) (world : World) (item : Int)
    (initial : CollectionSafe limits world) :
    CollectionSafe limits (appendPrimitive limits world item).world := by
  unfold CollectionSafe appendPrimitive tick allocate bind success failure at *
  repeat (first | split at * | simp_all [List.length_append] | omega)

theorem set_safe (limits : Limits) (world : World) (index item : Int)
    (initial : CollectionSafe limits world) :
    CollectionSafe limits (setPrimitive limits world index item).world := by
  unfold CollectionSafe setPrimitive tick bind success failure at *
  repeat (first | split at * | simp_all [List.length_set] | omega)

theorem push_safe (limits : Limits) (world : World) (item : Int)
    (initial : CollectionSafe limits world) :
    CollectionSafe limits (pushPrimitive limits world item).world := by
  unfold CollectionSafe pushPrimitive tick allocate bind success failure at *
  repeat (first | split at * | simp_all [List.length_append] | omega)

theorem append_capacity_before_allocation (limits : Limits) (world : World) (item : Int)
    (fuel : world.aux.fuel ≠ 0) (full : world.target.length = limits.capacity) :
    (appendPrimitive limits world item).value = .error .capacity := by
  simp [appendPrimitive, tick, bind, success, failure, fuel, full]

theorem push_byte_before_capacity (limits : Limits) (world : World) (item : Int)
    (fuel : world.aux.fuel ≠ 0) (bad : item < 0 ∨ item > 255) :
    (pushPrimitive limits world item).value = .error .bytes := by
  rcases bad with bad | bad
  · simp [pushPrimitive, tick, bind, success, failure, fuel, bad]
  · have notNegative : ¬ item < 0 := by omega
    simp [pushPrimitive, tick, bind, success, failure, fuel, bad, notNegative]

theorem set_negative_before_range (limits : Limits) (world : World) (index item : Int)
    (fuel : world.aux.fuel ≠ 0) (negative : index < 0) :
    (setPrimitive limits world index item).value = .error .negativeIndex := by
  simp [setPrimitive, tick, bind, success, failure, fuel, negative]

theorem append_length_result (limits : Limits) (world : World) (item result : Int)
    (ok : (appendPrimitive limits world item).value = .ok result) :
    result = Int.ofNat (appendPrimitive limits world item).world.target.length := by
  unfold appendPrimitive tick allocate bind success failure at *
  repeat (first | split at * | simp_all [List.length_append])

theorem set_length_result (limits : Limits) (world : World) (index item result : Int)
    (ok : (setPrimitive limits world index item).value = .ok result) :
    result = Int.ofNat (setPrimitive limits world index item).world.target.length := by
  unfold setPrimitive tick bind success failure at *
  repeat (first | split at * | simp_all [List.length_set])

theorem push_length_result (limits : Limits) (world : World) (item result : Int)
    (ok : (pushPrimitive limits world item).value = .ok result) :
    result = Int.ofNat (pushPrimitive limits world item).world.target.length := by
  unfold pushPrimitive tick allocate bind success failure at *
  repeat (first | split at * | simp_all [List.length_append])

/-- Source evaluation and its explicit plan keep the loan, disjoint frame,
and preflighted collection invariant on success and on any failure. -/
theorem source_safe (limits : Limits) (form : Form) (index item : Effect Int)
    (world : World) (initial : CollectionSafe limits world) :
    CollectionSafe limits (source limits form index item world).world := by
  cases form with
  | append =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error err =>
        simpa [source, bind, borrow, eval, h, success, failure, CollectionSafe] using initial
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          append_safe limits { world with aux := aux } v
            (by simpa [CollectionSafe] using initial)
  | push =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error err =>
        simpa [source, bind, borrow, eval, h, success, failure, CollectionSafe] using initial
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          push_safe limits { world with aux := aux } v
            (by simpa [CollectionSafe] using initial)
  | set =>
    cases hi : index world.aux with
    | mk value aux =>
      cases value with
      | error err =>
        simpa [source, bind, borrow, eval, hi, success, failure, CollectionSafe] using initial
      | ok position =>
        cases hv : item aux with
        | mk itemValue finalAux =>
          cases itemValue with
          | error err =>
            simpa [source, bind, borrow, eval, hi, hv, success, failure, CollectionSafe]
              using initial
          | ok v =>
            simpa [source, bind, borrow, eval, hi, hv, success, failure] using
              set_safe limits { world with aux := finalAux } position v
                (by simpa [CollectionSafe] using initial)

theorem source_frame (limits : Limits) (form : Form) (index item : Effect Int)
    (world : World) :
    (source limits form index item world).world.frame = world.frame ∧
    (source limits form index item world).world.loan = world.loan := by
  cases form with
  | append =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error err => simp [source, bind, borrow, eval, h, success, failure]
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          append_frame limits { world with aux := aux } v
  | push =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error err => simp [source, bind, borrow, eval, h, success, failure]
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          push_frame limits { world with aux := aux } v
  | set =>
    cases hi : index world.aux with
    | mk value aux =>
      cases value with
      | error err => simp [source, bind, borrow, eval, hi, success, failure]
      | ok position =>
        cases hv : item aux with
        | mk itemValue finalAux =>
          cases itemValue with
          | error err => simp [source, bind, borrow, eval, hi, hv, success, failure]
          | ok v =>
            simpa [source, bind, borrow, eval, hi, hv, success, failure] using
              set_frame limits { world with aux := finalAux } position v

/-- Failures retain the collection, including if evaluating index or item
already had a visible effect in the disjoint auxiliary state. -/
theorem source_failure_target (limits : Limits) (form : Form)
    (index item : Effect Int) (world : World) (err : Error)
    (failed : (source limits form index item world).value = .error err) :
    (source limits form index item world).world.target = world.target := by
  cases form with
  | append =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error e => simp [source, bind, borrow, eval, h, success, failure]
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          append_failure_target limits { world with aux := aux } v err
            (by simpa [source, bind, borrow, eval, h, success, failure] using failed)
  | push =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error e => simp [source, bind, borrow, eval, h, success, failure]
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          push_failure_target limits { world with aux := aux } v err
            (by simpa [source, bind, borrow, eval, h, success, failure] using failed)
  | set =>
    cases hi : index world.aux with
    | mk value aux =>
      cases value with
      | error e => simp [source, bind, borrow, eval, hi, success, failure]
      | ok position =>
        cases hv : item aux with
        | mk itemValue finalAux =>
          cases itemValue with
          | error e => simp [source, bind, borrow, eval, hi, hv, success, failure]
          | ok v =>
            simpa [source, bind, borrow, eval, hi, hv, success, failure] using
              set_failure_target limits { world with aux := finalAux } position v err
                (by simpa [source, bind, borrow, eval, hi, hv, success, failure] using failed)

theorem source_length_result (limits : Limits) (form : Form)
    (index item : Effect Int) (world : World) (result : Int)
    (ok : (source limits form index item world).value = .ok result) :
    result = Int.ofNat (source limits form index item world).world.target.length := by
  cases form with
  | append =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error e => simp [source, bind, borrow, eval, h, success, failure] at ok
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          append_length_result limits { world with aux := aux } v result
            (by simpa [source, bind, borrow, eval, h, success, failure] using ok)
  | push =>
    cases h : item world.aux with
    | mk value aux =>
      cases value with
      | error e => simp [source, bind, borrow, eval, h, success, failure] at ok
      | ok v =>
        simpa [source, bind, borrow, eval, h, success, failure] using
          push_length_result limits { world with aux := aux } v result
            (by simpa [source, bind, borrow, eval, h, success, failure] using ok)
  | set =>
    cases hi : index world.aux with
    | mk value aux =>
      cases value with
      | error e => simp [source, bind, borrow, eval, hi, success, failure] at ok
      | ok position =>
        cases hv : item aux with
        | mk itemValue finalAux =>
          cases itemValue with
          | error e => simp [source, bind, borrow, eval, hi, hv, success, failure] at ok
          | ok v =>
            simpa [source, bind, borrow, eval, hi, hv, success, failure] using
              set_length_result limits { world with aux := finalAux } position v result
                (by simpa [source, bind, borrow, eval, hi, hv, success, failure] using ok)

def Form.opcode : Form → Nat
  | .append => 4
  | .set => 5
  | .push => 6

/-- An accepted data-only schedule refines the original source for arbitrary
signed index/item effects, including effects that fail after modifying aux.
The equality includes the first error, returned length, and final world. -/
theorem valid_sound (op : Nat) (steps : List Nat) (h : valid op steps = true)
    (limits : Limits) (index item : Effect Int) (world : World) :
    ∃ form : Form, form.opcode = op ∧
      ((steps.foldl (fun machine opcode => step limits index item opcode machine)
        { world := world }).result = (source limits form index item world).value ∧
       (steps.foldl (fun machine opcode => step limits index item opcode machine)
        { world := world }).world = (source limits form index item world).world) := by
  match op with
  | 4 =>
    have hs : steps = [1, 3, 4] := by simpa [valid] using h
    subst steps
    exact ⟨.append, rfl, plan_append_eq limits index item world⟩
  | 5 =>
    have hs : steps = [1, 2, 3, 5] := by simpa [valid] using h
    subst steps
    exact ⟨.set, rfl, plan_set_eq limits index item world⟩
  | 6 =>
    have hs : steps = [1, 3, 6] := by simpa [valid] using h
    subst steps
    exact ⟨.push, rfl, plan_push_eq limits index item world⟩
  | other =>
    simp only [valid] at h
    split at h <;> simp_all
    · exact ⟨.append, rfl, plan_append_eq limits index item world⟩
    · exact ⟨.set, rfl, plan_set_eq limits index item world⟩
    · exact ⟨.push, rfl, plan_push_eq limits index item world⟩

/-- Packet-level safety follows from the same data-only order witness; the
target, frame, and loan survive all first-error paths. -/
theorem valid_contract (op : Nat) (steps : List Nat) (h : valid op steps = true)
    (limits : Limits) (index item : Effect Int) (world : World)
    (initial : CollectionSafe limits world) :
    let final := steps.foldl (fun machine opcode => step limits index item opcode machine)
      { world := world }
    CollectionSafe limits final.world ∧
    final.world.frame = world.frame ∧ final.world.loan = world.loan ∧
    (∀ err : Error, final.result = .error err → final.world.target = world.target) := by
  obtain ⟨form, _, resultEq, worldEq⟩ := valid_sound op steps h limits index item world
  dsimp
  rw [worldEq]
  refine ⟨source_safe limits form index item world initial,
    (source_frame limits form index item world).1,
    (source_frame limits form index item world).2, ?_⟩
  intro err failed
  apply source_failure_target limits form index item world err
  exact resultEq.symm ▸ failed

theorem valid_length_result (op : Nat) (steps : List Nat)
    (h : valid op steps = true) (limits : Limits) (index item : Effect Int)
    (world : World) (result : Int)
    (ok : (steps.foldl (fun machine opcode => step limits index item opcode machine)
      { world := world }).result = .ok result) :
    result = Int.ofNat
      (steps.foldl (fun machine opcode => step limits index item opcode machine)
        { world := world }).world.target.length := by
  obtain ⟨form, _, resultEq, worldEq⟩ := valid_sound op steps h limits index item world
  rw [worldEq]
  apply source_length_result limits form index item world result
  exact resultEq.symm ▸ ok

/-- A pre-granted exclusive mutable token remains held across both success
and failure. Obtaining the real Rust `&mut` and its disjointness is an external
premise, not established by this abstract interpreter. -/
theorem valid_exclusive (op : Nat) (steps : List Nat) (h : valid op steps = true)
    (limits : Limits) (index item : Effect Int) (world : World)
    (exclusive : world.loan = 1) :
    (steps.foldl (fun machine opcode => step limits index item opcode machine)
      { world := world }).world.loan = 1 := by
  obtain ⟨form, _, _, worldEq⟩ := valid_sound op steps h limits index item world
  rw [worldEq, (source_frame limits form index item world).2, exclusive]

end Ral.ProofNative
