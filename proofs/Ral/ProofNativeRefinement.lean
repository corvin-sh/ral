namespace Ral.ProofNative.Target
open Source

/-- The current destination is the store selected by `dst`. Operand
interpretations are indexed by their actual rendered text; an expression
occurring twice is evaluated twice on the state reached at that point. -/
abbrev Interpret := String → Effect Int

structure Observation where
  result : Except String Int
  contents : List Int
  frame : Nat
  loan : Nat
  ticks : Nat

private def observe (form : Form) (r : Outcome Int) : Observation :=
  ⟨Bridge.result form r.value,r.world.target,r.world.frame,r.world.loan,r.world.aux.ticks⟩

private def stop (s : Memory.Store) (loan : Nat) (form : Form) (e : Error) (a : Aux) : Observation :=
  ⟨.error (Bridge.message form e),s.logical,s.frame,loan,a.ticks⟩

/-- Native-side primitive acts on the physical store, not on VM registers. -/
private def commit (form : Form) (s : Memory.Store) (loan : Nat) (fails : Bool)
    (a : Aux) (i x : Int) : Observation :=
  let (result,after) := Memory.resourceTransition s (Bridge.request form i x) (a.fuel != 0) fails
  ⟨result,after.logical,after.frame,loan,a.ticks+1⟩

private def itemLet (form : Form) (s : Memory.Store) (loan : Nat) (fails : Bool)
    (a : Aux) (i : Int) (item : Effect Int) : Observation :=
  let v := item a
  match v.value with
  | .error e => stop s loan form e v.aux
  | .ok x => commit form s loan fails v.aux i x

def runBlock (s : Memory.Store) (loan : Nat) (fails : Bool) (a : Aux) (expr : Interpret) :
    RustBlock → Observation
  | .append _ x => itemLet .append s loan fails a 0 (expr x)
  | .push _ x => itemLet .push s loan fails a 0 (expr x)
  | .set _ i x =>
    let v := expr i a
    match v.value with
    | .error e => stop s loan .set e v.aux
    | .ok n => itemLet .set s loan fails v.aux n (expr x)

def shape : RustBlock → Form × String × String × String
  | .append dst x => (.append,dst,"",x)
  | .set dst i x => (.set,dst,i,x)
  | .push dst x => (.push,dst,"",x)

/-- The VM allocation bit is sampled after the operands. This is a local
allocator premise, not equality of two executions. -/
def Allocator (s : Memory.Store) (fails : Bool) (a : Aux) : Prop :=
  a.allocationAllowed = !(fails && decide (s.logical.length + 1 > s.physicalCapacity))

private def limits (s : Memory.Store) : Limits := ⟨s.limit,Memory.budget,s.itemBytes⟩
private def start (s : Memory.Store) (a : Aux) (loan : Nat) : World := ⟨s.logical,a,s.frame,loan⟩

private theorem commit_eq (form : Form) (s : Memory.Store) (loan : Nat) (fails : Bool)
    (a : Aux) (i x : Int) (ha : Allocator s fails a) :
    commit form s loan fails a i x =
      observe form (Bridge.primitive form (limits s) (start s a loan) i x) := by
  have h := Bridge.primitive_agreement form s a loan fails i x
  have same : Bridge.enter s a loan fails = start s a loan := by
    simp only [Bridge.enter,start,← show a.allocationAllowed = _ from ha]
  rw [same] at h
  obtain ⟨hr,ht,hf,hl,hk⟩ := h
  simp only [commit,observe,limits,hr,ht,hf,hl,hk]

private theorem item_eq (form : Form) (s : Memory.Store) (loan : Nat) (fails : Bool)
    (a : Aux) (i : Int) (item : Effect Int) (ha : Allocator s fails (item a).aux) :
    itemLet form s loan fails a i item =
      observe form (bind (eval item (start s a loan)) fun x w =>
        Bridge.primitive form (limits s) w i x) := by
  cases h : (item a).value with
  | error e => simp [itemLet,stop,observe,bind,eval,start,h,failure,Bridge.result]
  | ok x => simpa [itemLet,bind,eval,start,h] using commit_eq form s loan fails (item a).aux i x ha

def AllocatesAfter (s : Memory.Store) (fails : Bool) (a : Aux) (interp : Interpret) : RustBlock → Prop
  | .set _ i x => ∀ n, (interp i a).value = .ok n → Allocator s fails (interp x (interp i a).aux).aux
  | .append _ x | .push _ x => Allocator s fails (interp x a).aux

private theorem source_eq (s : Memory.Store) (loan : Nat) (fails : Bool) (a : Aux) (expr : Interpret)
    (b : RustBlock) (ha : AllocatesAfter s fails a expr b) :
    let (form,_,i,x) := shape b
    runBlock s loan fails a expr b = observe form (source (limits s) form (expr i) (expr x) (start s a loan)) := by
  cases b with
  | append dst x => exact item_eq .append s loan fails a 0 (expr x) ha
  | push dst x => exact item_eq .push s loan fails a 0 (expr x) ha
  | set dst i x =>
    cases h : (expr i a).value with
    | error e => simp [runBlock,shape,source,borrow,success,bind,eval,h,start,observe,stop,Bridge.result,failure]
    | ok n =>
      simpa [runBlock,shape,source,borrow,success,bind,eval,h,start,Bridge.primitive] using
        item_eq .set s loan fails (expr i a).aux n (expr x) (ha n h)

/-- A rendered target block has a register execution preserving the result
or first error, destination contents, frame, exclusive token and tick count.
The store lookup depends on the named destination, not a global singleton. -/
theorem rendered_refines (id : String) (args : List String) (text : String)
    (rendered : renderMutation id args = .ok text) :
    ∃ b, lowerBlock id args = .ok b ∧ b.text = text ∧
      ∀ (stores : String → Memory.Store) (loan : Nat) (fails : Bool) (a : Aux) (expr : Interpret),
      let (form,dst,i,x) := shape b
      let s := stores dst
      let m := plan (limits s) form (expr i) (expr x) (start s a loan)
      AllocatesAfter s fails a expr b →
        runBlock s loan fails a expr b = observe form ⟨m.result,m.world⟩ := by
  cases hb : lowerBlock id args with
  | error => simp [renderMutation,hb,Functor.map,Except.map] at rendered
  | ok b =>
    have ht : b.text = text := by simpa [renderMutation,hb,Functor.map,Except.map] using rendered
    refine ⟨b,rfl,ht,?_⟩
    intro stores loan fails a expr
    dsimp only
    intro ha
    rw [source_eq _ _ _ _ _ _ ha]
    cases b with
    | append dst x =>
      obtain ⟨hr,hw⟩ := plan_append_eq (limits (stores dst)) (expr "") (expr x) (start (stores dst) a loan)
      simp only [shape,hr,hw]
    | push dst x =>
      obtain ⟨hr,hw⟩ := plan_push_eq (limits (stores dst)) (expr "") (expr x) (start (stores dst) a loan)
      simp only [shape,hr,hw]
    | set dst i x =>
      obtain ⟨hr,hw⟩ := plan_set_eq (limits (stores dst)) (expr i) (expr x) (start (stores dst) a loan)
      simp only [shape,hr,hw]

end Ral.ProofNative.Target
