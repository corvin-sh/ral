import Ral.ResultUsageData

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainResultUsage
open Library DomainStorage DomainStorage.Verified ResultUsageData

private theorem pair_eta (x : Checked (.product a b)) :
    Checked.pair x.parts.1 x.parts.2 = x := by
  obtain ⟨v, h⟩ := x; cases h; rfl

private theorem right_of_branch (x : Checked (.sum a b)) (v : Checked b)
    (h : x.branch = .inr v) : x = .right v := by
  have eta : (match x.branch with
      | .inl left => Checked.left left | .inr right => Checked.right right) = x := by
    obtain ⟨raw, typed⟩ := x
    cases typed <;> rfl
  rw [h] at eta
  exact eta.symm

def anyBody (p : PureFunction (.product ctx a) .boolean) :
    PureTerm [.sum .unit (.product a .boolean), .product ctx (.list a)] .boolean :=
  PureTerm.cases (PureTerm.ref .zero) (PureTerm.literal (boolean false))
    (PureTerm.cases (PureTerm.call p (PureTerm.pair
      (PureTerm.first (PureTerm.ref (.successor (.successor .zero))))
      (PureTerm.first (PureTerm.ref .zero))))
      (PureTerm.literal (boolean true)) (PureTerm.second (PureTerm.ref (.successor .zero))))

def anyWith (p : V (.product ctx a) .boolean) : V (.product ctx (.list a)) .boolean where
  code := (PureTerm.sequenceFold (PureTerm.second (PureTerm.ref .zero)) (anyBody p.code)).toFunction
  model x := boolean ((sequenceValues x.parts.2).any
    (fun v => DomainAuthority.truth (p.model (.pair x.parts.1 v))))
  correct x := by
    have loop (env : Environment [.product ctx (.list a)]) (xs : List (Checked a)) :
        (PureTerm.sequenceFoldRun (anyBody p.code) env xs).value =
          boolean (xs.any (fun v => DomainAuthority.truth (p.model (.pair (env .zero).parts.1 v)))) := by
      induction xs with
      | nil => rfl
      | cons head tail ih =>
          simp only [anyBody] at ih
          simp only [PureTerm.sequenceFoldRun, anyBody, PureTerm.cases_value,
            PureTerm.ref_value, Environment.cons, Checked.branch_right,
            PureTerm.call_value, PureTerm.pair_value, PureTerm.first_value,
            PureTerm.second_value, Checked.parts_pair, p.correct, ih, List.any_cons]
          rw [← DomainAuthority.boolean_truth (p.model (.pair (env .zero).parts.1 head))]
          cases DomainAuthority.truth (p.model (.pair (env .zero).parts.1 head)) <;> rfl
    exact loop (Environment.empty.cons x) _

def allWith (p : V (.product ctx a) .boolean) : V (.product ctx (.list a)) .boolean where
  code := RetentionData.allWith p.code
  model x := boolean ((sequenceValues x.parts.2).all
    (fun v => DomainAuthority.truth (p.model (.pair x.parts.1 v))))
  correct x := RetentionData.allWith_spec p.code
    (fun c v => DomainAuthority.truth (p.model (.pair c v)))
    (by intro c v; rw [p.correct, DomainAuthority.boolean_truth]) x

def sameOrigin : V (.product Origin Origin) .boolean where
  code := (sequenceEquality BinaryNatural.equality).compare
  model x := boolean (decide (x.parts.1 = x.parts.2))
  correct x := by simpa only [pair_eta] using
    (sequenceEquality BinaryNatural.equality).correct x.parts.1 x.parts.2

abbrev Available := Ty.product Origins Items

def coveredItem : V (.product Available Item) .boolean :=
  either
    ((pair (snd.andThen fst) (fst.andThen fst)).andThen (anyWith sameOrigin))
    ((pair (snd.andThen fst) (fst.andThen snd)).andThen
      (anyWith ((pair fst (snd.andThen fst)).andThen sameOrigin)))

def covers : V (.product Available Items) .boolean := allWith coveredItem

def coversModel (done : List (Checked Origin)) (retained required : List (Checked Item)) : Bool :=
  required.all (fun entry =>
    done.any (fun id => decide (origin entry = id)) ||
      retained.any (fun alias => decide (origin entry = origin alias)))

theorem covers_model (x : Checked (.product Available Items)) :
    covers.model x = boolean (coversModel (sequenceValues x.parts.1.parts.1)
      (sequenceValues x.parts.1.parts.2) (sequenceValues x.parts.2)) := by
  simp only [covers, allWith, coveredItem, either, choose, andThen, pair, fst, snd,
    anyWith, sameOrigin, Checked.parts_pair, DomainAuthority.truth_boolean,
    constant, coversModel, origin]
  congr 1
  apply congrArg (fun p : Checked Item → Bool => (sequenceValues x.parts.2).all p)
  funext entry
  have truthChoice (yes no : Bool) :
      DomainAuthority.truth (if yes then boolean true else boolean no) = (yes || no) := by
    cases yes <;> cases no <;> rfl
  exact truthChoice
    ((sequenceValues x.parts.1.parts.1).any (fun id => decide (entry.parts.1 = id)))
    ((sequenceValues x.parts.1.parts.2).any (fun alias => decide (entry.parts.1 = alias.parts.1)))

theorem coversModel_iff (done : List (Checked Origin)) (retained required : List (Checked Item)) :
    coversModel done retained required = true ↔ Covered required done retained := by
  simp only [coversModel, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, Covered]
  constructor
  · intro h entry member
    rcases h entry member with ⟨id, present, same⟩ | ⟨alias, present, same⟩
    · exact Or.inl (same.symm ▸ present)
    · exact Or.inr ⟨alias, present, same.symm⟩
  · intro h entry member
    rcases h entry member with present | ⟨alias, present, same⟩
    · exact Or.inl ⟨origin entry, present, rfl⟩
    · exact Or.inr ⟨alias, present, same.symm⟩

/-- No metadata is accepted as an assertion that a value was handled. Begin
    computes all initial occurrences from the actual typed value. -/
def begin (s : Shape) : V s.ty (Flow s) :=
  pair (pair (collect s) (pair (constant (sequence [])) (collect s))) (identity s.ty)

def someValue (f : V a b) : V a (.option b) where
  code := (PureTerm.right (PureTerm.call f.code (PureTerm.ref .zero))).toFunction
  model x := .right (f.model x)
  correct x := by change Checked.right (f.code.meaning x) = _; rw [f.correct]

/-- Checked return is the common publication point for every primitive below.
    Failure has no partial value, shortened worklist, or fabricated success. -/
def finish (s : Shape) : V (Flow s) (.option (Flow s)) :=
  let test := (pair (pair (fst.andThen (snd.andThen fst)) (snd.andThen (collect s)))
    (fst.andThen fst)).andThen covers
  choose test (someValue (identity (Flow s))) (constant (.left .unit))

/-- Pure checked re-framing retains both the entire original obligation list and
    match history. In particular a field projection cannot hide a sibling Result. -/
def reframe (a b : Shape) (f : V a.ty b.ty) : V (Flow a) (.option (Flow b)) :=
  (pair fst (snd.andThen f)).andThen (finish b)

def forward (s : Shape) := reframe s s (identity s.ty)
def discard (s : Shape) := reframe s .unit (constant .unit)
def firstField (a b : Shape) := reframe (.record a b) a fst
def secondField (a b : Shape) := reframe (.record a b) b snd

def injectLeft : V a (.sum a b) where
  code := (PureTerm.left (PureTerm.ref .zero)).toFunction
  model x := .left x
  correct _ := rfl
def injectRight : V b (.sum a b) where
  code := (PureTerm.right (PureTerm.ref .zero)).toFunction
  model x := .right x
  correct _ := rfl

def duplicateRecord (a : Shape) :=
  reframe a (.record a a) (pair (identity a.ty) (identity a.ty))
def wrapLeft (a b : Shape) := reframe a (.variant a b) injectLeft
def wrapRight (a b : Shape) := reframe b (.variant a b) injectRight

/-- New construction is not alias forwarding. An identity is unavailable once it
    has appeared ANYWHERE in the registered history, even if already handled,
    hidden in a framed sibling, or absent from the current value. -/
def usedOrigin (s : Shape) (id : Checked Origin) : V (Flow s) .boolean :=
  (pair (fst.andThen snd) (constant (sequence [item id []]))).andThen covers

def introduceUsing (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty) :
    V (Flow a) (Flow b) :=
  pair
    (pair ((pair (constant (item id [])) (fst.andThen fst)).andThen consList)
      (pair (fst.andThen (snd.andThen fst))
        ((pair (constant (item id [])) (fst.andThen (snd.andThen snd))).andThen consList)))
    (snd.andThen payload)

def checkedConstruct (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty) :=
  choose (usedOrigin a id) (constant (.left .unit))
    ((introduceUsing a b id payload).andThen (finish b))

def constructResult (a b : Shape) (id : Checked Origin) :=
  checkedConstruct a (.result a b) id (pair (constant id) injectLeft)
def constructError (a b : Shape) (id : Checked Origin) :=
  checkedConstruct b (.result a b) id (pair (constant id) injectRight)

def markHandled (a b : Shape) : V (Flow (.result a b)) Ledger :=
  pair (fst.andThen fst)
    (pair ((pair (snd.andThen fst) (fst.andThen (snd.andThen fst))).andThen consList)
      (fst.andThen (snd.andThen snd)))

def bind (f : V a (.option b)) (g : V b (.option c)) : V a (.option c) where
  code := (PureTerm.cases (PureTerm.call f.code (PureTerm.ref .zero))
    (PureTerm.left (PureTerm.literal .unit))
    (PureTerm.call g.code (PureTerm.ref .zero))).toFunction
  model x := match (f.model x).branch with
    | .inl _ => .left .unit
    | .inr y => g.model y
  correct x := by
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value,
      PureTerm.call_value, PureTerm.ref_value, Environment.cons, f.correct]
    cases (f.model x).branch <;> simp only [PureTerm.left_value, PureTerm.literal_value, g.correct]

/-- The two callbacks are real P0 case arms. Only the selected outer Result
    origin is recorded. Nested Ok AND Err payload obligations remain active. -/
def exhaustiveResult (yes : V (Flow a) (.option (Flow c)))
    (no : V (Flow b) (.option (Flow c))) :
    V (Flow (.result a b)) (.option (Flow c)) where
  code := (PureTerm.cases (PureTerm.second (PureTerm.second (PureTerm.ref .zero)))
    (PureTerm.call yes.code (PureTerm.pair
      (PureTerm.call (markHandled a b).code (PureTerm.ref (.successor .zero))) (PureTerm.ref .zero)))
    (PureTerm.call no.code (PureTerm.pair
      (PureTerm.call (markHandled a b).code (PureTerm.ref (.successor .zero))) (PureTerm.ref .zero)))).toFunction
  model x := match x.parts.2.parts.2.branch with
    | .inl y => yes.model (.pair ((markHandled a b).model x) y)
    | .inr n => no.model (.pair ((markHandled a b).model x) n)
  correct x := by
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value,
      PureTerm.second_value, PureTerm.ref_value, Environment.cons,
      PureTerm.call_value, PureTerm.pair_value, (markHandled a b).correct]
    cases branch : x.parts.2.parts.2.branch <;>
      simp only [yes.correct, no.correct] <;> erw [branch] <;> rfl

/-- Ordinary variants and Option have no outer mandatory obligation to discharge. -/
def exhaustiveVariant (yes : V (Flow a) (.option (Flow c)))
    (no : V (Flow b) (.option (Flow c))) :
    V (Flow (.variant a b)) (.option (Flow c)) where
  code := (PureTerm.cases (PureTerm.second (PureTerm.ref .zero))
    (PureTerm.call yes.code (PureTerm.pair
      (PureTerm.first (PureTerm.ref (.successor .zero))) (PureTerm.ref .zero)))
    (PureTerm.call no.code (PureTerm.pair
      (PureTerm.first (PureTerm.ref (.successor .zero))) (PureTerm.ref .zero)))).toFunction
  model x := match x.parts.2.branch with
    | .inl y => yes.model (.pair x.parts.1 y)
    | .inr n => no.model (.pair x.parts.1 n)
  correct x := by
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value,
      PureTerm.second_value, PureTerm.first_value, PureTerm.ref_value,
      Environment.cons, PureTerm.call_value, PureTerm.pair_value]
    cases branch : x.parts.2.branch <;> simp only [yes.correct, no.correct] <;> erw [branch] <;> rfl

def focusFirst (a b : Shape) : V (Flow (.record a b)) (Flow a) :=
  pair (pair ((snd.andThen fst).andThen (collect a)) (fst.andThen snd))
    (snd.andThen fst)

/-- The untouched field is retained across the call. Newly registered local
    obligations are restored under their field path, without deleting the old
    global worklist. Duplicate provenance occurrences are deliberately retained. -/
def rejoinFirst (a b c : Shape) :
    V (.product (Flow (.record a b)) (Flow c)) (Flow (.record c b)) :=
  pair (pair
    ((pair (fst.andThen (fst.andThen fst))
      ((snd.andThen (fst.andThen fst)).andThen (prefixPaths 0))).andThen appendList)
    (snd.andThen (fst.andThen snd)))
    (pair (snd.andThen snd) (fst.andThen (snd.andThen snd)))

def mapFirst (b : Shape) (f : V (Flow a) (.option (Flow c))) :
    V (Flow (.record a b)) (.option (Flow (.record c b))) where
  code := (PureTerm.cases
    (PureTerm.call f.code (PureTerm.call (focusFirst a b).code (PureTerm.ref .zero)))
    (PureTerm.left (PureTerm.literal .unit))
    (PureTerm.call ((rejoinFirst a b c).code.compose (finish (.record c b)).code)
      (PureTerm.pair (PureTerm.ref (.successor .zero)) (PureTerm.ref .zero)))).toFunction
  model x := match (f.model ((focusFirst a b).model x)).branch with
    | .inl _ => .left .unit
    | .inr y => (finish (.record c b)).model ((rejoinFirst a b c).model (.pair x y))
  correct x := by
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value,
      PureTerm.call_value, PureTerm.ref_value, Environment.cons,
      (focusFirst a b).correct, f.correct]
    cases (f.model ((focusFirst a b).model x)).branch <;>
      simp only [PureTerm.left_value, PureTerm.literal_value, PureTerm.pair_value,
        PureTerm.ref_value, Environment.cons, PureFunction.compose_meaning,
        (rejoinFirst a b c).correct, (finish (.record c b)).correct]

/-- Each branch starts from the same ledger, extended only by its own outer
    Result match. There is no union of branch-local handled sets at a join. -/
theorem match_left (yes : V (Flow a) (.option (Flow c)))
    (no : V (Flow b) (.option (Flow c))) (ledger : Checked Ledger)
    (id : Checked Origin) (value : Checked a.ty) :
    (exhaustiveResult yes no).model (.pair ledger (.pair id (.left value))) =
      yes.model (.pair (.pair ledger.parts.1
        (.pair (sequence (id :: sequenceValues ledger.parts.2.parts.1)) ledger.parts.2.parts.2)) value) := rfl

theorem match_right (yes : V (Flow a) (.option (Flow c)))
    (no : V (Flow b) (.option (Flow c))) (ledger : Checked Ledger)
    (id : Checked Origin) (value : Checked b.ty) :
    (exhaustiveResult yes no).model (.pair ledger (.pair id (.right value))) =
      no.model (.pair (.pair ledger.parts.1
        (.pair (sequence (id :: sequenceValues ledger.parts.2.parts.1)) ledger.parts.2.parts.2)) value) := rfl

/-- A construction certificate indexes the ACTUAL checked function, not its
    representation or a name whitelist. No constructor admits arbitrary ledger
    edits or equates a variant with a Result. Clients compose these rules rather
    than assuming that an extensional identity alone handles obligations. -/
inductive Certified : {a b : Shape} → V (Flow a) (.option (Flow b)) → Prop
  | forward (s) : Certified (forward s)
  | discard (s) : Certified (discard s)
  | first (a b) : Certified (firstField a b)
  | second (a b) : Certified (secondField a b)
  | field {a b c} {f : V (Flow a) (.option (Flow c))} :
      Certified f → Certified (mapFirst b f)
  | record (a) : Certified (duplicateRecord a)
  | left (a b) : Certified (wrapLeft a b)
  | right (a b) : Certified (wrapRight a b)
  | construct (a b) (id : Checked Origin) : Certified (constructResult a b id)
  | constructErr (a b) (id : Checked Origin) : Certified (constructError a b id)
  | call {a b c} {f : V (Flow a) (.option (Flow b))} {g : V (Flow b) (.option (Flow c))} :
      Certified f → Certified g → Certified (bind f g)
  | result {a b c} {yes : V (Flow a) (.option (Flow c))} {no : V (Flow b) (.option (Flow c))} :
      Certified yes → Certified no → Certified (exhaustiveResult yes no)
  | variant {a b c} {yes : V (Flow a) (.option (Flow c))} {no : V (Flow b) (.option (Flow c))} :
      Certified yes → Certified no → Certified (exhaustiveVariant yes no)

def Safe (x : Checked (Flow a)) (y : Checked (Flow b)) : Prop :=
  (∀ entry ∈ active x, entry ∈ active y) ∧
    Covered (active x) (handled y) (obligations b y.parts.2)

theorem finish_model (s : Shape) (x : Checked (Flow s)) :
    (finish s).model x =
      if coversModel (handled x) (obligations s x.parts.2) (active x)
      then .right x else .left .unit := by
  simp only [finish, choose, andThen, pair, fst, snd, collect_model,
    covers_model, Checked.parts_pair, sequenceValues_sequence,
    DomainAuthority.truth_boolean, someValue, identity, constant,
    handled, active, id_eq]
  rfl

theorem finish_eq (s : Shape) (x y : Checked (Flow s))
    (ok : (finish s).model x = .right y) : y = x := by
  rw [finish_model] at ok
  split at ok
  · have same : x = y := by
      simpa only [Checked.branch_right, Sum.inr.injEq] using congrArg Checked.branch ok
    exact same.symm
  · have impossible := congrArg Checked.branch ok
    simp only [Checked.branch_left, Checked.branch_right] at impossible
    cases impossible

theorem uncovered_rejected (s : Shape) (x : Checked (Flow s))
    (entry : Checked Item) (required : entry ∈ active x)
    (unhandled : origin entry ∉ handled x)
    (notForwarded : ¬ ∃ alias ∈ obligations s x.parts.2, origin alias = origin entry) :
    (finish s).code.meaning x = .left .unit := by
  rw [(finish s).correct, finish_model]
  split
  · rename_i admitted
    have covered := (coversModel_iff _ _ _).mp admitted
    exact False.elim (notForwarded ((covered entry required).resolve_left unhandled))
  · rfl

theorem finish_safe (s : Shape) (x y : Checked (Flow s))
    (ok : (finish s).model x = .right y) : Safe x y := by
  rw [finish_model] at ok
  split at ok
  · rename_i covered
    have same : x = y := by
      have h := congrArg Checked.branch ok
      simpa only [Checked.branch_right, Sum.inr.injEq] using h
    subst y
    exact ⟨fun _ member => member, (coversModel_iff _ _ _).mp covered⟩
  · have h := congrArg Checked.branch ok
    simp only [Checked.branch_left, Checked.branch_right] at h
    cases h

theorem reframe_safe (a b : Shape) (f : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (reframe a b f).model x = .right y) : Safe x y := by
  exact finish_safe b (.pair x.parts.1 (f.model x.parts.2)) y ok

theorem checkedConstruct_success (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (checkedConstruct a b id payload).model x = .right y) :
    DomainAuthority.truth ((usedOrigin a id).model x) ≠ true ∧
      (finish b).model ((introduceUsing a b id payload).model x) = .right y := by
  simp only [checkedConstruct, choose, constant, andThen] at ok
  split at ok
  · have h := congrArg Checked.branch ok
    simp only [Checked.branch_left, Checked.branch_right] at h
    cases h
  · rename_i fresh
    exact ⟨fresh, ok⟩

theorem usedOrigin_model (a : Shape) (id : Checked Origin) (x : Checked (Flow a)) :
    (usedOrigin a id).model x =
      boolean (coversModel (handled x) (registered x) [item id []]) := by
  simp only [usedOrigin, andThen, pair, fst, snd, constant, covers_model,
    Checked.parts_pair, sequenceValues_sequence, handled, registered]

theorem accepted_construction_fresh (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (checkedConstruct a b id payload).code.meaning x = .right y) :
    id ∉ handled x ∧ ∀ entry ∈ registered x, origin entry ≠ id := by
  rw [(checkedConstruct a b id payload).correct] at ok
  have absent := (checkedConstruct_success a b id payload x y ok).1
  rw [usedOrigin_model, DomainAuthority.truth_boolean] at absent
  have notCovered : ¬ Covered [item id []] (handled x) (registered x) :=
    fun h => absent ((coversModel_iff _ _ _).mpr h)
  constructor
  · intro present
    apply notCovered
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    exact Or.inl present
  · intro alias member same
    apply notCovered
    intro entry present
    have eq := List.mem_singleton.mp present
    subst entry
    exact Or.inr ⟨alias, member, same⟩

theorem construction_reuse_rejected (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty)
    (x : Checked (Flow a))
    (used : id ∈ handled x ∨ ∃ entry ∈ registered x, origin entry = id) :
    (checkedConstruct a b id payload).code.meaning x = .left .unit := by
  have covered : Covered [item id []] (handled x) (registered x) := by
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    exact used
  have found : DomainAuthority.truth ((usedOrigin a id).model x) = true := by
    rw [usedOrigin_model, DomainAuthority.truth_boolean]
    exact (coversModel_iff _ _ _).mpr covered
  rw [(checkedConstruct a b id payload).correct]
  simp only [checkedConstruct, choose, found, ↓reduceIte, constant]

theorem construct_safe (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (checkedConstruct a b id payload).model x = .right y) : Safe x y := by
  have accepted := (checkedConstruct_success a b id payload x y ok).2
  have h := finish_safe b ((introduceUsing a b id payload).model x) y accepted
  have included : ∀ entry ∈ active x, entry ∈ active ((introduceUsing a b id payload).model x) := by
    intro entry member
    simp only [active, introduceUsing, pair, andThen, constant, fst, snd,
      consList, Checked.parts_pair, sequenceValues_sequence]
    exact List.mem_cons_of_mem _ member
  exact ⟨fun entry member => h.1 entry (included entry member),
    fun entry member => h.2 entry (included entry member)⟩

theorem accepted_origin_registered (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (checkedConstruct a b id payload).model x = .right y) :
    item id [] ∈ registered y := by
  have same := finish_eq b ((introduceUsing a b id payload).model x) y
    (checkedConstruct_success a b id payload x y ok).2
  subst y
  simp only [registered, introduceUsing, pair, andThen, constant, fst, snd,
    consList, Checked.parts_pair, sequenceValues_sequence]
  exact List.mem_cons_self

theorem mapFirst_safe (b : Shape) (f : V (Flow a) (.option (Flow c)))
    (x : Checked (Flow (.record a b))) (y : Checked (Flow (.record c b)))
    (ok : (mapFirst b f).model x = .right y) : Safe x y := by
  simp only [mapFirst] at ok
  split at ok
  · have h := congrArg Checked.branch ok
    simp only [Checked.branch_left, Checked.branch_right] at h
    cases h
  · rename_i localValue selected
    have h := finish_safe (.record c b) ((rejoinFirst a b c).model (.pair x localValue)) y ok
    have included : ∀ entry ∈ active x,
        entry ∈ active ((rejoinFirst a b c).model (.pair x localValue)) := by
      intro entry member
      simp only [active, rejoinFirst, pair, andThen, fst, snd, prefix_model,
        appendList, Checked.parts_pair, sequenceValues_sequence]
      exact List.mem_append_left _ member
    exact ⟨fun entry member => h.1 entry (included entry member),
      fun entry member => h.2 entry (included entry member)⟩

theorem certified_safe {f : V (Flow a) (.option (Flow b))} (certificate : Certified f)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : f.model x = .right y) : Safe x y := by
  induction certificate with
  | forward s => exact reframe_safe _ _ _ x y ok
  | discard s => exact reframe_safe _ _ _ x y ok
  | first a b => exact reframe_safe _ _ _ x y ok
  | second a b => exact reframe_safe _ _ _ x y ok
  | field proof ih => exact mapFirst_safe _ _ x y ok
  | record a => exact reframe_safe _ _ _ x y ok
  | left a b => exact reframe_safe _ _ _ x y ok
  | right a b => exact reframe_safe _ _ _ x y ok
  | construct a b id => exact construct_safe _ _ id _ x y ok
  | constructErr a b id => exact construct_safe _ _ id _ x y ok
  | call hf hg ihf ihg =>
      simp only [bind] at ok
      split at ok
      · have h := congrArg Checked.branch ok
        simp only [Checked.branch_left, Checked.branch_right] at h
        cases h
      · rename_i mid branch
        have before := ihf x mid (right_of_branch _ _ branch)
        have after := ihg mid y ok
        exact ⟨fun entry member => after.1 entry (before.1 entry member),
          fun entry member => after.2 entry (before.1 entry member)⟩
  | result hy hn ihy ihn =>
      simp only [exhaustiveResult] at ok
      split at ok
      · exact ihy _ y ok
      · exact ihn _ y ok
  | variant hy hn ihy ihn =>
      simp only [exhaustiveVariant] at ok
      split at ok
      · exact ihy _ y ok
      · exact ihn _ y ok

def RegistryRetained (x : Checked (Flow a)) (y : Checked (Flow b)) : Prop :=
  ∀ entry ∈ registered x, entry ∈ registered y

theorem reframe_registry (a b : Shape) (f : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (reframe a b f).model x = .right y) : RegistryRetained x y := by
  have same := finish_eq b (.pair x.parts.1 (f.model x.parts.2)) y ok
  subst y
  exact fun _ member => member

theorem construct_registry (a b : Shape) (id : Checked Origin) (payload : V a.ty b.ty)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : (checkedConstruct a b id payload).model x = .right y) : RegistryRetained x y := by
  have same := finish_eq b ((introduceUsing a b id payload).model x) y
    (checkedConstruct_success a b id payload x y ok).2
  subst y
  intro entry member
  simp only [registered, introduceUsing, pair, andThen, constant, fst, snd,
    consList, Checked.parts_pair, sequenceValues_sequence]
  exact List.mem_cons_of_mem _ member

theorem mapFirst_registry (b : Shape) (f : V (Flow a) (.option (Flow c)))
    (preserves : ∀ x y, f.model x = .right y → RegistryRetained x y)
    (x : Checked (Flow (.record a b))) (y : Checked (Flow (.record c b)))
    (ok : (mapFirst b f).model x = .right y) : RegistryRetained x y := by
  simp only [mapFirst] at ok
  split at ok
  · have h := congrArg Checked.branch ok
    simp only [Checked.branch_left, Checked.branch_right] at h
    cases h
  · rename_i localValue selected
    have retained := preserves _ localValue (right_of_branch _ _ selected)
    have same := finish_eq (.record c b) ((rejoinFirst a b c).model (.pair x localValue)) y ok
    subst y
    exact retained

/-- Complete registered history survives every certified call and framed field
    operation. Scoping local active obligations never grants a fresh identity. -/
theorem certified_registry {f : V (Flow a) (.option (Flow b))} (certificate : Certified f)
    (x : Checked (Flow a)) (y : Checked (Flow b))
    (ok : f.model x = .right y) : RegistryRetained x y := by
  induction certificate with
  | forward s => exact reframe_registry _ _ _ x y ok
  | discard s => exact reframe_registry _ _ _ x y ok
  | first a b => exact reframe_registry _ _ _ x y ok
  | second a b => exact reframe_registry _ _ _ x y ok
  | field proof ih => exact mapFirst_registry _ _ ih x y ok
  | record a => exact reframe_registry _ _ _ x y ok
  | left a b => exact reframe_registry _ _ _ x y ok
  | right a b => exact reframe_registry _ _ _ x y ok
  | construct a b id => exact construct_registry _ _ id _ x y ok
  | constructErr a b id => exact construct_registry _ _ id _ x y ok
  | call hf hg ihf ihg =>
      simp only [bind] at ok
      split at ok
      · have h := congrArg Checked.branch ok
        simp only [Checked.branch_left, Checked.branch_right] at h
        cases h
      · rename_i mid branch
        have before := ihf x mid (right_of_branch _ _ branch)
        have after := ihg mid y ok
        exact fun entry member => after entry (before entry member)
  | result hy hn ihy ihn =>
      simp only [exhaustiveResult] at ok
      split at ok
      · exact ihy _ y ok
      · exact ihn _ y ok
  | variant hy hn ihy ihn =>
      simp only [exhaustiveVariant] at ok
      split at ok
      · exact ihy _ y ok
      · exact ihn _ y ok

/-- Unconditional computational coverage concerns exact supplied identities.
    Interpreting them as production events additionally requires InitialProvenance. -/
theorem program_coverage {f : V (Flow a) (.option (Flow b))}
    (certificate : Certified f) (x : Checked a.ty) (y : Checked (Flow b))
    (ok : ((begin a).code.compose f.code).meaning x = .right y) :
    Covered (obligations a x) (handled y) (obligations b y.parts.2) := by
  rw [PureFunction.compose_meaning, (begin a).correct, f.correct] at ok
  have h := (certified_safe certificate _ y ok).2
  simpa only [begin, pair, constant, identity, active, Checked.parts_pair,
    collect_model, sequenceValues_sequence] using h

/-- Application contract for faithful external inputs. New library construction
    enforces freshness itself; only initial source producer/alias binding is a
    premise. In particular equal tags on distinct nested events are not admitted
    by this theorem's provenance premise. -/
theorem program_non_dropping {f : V (Flow a) (.option (Flow b))}
    (certificate : Certified f) (x : Checked a.ty) (y : Checked (Flow b))
    (producerAt : Checked Path → Nat) (_faithful : InitialProvenance a x producerAt)
    (ok : ((begin a).code.compose f.code).meaning x = .right y) :
    Covered (obligations a x) (handled y) (obligations b y.parts.2) :=
  program_coverage certificate x y ok

theorem initial_distinct_producers (x : Checked a.ty) (producerAt : Checked Path → Nat)
    (faithful : InitialProvenance a x producerAt)
    (left right : Checked Item) (hl : left ∈ obligations a x) (hr : right ∈ obligations a x)
    (distinct : producerAt left.parts.2 ≠ producerAt right.parts.2) : origin left ≠ origin right :=
  fun same => distinct ((faithful left hl right hr).mp same)

/-- Original core/source worklist allowance 262144 remains a production compiler migration admission
    requirement. This library traverses full structural inputs without `take`,
    fuel truncation, unary origin iteration, or fallback acceptance. Finite native
    agreement is not production frontend refinement or all-path source admission. -/
def definition (name : String) (f : V (Flow a) (.option (Flow b)))
    (_certificate : Certified f) : Module.Definition (PureFunction a.ty (.option (Flow b))) :=
  ⟨⟨name, 1⟩, (begin a).code.compose f.code⟩

def specification (name : String) (f : V (Flow a) (.option (Flow b)))
    (certificate : Certified f) : Module.Specification (PureFunction a.ty (.option (Flow b))) :=
  ⟨(definition name f certificate).identity, fun code =>
    (∀ x, code.meaning x = f.model ((begin a).model x)) ∧
    (∀ x y producerAt, InitialProvenance a x producerAt → code.meaning x = .right y →
      Covered (obligations a x) (handled y) (obligations b y.parts.2))⟩

theorem certificate (name : String) (f : V (Flow a) (.option (Flow b)))
    (proof : Certified f) : Module.Certificate True
      (specification name f proof) (definition name f proof) := by
  constructor
  intro _
  constructor
  · intro x
    exact Eq.trans (PureFunction.compose_meaning _ _ x)
      (by rw [(begin a).correct, f.correct])
  · exact program_non_dropping proof

def client (name : String) (f : V (Flow a) (.option (Flow b))) (proof : Certified f) :=
  (Module.importDefinition (definition name f proof) (specification name f proof)
    (certificate name f proof) True.intro).val

namespace Examples
abbrev Scalar := Shape.number
abbrev Outcome := Shape.result Scalar Scalar
abbrev Nested := Shape.result Outcome Outcome
abbrev Optional := Shape.optional Nested
abbrev Record := Shape.record Outcome Outcome

def inspect : V (Flow Outcome) (.option (Flow .unit)) := exhaustiveResult (discard Scalar) (discard Scalar)
def inspectProof : Certified inspect := .result (.discard _) (.discard _)
def inspectNested : V (Flow Nested) (.option (Flow .unit)) := exhaustiveResult inspect inspect
def inspectNestedProof : Certified inspectNested := .result inspectProof inspectProof
def partialNested : V (Flow Nested) (.option (Flow .unit)) := exhaustiveResult (discard Outcome) (discard Outcome)
def partialNestedProof : Certified partialNested := .result (.discard _) (.discard _)
def branchLocal : V (Flow Nested) (.option (Flow .unit)) := exhaustiveResult inspect (discard Outcome)
def branchLocalProof : Certified branchLocal := .result inspectProof (.discard _)
def inspectOptional : V (Flow Optional) (.option (Flow .unit)) := exhaustiveVariant (discard .unit) inspectNested
def inspectOptionalProof : Certified inspectOptional := .variant (.discard _) inspectNestedProof

def callReturn : V (Flow Nested) (.option (Flow Nested)) := bind (forward Nested) (forward Nested)
def callReturnProof : Certified callReturn := .call (.forward _) (.forward _)
def projectedCall : V (Flow Record) (.option (Flow Outcome)) := bind (firstField Outcome Outcome) (forward Outcome)
def projectedCallProof : Certified projectedCall := .call (.first _ _) (.forward _)

def inspectRecord : V (Flow Record) (.option (Flow .unit)) :=
  bind (mapFirst Outcome inspect) (bind (secondField .unit Outcome) inspect)
def inspectRecordProof : Certified inspectRecord :=
  .call (.field inspectProof) (.call (.second _ _) inspectProof)

abbrev UnitOutcome := Shape.result .unit .unit
def constructionId : Checked Origin := sequence [BinaryNatural.encode 900]
def recreate : V (Flow UnitOutcome) (.option (Flow UnitOutcome)) :=
  exhaustiveResult (constructResult .unit .unit constructionId) (constructResult .unit .unit constructionId)
theorem recreateProof : Certified recreate := .result (.construct _ _ _) (.construct _ _ _)
def recreateError : V (Flow UnitOutcome) (.option (Flow UnitOutcome)) :=
  exhaustiveResult (constructError .unit .unit constructionId) (constructError .unit .unit constructionId)
theorem recreateErrorProof : Certified recreateError := .result (.constructErr _ _ _) (.constructErr _ _ _)
def recreateDiscard := bind recreate (discard UnitOutcome)
theorem recreateDiscardProof : Certified recreateDiscard := .call recreateProof (.discard _)
def framedConstruction : V (Flow Record) (.option (Flow (.record Nested Outcome))) :=
  mapFirst Outcome (constructResult Outcome Outcome constructionId)
theorem framedConstructionProof : Certified framedConstruction := .field (.construct _ _ _)
end Examples
end Ral.DomainResultUsage
