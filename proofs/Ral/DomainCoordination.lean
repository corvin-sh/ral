import Ral.CoordinationData

namespace Ral.DomainCoordination

open PureTerm
open Library

abbrev NumberTy := BinaryNatural.type
abbrev TextTy := Ty.list NumberTy
abbrev NumbersTy := Ty.list NumberTy
abbrev TextsTy := Ty.list TextTy
abbrev CoreInput := Ty.product NumbersTy TextsTy
abbrev Input := Ty.product DomainAuthority.Facts CoreInput
abbrev Result := Ty.product NumberTy (.product NumbersTy TextsTy)

def encodeNumbers (xs : List Nat) : Checked NumbersTy :=
  Library.sequence (xs.map BinaryNatural.encode)
def encodeTexts (xs : List (List Nat)) : Checked TextsTy :=
  Library.sequence (xs.map encodeText)
def encodeInput (s : Observation) : Checked CoreInput :=
  .pair (encodeNumbers s.numbers) (encodeTexts s.texts)
def decodeNumbers (xs : Checked NumbersTy) : List Nat :=
  (Library.sequenceValues xs).map BinaryNatural.value
def decodeTexts (xs : Checked TextsTy) : List (List Nat) :=
  (Library.sequenceValues xs).map decodeNumbers
def decodeInput (x : Checked CoreInput) : Observation :=
  ⟨decodeNumbers x.parts.1, decodeTexts x.parts.2⟩
def encodeOutcome (s : Outcome) : Checked Result :=
  .pair (BinaryNatural.encode (kindCode s.kind)) (.pair (encodeNumbers s.numbers) (encodeTexts s.texts))

@[simp] theorem decodeNumbers_encode (xs : List Nat) :
    decodeNumbers (encodeNumbers xs) = xs := by
  simp [decodeNumbers, encodeNumbers, Library.sequenceValues_sequence, List.map_map,
    Function.comp_def, BinaryNatural.value_encode]
@[simp] theorem encodeNumbers_decode (xs : Checked NumbersTy) :
    encodeNumbers (decodeNumbers xs) = xs := by
  simp [encodeNumbers, decodeNumbers, List.map_map, Function.comp_def, BinaryNatural.encode_value,
    Library.sequence_sequenceValues]
@[simp] theorem encodeText_decode (xs : Checked TextTy) :
    encodeText (decodeNumbers xs) = xs := encodeNumbers_decode xs
@[simp] theorem encodeTexts_decode (xs : Checked TextsTy) :
    encodeTexts (decodeTexts xs) = xs := by
  simp [encodeTexts, decodeTexts, List.map_map, Function.comp_def, encodeText_decode,
    Library.sequence_sequenceValues]
@[simp] theorem encodeInput_decode (x : Checked CoreInput) :
    encodeInput (decodeInput x) = x := by
  simp only [encodeInput, decodeInput, encodeNumbers_decode, encodeTexts_decode]
  obtain ⟨raw, typed⟩ := x
  cases typed
  rfl

private def constant (v : Checked b) : PureFunction a b := (literal v).toFunction
private def fork (f : PureFunction a b) (g : PureFunction a c) : PureFunction a (.product b c) :=
  (pair (call f (ref .zero)) (call g (ref .zero))).toFunction
private def choose (p : PureFunction a .boolean) (yes no : PureFunction a b) : PureFunction a b :=
  (cases (call p (ref .zero)) (call yes (ref (.successor .zero)))
    (call no (ref (.successor .zero)))).toFunction
@[simp] private theorem constant_spec (v : Checked b) (x : Checked a) :
    (constant v).meaning x = v := rfl
@[simp] private theorem fork_spec (f : PureFunction a b) (g : PureFunction a c) (x : Checked a) :
    (fork f g).meaning x = .pair (f.meaning x) (g.meaning x) := rfl
set_option backward.isDefEq.respectTransparency.types false in
private theorem choose_spec (p : PureFunction a .boolean) (yes no : PureFunction a b)
    (x : Checked a) (flag : Bool) (h : p.meaning x = Library.boolean flag) :
    (choose p yes no).meaning x = if flag then yes.meaning x else no.meaning x := by
  simp only [choose, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons]
  rw [h]
  cases flag <;> rfl

private def andCode (a b : PureFunction t .boolean) : PureFunction t .boolean :=
  (fork a b).compose DomainAuthority.conjunction
private def orCode (a b : PureFunction t .boolean) : PureFunction t .boolean :=
  choose a (constant (Library.boolean true)) b
private def notCode (a : PureFunction t .boolean) : PureFunction t .boolean :=
  choose a (constant (Library.boolean false)) (constant (Library.boolean true))
private def equalCode (a b : PureFunction t NumberTy) : PureFunction t .boolean :=
  (fork a b).compose BinaryNatural.equal
private def leCode (a b : PureFunction t NumberTy) : PureFunction t .boolean :=
  (fork a b).compose BinaryNatural.lessEqual

/-- Index recursion is on a compile-time schema index, never on a revision or
    lease ID. It inspects at most index+1 list constructors; absence is explicit
    in the schema-length guard, before any operation can be admitted. -/
def lookupCode (fallback : Checked a) : Nat → PureFunction (.list a) a
  | 0 => (cases (unroll (ref .zero)) (literal fallback) (first (ref .zero))).toFunction
  | n + 1 => (cases (unroll (ref .zero)) (literal fallback)
      (call (lookupCode fallback n) (second (ref .zero)))).toFunction

theorem lookupCode_spec (fallback : Checked a) (n : Nat) (xs : List (Checked a)) :
    (lookupCode fallback n).meaning (Library.sequence xs) = listAt xs fallback n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil =>
      change fallback = listAt [] fallback n
      exact (listAt_nil fallback n).symm
    | cons x xs => exact ih xs

private theorem listAt_map (f : a → b) (d : a) (xs : List a) (n : Nat) :
    listAt (xs.map f) (f d) n = f (listAt xs d n) := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [listAt, ih]

private def numberVector : PureFunction CoreInput NumbersTy := (first (ref .zero)).toFunction
private def textVector : PureFunction CoreInput TextsTy := (second (ref .zero)).toFunction

def textCode (i : Nat) : PureFunction CoreInput TextTy :=
  textVector.compose (lookupCode (encodeText []) i)

theorem textCode_spec (i : Nat) (s : Observation) :
    (textCode i).meaning (encodeInput s) = encodeText (text s i) := by
  change (lookupCode (encodeText []) i).meaning (Library.sequence (s.texts.map encodeText)) = _
  rw [lookupCode_spec, listAt_map]
  rfl

def scalarCode : Scalar → PureFunction CoreInput NumberTy
  | .literal n => constant (BinaryNatural.encode n)
  | .field i => numberVector.compose (lookupCode (BinaryNatural.encode 0) i)
  | .bytes i => (textCode i).compose (BinaryNatural.length NumberTy)
  | .numberCount => numberVector.compose (BinaryNatural.length NumberTy)
  | .textCount => textVector.compose (BinaryNatural.length TextTy)
  | .successor e => (scalarCode e).compose BinaryNatural.successor

theorem scalarCode_spec (e : Scalar) (s : Observation) :
    (scalarCode e).meaning (encodeInput s) = BinaryNatural.encode (scalar s e) := by
  induction e with
  | literal n => rfl
  | field i =>
    change (lookupCode (BinaryNatural.encode 0) i).meaning (Library.sequence (s.numbers.map BinaryNatural.encode)) = _
    rw [lookupCode_spec, listAt_map]
    rfl
  | bytes i =>
    simp only [scalarCode, PureFunction.compose_meaning, textCode_spec,
      encodeText, BinaryNatural.length_spec, List.length_map, scalar]
  | numberCount =>
    change (BinaryNatural.length NumberTy).meaning (Library.sequence (s.numbers.map BinaryNatural.encode)) = _
    rw [BinaryNatural.length_spec, List.length_map]
    rfl
  | textCount =>
    change (BinaryNatural.length TextTy).meaning (Library.sequence (s.texts.map encodeText)) = _
    rw [BinaryNatural.length_spec, List.length_map]
    rfl
  | successor e ih =>
    simp only [scalarCode, PureFunction.compose_meaning, ih,
      BinaryNatural.successor_spec, scalar]

private def byteConstant (n : Nat) : PureFunction NumberTy NumberTy := constant (BinaryNatural.encode n)
private def byteRange (lo hi : Nat) : PureFunction NumberTy .boolean :=
  andCode (leCode (byteConstant lo) (.identity NumberTy))
    (leCode (.identity NumberTy) (byteConstant hi))
private def byteCode : PureFunction NumberTy .boolean :=
  orCode (byteRange 48 57) (orCode (byteRange 65 90)
    (orCode (byteRange 97 122) (equalCode (.identity NumberTy) (byteConstant 95))))

private theorem andCode_spec (a b : PureFunction t .boolean) (x : Checked t)
    (u v : Bool) (ha : a.meaning x = Library.boolean u) (hb : b.meaning x = Library.boolean v) :
    (andCode a b).meaning x = Library.boolean (u && v) := by
  simp only [andCode, PureFunction.compose_meaning, fork_spec, ha, hb,
    DomainAuthority.conjunction_boolean]
private theorem orCode_spec (a b : PureFunction t .boolean) (x : Checked t)
    (u v : Bool) (ha : a.meaning x = Library.boolean u) (hb : b.meaning x = Library.boolean v) :
    (orCode a b).meaning x = Library.boolean (u || v) := by
  rw [orCode, choose_spec a _ _ x u ha, constant_spec, hb]
  cases u <;> rfl
private theorem identity_spec (x : Checked a) :
    (PureFunction.identity a).meaning x = x := rfl
private theorem byteRange_spec (lo hi n : Nat) :
    (byteRange lo hi).meaning (BinaryNatural.encode n) = Library.boolean (decide (lo ≤ n ∧ n ≤ hi)) := by
  unfold byteRange
  have hl : (leCode (byteConstant lo) (.identity NumberTy)).meaning (BinaryNatural.encode n) =
      Library.boolean (decide (lo ≤ n)) := BinaryNatural.lessEqual_spec lo n
  have hr : (leCode (.identity NumberTy) (byteConstant hi)).meaning (BinaryNatural.encode n) =
      Library.boolean (decide (n ≤ hi)) := BinaryNatural.lessEqual_spec n hi
  rw [andCode_spec _ _ _ _ _ hl hr]
  congr 1
private theorem byteCode_spec (n : Nat) :
    byteCode.meaning (BinaryNatural.encode n) = Library.boolean (bytePart n) := by
  have he : (equalCode (.identity NumberTy) (byteConstant 95)).meaning (BinaryNatural.encode n) =
      Library.boolean (n == 95) := by
    simp only [equalCode, PureFunction.compose_meaning, fork_spec,
      identity_spec, byteConstant, constant_spec, BinaryNatural.equal_values,
      BinaryNatural.value_encode]
  have combined := orCode_spec _ _ _ _ _ (byteRange_spec 48 57 n)
    (orCode_spec _ _ _ _ _ (byteRange_spec 65 90 n)
      (orCode_spec _ _ _ _ _ (byteRange_spec 97 122 n) he))
  simpa only [byteCode, bytePart, Bool.or_assoc] using combined

private def partCode : PureFunction TextTy .boolean := DomainAuthority.every byteCode
private theorem partCode_spec (xs : List Nat) :
    partCode.meaning (encodeText xs) = Library.boolean (xs.all bytePart) := by
  simp only [partCode, DomainAuthority.every_spec, encodeText,
    Library.sequenceValues_sequence, List.all_map, Function.comp_def,
    byteCode_spec, DomainAuthority.truth_boolean]

/-- The prefix loop is bounded by the actual byte spine, not by a numeric
    revision. continueComparison stops comparing after the first mismatch. -/
private def prefixCodeUsing (equality : Library.Equality item) :
    PureFunction (.product (.list item) (.list item)) .boolean :=
  (first (natFold (call (Library.length item) (first (ref .zero)))
    (pair (literal (Library.boolean true)) (ref .zero))
    (call (Library.continueComparison equality) (ref (.successor .zero))))).toFunction

/-- Establish the loop semantics while the element type and comparator are
    abstract, so elaboration never unfolds the concrete binary comparator. -/
private theorem prefixCodeUsing_value (equality : Library.Equality item)
    (xs ys : List (Checked item)) :
    (prefixCodeUsing equality).meaning (.pair (Library.sequence xs) (Library.sequence ys)) =
      (PureTerm.repeatValue (Library.continueComparison equality).meaning xs.length
        (Library.comparisonState true xs ys)).parts.1 := by
  simp only [prefixCodeUsing, toFunction_meaning, first_value, natFold_value,
    call_value, ref_value, pair_value, literal_value, Environment.cons,
    Checked.parts_pair, Library.length_spec, Checked.asNat_nat,
    natLoop_call_value, Library.comparisonState]

private def prefixCode : PureFunction (.product TextTy TextTy) .boolean :=
  prefixCodeUsing BinaryNatural.equality

private theorem prefix_repeat (xs ys : List Nat) :
    (PureTerm.repeatValue (Library.continueComparison BinaryNatural.equality).meaning xs.length
      (Library.comparisonState true (xs.map BinaryNatural.encode) (ys.map BinaryNatural.encode))).parts.1 =
      Library.boolean (isPrefix xs ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      rw [List.length_cons, PureTerm.repeatValue, Library.continueComparison_true,
        Library.zipStep_right_empty, Library.repeatComparison_false]
      rfl
    | cons y ys =>
      simp only [List.map_cons]
      rw [List.length_cons, PureTerm.repeatValue, Library.continueComparison_true,
        Library.zipStep_cons]
      by_cases h : x = y
      · subst y
        simp only [decide_true]
        rw [ih]
        simp [isPrefix]
      · have he : BinaryNatural.encode x ≠ BinaryNatural.encode y := by
          intro e
          exact h (by simpa using congrArg BinaryNatural.value e)
        rw [show decide (BinaryNatural.encode x = BinaryNatural.encode y) = false from decide_eq_false he,
          Library.repeatComparison_false]
        have different : (x == y) = false :=
          Bool.eq_false_iff.mpr (fun same => h (beq_iff_eq.mp same))
        change Library.boolean false = Library.boolean (isPrefix (x :: xs) (y :: ys))
        simp only [isPrefix, different, Bool.false_and]

private theorem prefixCode_spec (xs ys : List Nat) :
    prefixCode.meaning (.pair (encodeText xs) (encodeText ys)) =
      Library.boolean (isPrefix xs ys) := by
  have loop := prefixCodeUsing_value BinaryNatural.equality
    (xs.map BinaryNatural.encode) (ys.map BinaryNatural.encode)
  rw [List.length_map] at loop
  exact loop.trans (prefix_repeat xs ys)

private theorem text_equal_spec (xs ys : List Nat) :
    (Library.sequenceEquality BinaryNatural.equality).compare.meaning (.pair (encodeText xs) (encodeText ys)) =
      Library.boolean (xs == ys) := by
  rw [(Library.sequenceEquality BinaryNatural.equality).correct]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact ⟨encodeText_injective, congrArg encodeText⟩

def testCode : Test → PureFunction CoreInput .boolean
  | .equal a b => equalCode (scalarCode a) (scalarCode b)
  | .le a b => leCode (scalarCode a) (scalarCode b)
  | .sameText a b => (fork (textCode a) (textCode b)).compose
      (Library.sequenceEquality BinaryNatural.equality).compare
  | .prefixText a b => (fork (textCode a) (textCode b)).compose prefixCode
  | .part i => (textCode i).compose partCode
  | .both a b => andCode (testCode a) (testCode b)
  | .either a b => orCode (testCode a) (testCode b)
  | .not a => notCode (testCode a)

theorem testCode_spec (p : Test) (s : Observation) :
    (testCode p).meaning (encodeInput s) = Library.boolean (test s p) := by
  induction p with
  | equal a b =>
    simp only [testCode, equalCode, PureFunction.compose_meaning, fork_spec,
      scalarCode_spec, BinaryNatural.equal_values, BinaryNatural.value_encode, test]
  | le a b =>
    simp only [testCode, leCode, PureFunction.compose_meaning, fork_spec,
      scalarCode_spec, BinaryNatural.lessEqual_spec, test]
  | sameText a b =>
    simp only [testCode, PureFunction.compose_meaning, fork_spec, textCode_spec,
      text_equal_spec, test]
  | prefixText a b =>
    simp only [testCode, PureFunction.compose_meaning, fork_spec, textCode_spec,
      prefixCode_spec, test]
  | part i =>
    simp only [testCode, PureFunction.compose_meaning, textCode_spec, partCode_spec, test]
  | both a b ha hb => exact andCode_spec _ _ _ _ _ ha hb
  | either a b ha hb => exact orCode_spec _ _ _ _ _ ha hb
  | not a ha =>
    rw [testCode, notCode, choose_spec _ _ _ _ _ ha]
    simp only [test]
    cases test s a <;> rfl

private def vectorCode (f : α → PureFunction CoreInput a) : List α → PureFunction CoreInput (.list a)
  | [] => constant (Library.sequence [])
  | x :: xs => (roll (right (pair (call (f x) (ref .zero))
      (call (vectorCode f xs) (ref .zero))))).toFunction
private theorem vectorCode_spec (f : α → PureFunction CoreInput a) (xs : List α)
    (x : Checked CoreInput) :
    (vectorCode f xs).meaning x = Library.sequence (xs.map (fun v => (f v).meaning x)) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    change (Checked.roll (.right (.pair ((f v).meaning x)
      ((vectorCode f vs).meaning x))) : Checked (.list a)) = _
    rw [ih]
    rfl

def compile : Program → PureFunction CoreInput Result
  | .result kind numbers texts => fork (constant (BinaryNatural.encode (kindCode kind)))
      (fork (vectorCode scalarCode numbers) (vectorCode textCode texts))
  | .branch p yes no => choose (testCode p) (compile yes) (compile no)

theorem compile_encoded (p : Program) (s : Observation) :
    (compile p).meaning (encodeInput s) = encodeOutcome (interpret s p) := by
  induction p with
  | result kind numbers texts =>
    simp only [compile, fork_spec, constant_spec, vectorCode_spec,
      scalarCode_spec, textCode_spec, interpret, encodeOutcome, encodeNumbers,
      encodeTexts, List.map_map, Function.comp_def]
  | branch p yes no hy hn =>
    rw [compile, choose_spec _ _ _ _ _ (testCode_spec p s), hy, hn]
    cases h : test s p <;> simp [interpret, h]

theorem compile_spec (p : Program) (x : Checked CoreInput) :
    (compile p).meaning x = encodeOutcome (interpret (decodeInput x) p) := by
  simpa only [encodeInput_decode] using compile_encoded p (decodeInput x)

abbrev Kernel := Operation → PureFunction CoreInput Result
abbrev Implementation := Operation → PureFunction Input Result

def coreImplementation : Kernel := fun op => compile (program op)
theorem coreImplementation_spec (op : Operation) (x : Checked CoreInput) :
    (coreImplementation op).meaning x = encodeOutcome (transition op (decodeInput x)) :=
  compile_spec (program op) x

/-- Source role membership, live sessions, scoped capabilities, current history
    and ancestry are supplied by the current DomainAuthority protocol. This
    composition does not authenticate observations or make network effects
    rollbackable when revocation races the call. -/
def combine (authority : PureFunction DomainAuthority.Facts .boolean) (kernel : Kernel) : Implementation :=
  fun op => (cases (call authority (first (ref .zero)))
    (call (kernel op) (second (ref (.successor .zero))))
    (literal (encodeOutcome ⟨.denied, [], []⟩))).toFunction

def admitted (op : Operation) (facts : Checked DomainAuthority.Facts) (s : Observation) : Outcome :=
  if DomainAuthority.permitted facts then transition op s else ⟨.denied, [], []⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem combine_spec (authority : PureFunction DomainAuthority.Facts .boolean) (kernel : Kernel)
    (ha : ∀ facts, authority.meaning facts = Library.boolean (DomainAuthority.permitted facts))
    (hk : ∀ op x, (kernel op).meaning x = encodeOutcome (transition op (decodeInput x)))
    (op : Operation) (x : Checked Input) :
    (combine authority kernel op).meaning x =
      encodeOutcome (admitted op x.parts.1 (decodeInput x.parts.2)) := by
  simp only [combine, toFunction_meaning, cases_value, call_value, first_value,
    second_value, ref_value, literal_value, Environment.cons]
  erw [ha, hk]
  cases h : DomainAuthority.permitted x.parts.1 <;>
    simp [admitted, h, Library.boolean, Checked.branch_left, Checked.branch_right]

def implementation : Implementation := combine DomainAuthority.authority coreImplementation
theorem implementation_spec (op : Operation) (x : Checked Input) :
    (implementation op).meaning x =
      encodeOutcome (admitted op x.parts.1 (decodeInput x.parts.2)) :=
  combine_spec _ _ DomainAuthority.authority_spec coreImplementation_spec op x

def kernelDefinition : Module.Definition Kernel := ⟨⟨"domain.coordination.kernel", 1⟩, coreImplementation⟩
def kernelSpecification : Module.Specification Kernel :=
  ⟨kernelDefinition.identity, fun k => ∀ op x,
    (k op).meaning x = encodeOutcome (transition op (decodeInput x))⟩
theorem kernelCertificate : Module.Certificate True kernelSpecification kernelDefinition :=
  ⟨fun _ => coreImplementation_spec⟩
def specification : Module.Specification Implementation :=
  ⟨⟨"domain.coordination", 1⟩, fun k => ∀ op x,
    (k op).meaning x = encodeOutcome (admitted op x.parts.1 (decodeInput x.parts.2))⟩
def definition := Module.link specification.identity combine
  DomainAuthority.authorityDefinition kernelDefinition
theorem certificate : Module.Certificate (True ∧ True ∧ True)
    (Module.linkedSpecification specification) definition :=
  Module.Certificate.compose DomainAuthority.authorityCertificate kernelCertificate
    specification.identity combine specification (fun _ _ => True)
    (fun authority kernel ha hk _ => combine_spec authority kernel ha hk)
def client : Implementation :=
  (Module.importDefinition definition (Module.linkedSpecification specification)
    certificate ⟨True.intro, True.intro, True.intro⟩).val.implementation

theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = encodeOutcome (admitted op x.parts.1 (decodeInput x.parts.2)) :=
  Module.import_sound definition (Module.linkedSpecification specification)
    certificate ⟨True.intro, True.intro, True.intro⟩ op x

theorem client_executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((client op).steps x + extraSteps) ((client op).cells x + extraCells)
      ((client op).code) (Environment.empty.cons x) world =
      .success (encodeOutcome (admitted op x.parts.1 (decodeInput x.parts.2))) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client op).executes x world

theorem current_denial (op : Operation) (facts : Checked DomainAuthority.Facts)
    (input : Checked CoreInput) (denied : DomainAuthority.permitted facts = false) :
    (client op).meaning (.pair facts input) = encodeOutcome ⟨.denied, [], []⟩ := by
  rw [client_spec]
  simp only [Checked.parts_pair, admitted, denied, Bool.false_eq_true, ↓reduceIte]

theorem denial_nonDisclosure (op : Operation) (facts : Checked DomainAuthority.Facts)
    (a b : Checked CoreInput) (denied : DomainAuthority.permitted facts = false) :
    (client op).meaning (.pair facts a) = (client op).meaning (.pair facts b) := by
  rw [current_denial op facts a denied, current_denial op facts b denied]

/-- The baseline resource guard itself is an executable P0 function, not just
    a restated abstract theorem. It does not perform a commit. -/
def fenceImplementation : PureFunction CoreInput Result := compile fenceDecision

def fenceDefinition : Module.Definition (PureFunction CoreInput Result) :=
  ⟨⟨"domain.coordination.fence", 1⟩, fenceImplementation⟩
def fenceSpecification : Module.Specification (PureFunction CoreInput Result) :=
  ⟨fenceDefinition.identity, fun impl => ∀ x,
    impl.meaning x = encodeOutcome (interpret (decodeInput x) fenceDecision)⟩
theorem fenceCertificate : Module.Certificate True fenceSpecification fenceDefinition :=
  ⟨fun _ => compile_spec fenceDecision⟩
def fenceClient : PureFunction CoreInput Result :=
  (Module.importDefinition fenceDefinition fenceSpecification fenceCertificate True.intro).val
theorem fenceClient_spec (x : Checked CoreInput) :
    fenceClient.meaning x = encodeOutcome (interpret (decodeInput x) fenceDecision) :=
  Module.import_sound fenceDefinition fenceSpecification fenceCertificate True.intro x

theorem fenceImplementation_baseline (s : Observation) (r : Coordination.Resource)
    (cluster epoch : String) (revision : Nat)
    (encodeIdentity : String → List Nat)
    (injective : ∀ {a b}, encodeIdentity a = encodeIdentity b → a = b)
    (hc : text s 0 = encodeIdentity cluster) (hrc : text s 6 = encodeIdentity r.cluster)
    (he : text s 7 = encodeIdentity epoch) (hre : text s 8 = encodeIdentity r.epoch)
    (hm : number s 34 = r.maxRevision) (hv : number s 1 = revision) :
    fenceImplementation.meaning (encodeInput s) =
      if cluster = r.cluster ∧ epoch = r.epoch ∧ r.maxRevision ≤ revision then
        encodeOutcome ⟨.resourcePrepared, [revision],
          [encodeIdentity cluster, encodeIdentity epoch, text s 9]⟩
      else encodeOutcome ⟨.lost, [], []⟩ := by
  change (compile fenceDecision).meaning (encodeInput s) = _
  rw [compile_encoded]
  have bridge := baseline_guard_bridge s r cluster epoch revision encodeIdentity
    injective hc hrc he hre hm hv
  by_cases eligible : cluster = r.cluster ∧ epoch = r.epoch ∧ r.maxRevision ≤ revision
  · rw [fenceDecision_accepted s (bridge.mpr eligible), if_pos eligible, hc, he, hv]
  · have rejected : test s fenceTest = false := by
      cases h : test s fenceTest with
      | false => rfl
      | true => exact False.elim (eligible (bridge.mp h))
    rw [fenceDecision_rejected s rejected, if_neg eligible]

/-- A newly committed fence excludes every older token on the actual P0 path.
    The atomic commit establishing maxRevision is a premise, not a lease claim. -/
theorem compiled_newer_rejects_older (s : Observation) (newer older : Nat)
    (maximum : number s 34 = newer) (candidate : number s 1 = older)
    (order : older < newer) :
    fenceImplementation.meaning (encodeInput s) = encodeOutcome ⟨.lost, [], []⟩ := by
  have rejected : test s fenceTest = false := by
    cases h : test s fenceTest with
    | false => rfl
    | true =>
      have le := ((fenceTest_iff s).mp h).2.2
      rw [maximum, candidate] at le
      exact False.elim ((Nat.not_le.mpr order) le)
  exact (compile_encoded fenceDecision s).trans
    (congrArg encodeOutcome (fenceDecision_rejected s rejected))

theorem compiled_wrong_cluster (s : Observation) (wrong : text s 0 ≠ text s 6) :
    fenceImplementation.meaning (encodeInput s) = encodeOutcome ⟨.lost, [], []⟩ := by
  have rejected : test s fenceTest = false := by
    cases h : test s fenceTest with
    | false => rfl
    | true => exact False.elim (wrong ((fenceTest_iff s).mp h).1)
  exact (compile_encoded fenceDecision s).trans
    (congrArg encodeOutcome (fenceDecision_rejected s rejected))

theorem compiled_wrong_epoch (s : Observation) (wrong : text s 7 ≠ text s 8) :
    fenceImplementation.meaning (encodeInput s) = encodeOutcome ⟨.lost, [], []⟩ := by
  have rejected : test s fenceTest = false := by
    cases h : test s fenceTest with
    | false => rfl
    | true => exact False.elim (wrong ((fenceTest_iff s).mp h).2.1)
  exact (compile_encoded fenceDecision s).trans
    (congrArg encodeOutcome (fenceDecision_rejected s rejected))

/- Parent execution entry points:
   coreImplementation case.operation : CoreInput → Result
   input = encodeInput case.input; expected = encodeOutcome case.expected.
   Run every member of CoordinationData.corpus, not a reduced sample.
   client additionally consumes the CURRENT DomainAuthority facts and must be
   checked with permitted, revoked, wrong-role, read-only/write, stale-history,
   missing-current-row and incomplete-source scenarios from that module.
   Theorems above quantify over arbitrary checked inputs; the corpus is native
   integration evidence, not the proof. Authentic current observations, etcd
   linearizability, clock progress/lease expiry, transport, gateway TLS identity,
   source descriptor binding and atomic SQLite transactions are explicit
   external premises, never new axioms or trusted P0 operations. -/

end Ral.DomainCoordination
