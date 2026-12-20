import Ral.DomainRelational
import Ral.DomainCollectionRange
import Ral.LibraryStructuralEquality

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalCollectionExamples

open PureTerm Library SnapshotData DomainCollectionData DomainRelationalData
open Library.StructuralEquality


def fixedOrder (width : Nat) : Order (FixedWord.type width) where
  compare := (FixedWord.client width).val.lessEqual
  le x y := decide (FixedWord.value width x ≤ FixedWord.value width y)
  compare_spec := FixedWord.client_lessEqual_spec width
  transitive := by intro x y z xy yz; simp only [decide_eq_true_eq] at *; omega
  total := by intro x y; simp only [decide_eq_true_eq]; omega


theorem fixedOrder_antisymm (width : Nat) (x y : Checked (FixedWord.type width))
    (xy : (fixedOrder width).le x y = true) (yx : (fixedOrder width).le y x = true) : x = y := by
  have values : FixedWord.value width x = FixedWord.value width y := by
    simp only [fixedOrder, decide_eq_true_eq] at xy yx
    omega
  exact FixedWord.value_injective width x y values

def fixedKeyOrder (width : Nat) : DomainCollection.KeyOrder (FixedWord.type width) where
  toOrder := fixedOrder width
  antisymm := fixedOrder_antisymm width

theorem fixedKeyOrder_order (width : Nat) : (fixedKeyOrder width).toOrder = fixedOrder width := rfl

/-- Source signed collection keys are order-isomorphically encoded as the
    64-bit biased rank n+2^63. VALUES FOR FOLD remain ordinary two's-complement
    SignedWord words: the biased key representation is never summed. -/
abbrev SignedKey := FixedWord.type 64
def key (n : Int) (_valid : -(2^63 : Int) ≤ n ∧ n < 2^63) : Checked SignedKey :=
  FixedWord.ofNat 64 (n + 2^63).toNat

def minusOne : Checked SignedKey := key (-1) (by decide)
def plusTwo : Checked SignedKey := key 2 (by decide)
def plusThree : Checked SignedKey := key 3 (by decide)

def groupedClient := DomainCollection.groupClient (fixedKeyOrder 64) (fixedEquality 64) 5 5 (by decide)
def groupedInput := sequence [plusThree, minusOne, plusThree, plusTwo]
def groupedExpected := Library.optional (some (encodeGroups [(minusOne, 1), (plusTwo, 1), (plusThree, 2)]))

/-- typed-collections.ral Grouped: [-1,2,3,3] -> [(-1,1),(2,1),(3,2)].
    This reduction is about the mathematical model; native execution is a
    separate required corpus case, not asserted by this source declaration. -/
theorem grouped_model : groupModel (fixedOrder 64) (fun a b => decide (a = b)) 5 5
    [plusThree, minusOne, plusThree, plusTwo] = some [(minusOne, 1), (plusTwo, 1), (plusThree, 2)] := by
  decide

theorem grouped_client_law : groupedClient.val.meaning groupedInput = groupedExpected := by
  rw [groupedInput, groupedClient.property.2]
  rw [fixedKeyOrder_order, grouped_model]
  rfl

def signedLiteral (n : Int) (_valid : -(2^63 : Int) ≤ n ∧ n < 2^63) : Checked Binary.word :=
  Binary.encode (FixedWord.decode 64
    (FixedWord.ofNat 64 (if n < 0 then (n + 2^64).toNat else n.toNat)))

def foldInput := sequence [signedLiteral (-5) (by decide),
  signedLiteral 3 (by decide), signedLiteral 1 (by decide)]

/-- Exact production-width words; overflow followed by cancellation must fail. -/
def maxWord := false :: List.replicate 63 true
def oneWord := List.replicate 63 false ++ [true]
def minusOneWord := List.replicate 64 true

theorem paramFold_model : foldWords (some zeroWord)
    [Binary.decode (signedLiteral (-5) (by decide)), Binary.decode (signedLiteral 3 (by decide)),
      Binary.decode (signedLiteral 1 (by decide))] = some minusOneWord := by decide

def paramFoldClient := (DomainCollectionRange.client
  (signedLiteral (-100) (by decide)) (signedLiteral 100 (by decide))).val

theorem paramFold_client_law : paramFoldClient.meaning foldInput =
    .right (signedLiteral (-1) (by decide)) := by
  rw [paramFoldClient, DomainCollectionRange.client_spec]
  decide +kernel

theorem nominal_overflow_then_cancellation :
    DomainCollection.nominalFoldModel
      (Binary.decode (signedLiteral (-100) (by decide)))
      (Binary.decode (signedLiteral 100 (by decide)))
      [Binary.decode (signedLiteral 100 (by decide)), oneWord, minusOneWord] = none := by
  decide +kernel

theorem nominal_overflow_then_cancellation_code :
    paramFoldClient.meaning (sequence
      ([Binary.decode (signedLiteral 100 (by decide)), oneWord, minusOneWord].map Binary.encode)) = .left .unit := by
  rw [paramFoldClient, DomainCollectionRange.client_words, nominal_overflow_then_cancellation]
  rfl

/-- An exact nonempty fold can inhabit a strictly positive nominal range even
    though its mathematical seed is zero. The empty result cannot. -/
theorem positive_exact_fold :
    (DomainCollection.signedFoldRange (signedLiteral 1 (by decide)) (signedLiteral 10 (by decide))).meaning
      (sequence [signedLiteral 5 (by decide)]) = .right (signedLiteral 5 (by decide)) := by
  rw [DomainCollection.signedFoldRange_spec]
  decide +kernel

theorem positive_empty_fold_rejected :
    (DomainCollection.signedFoldRange (signedLiteral 1 (by decide)) (signedLiteral 10 (by decide))).meaning
      (sequence []) = .left .unit := by
  rw [DomainCollection.signedFoldRange_spec]
  decide +kernel

theorem overflow_then_cancellation :
    foldWords (some zeroWord) [maxWord, oneWord, minusOneWord] = none := by decide

theorem overflow_then_cancellation_code :
    DomainCollection.signedFold.meaning
      (sequence ([maxWord, oneWord, minusOneWord].map Binary.encode)) = .left .unit := by
  rw [DomainCollection.signedFold_spec, overflow_then_cancellation]
  rfl

/-- Source collection capacities are declared parameters, not a smaller proof
    fixture profile. These examples use the declarations' actual capacities. -/
theorem output_capacity_rejects : mergeModel (fixedOrder 64).le 0
    [(plusTwo, signedLiteral 4 (by decide))] [(plusTwo, signedLiteral 1 (by decide))] = none := by decide

theorem joined_model : mergeModel (fixedOrder 64).le 5
    [(key 1 (by decide), signedLiteral 3 (by decide)), (plusTwo, signedLiteral 4 (by decide))]
    [(plusTwo, signedLiteral 1 (by decide)), (plusThree, signedLiteral (-1) (by decide))] =
      some [(plusTwo, signedLiteral 4 (by decide), signedLiteral 1 (by decide))] := by decide +kernel

/-- Typed relational declarations copied semantically from typed-relational.ral.
    These Kind tags are eligibility metadata, not erased representations. -/
def documents : Table := ⟨"Documents", [("label", .text), ("detail", .record),
  ("state", .variant), ("price", .decimal), ("amount", .bigint)]⟩
def links : Table := ⟨"Links", [("label", .text), ("payload", .bytes), ("count", .integer)]⟩
def linkEdge : ForeignKey := ⟨"Links", "Documents", [("label", "label")]⟩
def linkQuery : Query := ⟨[], ["a.id", "a.payload", "b.detail", "b.state"], ["a.id"],
  1, .count, .many⟩
theorem link_query_valid : validate links (some documents) [linkEdge] linkQuery = true := by decide +kernel
theorem compound_order_rejected : validate links (some documents) [linkEdge]
    { linkQuery with order := ["b.detail"] } = false := by decide +kernel
theorem compound_sum_rejected : validate links (some documents) [linkEdge]
    { linkQuery with aggregate := .sum "b.detail" } = false := by decide +kernel
theorem undeclared_join_rejected : validate links (some documents) [] linkQuery = false := by decide
theorem zero_page_rejected : validate links (some documents) [linkEdge]
    { linkQuery with limit := 0 } = false := by decide
theorem oversized_page_rejected : validate links (some documents) [linkEdge]
    { linkQuery with limit := 101 } = false := by decide
theorem exact_upper_page : validate links (some documents) [linkEdge]
    { linkQuery with limit := 100 } = true := by decide +kernel

/-- Canonical UTF-8/byte vectors are carried losslessly. UTF-8 validity, source
    byte bounds and compound nominal decoding are external adapter obligations;
    no claim of implementing Text/Bytes/BigInt decoding is made here. -/
abbrev Bytes := Ty.list .nat
abbrev Detail := Ty.product Bytes (.product Bytes (.product .nat .nat))
abbrev State := Ty.sum .unit Detail
abbrev Link := Ty.product (FixedWord.type 63) (.product Bytes Bytes)
abbrev Document := Ty.product (FixedWord.type 63) (.product Bytes (.product Detail State))
abbrev PairRow := Ty.product Link Document
abbrev Projection := Ty.product (FixedWord.type 63) (.product Bytes (.product Detail State))

def bytes (text : String) : Checked Bytes := sequence (text.toUTF8.toList.map fun b => .nat b.toNat)
def detail (label : String) : Checked Detail := .pair (bytes label)
  (.pair (sequence [.nat 0, .nat 255]) (.pair (.nat 2) (.nat 8)))
def firstDetail := detail "café 🐈"
def secondDetail := detail "more"

def labelEquality := sequenceEquality natEquality
def linkLabel : PureFunction Link Bytes := (snd _ _).compose (fst _ _)
def documentLabel : PureFunction Document Bytes := (snd _ _).compose (fst _ _)
def foreignPredicate : PureFunction PairRow .boolean :=
  (fork ((fst _ _).compose linkLabel) ((snd _ _).compose documentLabel)).compose labelEquality.compare

theorem foreignPredicate_exact (link : Checked Link) (document : Checked Document) :
    foreignPredicate.meaning (.pair link document) =
      boolean (decide (link.parts.2.parts.1 = document.parts.2.parts.1)) := by
  simp only [foreignPredicate, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, linkLabel, documentLabel, labelEquality.correct]

def linkRow (id : Nat) (label : String) : Checked Link :=
  .pair (FixedWord.ofNat 63 id) (.pair (bytes label) (sequence [.nat 1, .nat 2]))
def documentRow (id : Nat) (label : String) (payload : Checked Detail) (state : Checked State) : Checked Document :=
  .pair (FixedWord.ofNat 63 id) (.pair (bytes label) (.pair payload state))
def firstLink := linkRow 11 "first"
def secondLink := linkRow 12 "second"
def firstDocument := documentRow 1 "first" firstDetail (.left .unit)
def secondDocument := documentRow 2 "second" secondDetail (.right secondDetail)

def projection : PureFunction PairRow Projection :=
  fork ((fst _ _).compose (fst _ _))
    (fork ((fst _ _).compose ((snd _ _).compose (snd _ _)))
      ((snd _ _).compose ((snd _ _).compose (snd _ _))))

/-- The typed payload is copied exactly, including the Ready variant tag and
    payload. Equality is field equality, not a hash or a lossy numeric surrogate. -/
theorem project_second : projection.meaning (.pair secondLink secondDocument) =
    .pair (FixedWord.ofNat 63 12)
      (.pair (sequence [.nat 1, .nat 2]) (.pair secondDetail (.right secondDetail))) := rfl

theorem typed_foreign_join_model : DomainRelational.joinModel foreignPredicate
    [secondLink, firstLink] [firstDocument, secondDocument] =
      [.pair secondLink secondDocument, .pair firstLink firstDocument] := by
  simp only [DomainRelational.joinModel, DomainRelational.joinOneModel, List.flatMap_cons,
    List.flatMap_nil, List.filter_cons, foreignPredicate_exact, DomainAuthority.truth_boolean]
  decide +kernel

def rootId : PureFunction PairRow (FixedWord.type 63) := (fst _ _).compose (fst _ _)
def joinedId : PureFunction PairRow (FixedWord.type 63) := (snd _ _).compose (fst _ _)

/-- The declared a.id order is followed by the root and joined id tie-breakers.
    Repeating a.id has no semantic effect; b.id still resolves root-id ties. -/
def idPairCompareUsing {row : Ty} {width : Nat}
    (root joined : PureFunction row (FixedWord.type width)) :
    PureFunction (.product row row) .boolean :=
  let a := (fst row row).compose root
  let b := (snd row row).compose root
  choose ((fork a b).compose (FixedWord.client width).val.lessEqual)
    (choose ((fork b a).compose (FixedWord.client width).val.lessEqual)
      ((fork ((fst _ _).compose joined) ((snd _ _).compose joined)).compose
        (FixedWord.client width).val.lessEqual)
      (constant (boolean true))) (constant (boolean false))

theorem idPairCompareUsing_spec {row : Ty} {width : Nat}
    (root joined : PureFunction row (FixedWord.type width)) (a b : Checked row) :
    (idPairCompareUsing root joined).meaning (.pair a b) = boolean (decide
      (FixedWord.value width (root.meaning a) < FixedWord.value width (root.meaning b) ∨
        (FixedWord.value width (root.meaning a) = FixedWord.value width (root.meaning b) ∧
          FixedWord.value width (joined.meaning a) ≤ FixedWord.value width (joined.meaning b)))) := by
  simp only [idPairCompareUsing, choose_spec, PureFunction.compose_meaning, fork_spec,
    fst_spec, snd_spec, Checked.parts_pair, FixedWord.client_lessEqual_spec,
    DomainAuthority.truth_boolean, decide_eq_true_eq, constant_spec]
  by_cases ab : FixedWord.value width (root.meaning a) ≤ FixedWord.value width (root.meaning b)
  · by_cases ba : FixedWord.value width (root.meaning b) ≤ FixedWord.value width (root.meaning a)
    · have equal : FixedWord.value width (root.meaning a) = FixedWord.value width (root.meaning b) := by omega
      simp [ab, ba, equal]
    · have less : FixedWord.value width (root.meaning a) < FixedWord.value width (root.meaning b) := by omega
      simp [ab, ba, less]
  · have rejected : ¬ (FixedWord.value width (root.meaning a) < FixedWord.value width (root.meaning b) ∨
        (FixedWord.value width (root.meaning a) = FixedWord.value width (root.meaning b) ∧
          FixedWord.value width (joined.meaning a) ≤ FixedWord.value width (joined.meaning b))) := by omega
    simp [ab, rejected]

def idPairCompare : PureFunction (.product PairRow PairRow) .boolean :=
  idPairCompareUsing rootId joinedId

def idPairLe (a b : Checked PairRow) : Bool := decide
  (FixedWord.value 63 a.parts.1.parts.1 < FixedWord.value 63 b.parts.1.parts.1 ∨
    (FixedWord.value 63 a.parts.1.parts.1 = FixedWord.value 63 b.parts.1.parts.1 ∧
      FixedWord.value 63 a.parts.2.parts.1 ≤ FixedWord.value 63 b.parts.2.parts.1))

theorem idPairCompare_spec (a b : Checked PairRow) :
    idPairCompare.meaning (.pair a b) = boolean (idPairLe a b) := by
  rw [idPairCompare, idPairCompareUsing_spec]
  simp only [rootId, joinedId, PureFunction.compose_meaning, fst_spec, snd_spec, idPairLe] <;> rfl

def idPairOrder : Order PairRow where
  compare := idPairCompare
  le := idPairLe
  compare_spec := idPairCompare_spec
  transitive := by
    intro a b c ab bc
    simp only [idPairLe, decide_eq_true_eq] at *
    omega
  total := by
    intro a b
    simp only [idPairLe, decide_eq_true_eq]
    omega

def detailValid : PureFunction Detail .boolean :=
  let used := (snd Bytes _).compose ((snd Bytes _).compose (fst .nat .nat))
  let limit := (snd Bytes _).compose ((snd Bytes _).compose (snd .nat .nat))
  conjunction (le used limit) (conjunction (le limit (number 100))
    (conjunction (le ((fst _ _).compose (length .nat)) (number 128))
      (le ((snd _ _).compose ((fst _ _).compose (length .nat))) (number 128))))

def stateValid : PureFunction State .boolean :=
  (cases (ref .zero) (literal (boolean true)) (call detailValid (ref .zero))).toFunction

def joinedValid : PureFunction PairRow .boolean :=
  let payload := (snd Link Document).compose ((snd _ _).compose (snd _ _))
  conjunction (payload.compose ((fst _ _).compose detailValid))
    (payload.compose ((snd _ _).compose stateValid))

/-- This concrete source-derived client covers public Links/Documents label
    joins, nonempty typed projection, both identity tie-breakers, Count and
    compound invariant checks. It deliberately takes a certified per-object
    serializer-size operation: proving serde_json's byte encoding is outside
    this P0 library. The unprojected price/amount fields and canonical source
    decoding must be checked by the full-row ingress adapter. -/
def linkPlan (serializedSize : PureFunction Projection Scalar) : Plan PairRow Projection where
  select := constant (boolean true)
  valid := joinedValid
  project := projection
  sources := constant (sequence [])
  bytes := serializedSize
  order := idPairOrder
  delta := some (constant (Binary.encode oneWord))
  cardinality := .many

def linkClient (serializedSize : PureFunction Projection Scalar) :=
  DomainRelational.joinedMaterialize foreignPredicate (linkPlan serializedSize)

theorem linkClient_contract (serializedSize : PureFunction Projection Scalar) (binding : Checked Binding) :
    (linkClient serializedSize).meaning (.pair binding
      (.pair (sequence [secondLink, firstLink]) (sequence [firstDocument, secondDocument]))) =
      Library.optional (materializeModel (linkPlan serializedSize) binding
        [.pair secondLink secondDocument, .pair firstLink firstDocument]) := by
  rw [linkClient, DomainRelational.joinedMaterialize_spec, typed_foreign_join_model]

/-- Ordinary equality lenses give exact owner/tenant filters, including joined
    tables. A rejected selected row is handled separately by Plan.valid. -/
def ownerTenantFilter (row : Ty) (owner tenant : PureFunction row (FixedWord.type 63))
    (subject tenantId : Checked (FixedWord.type 63)) : PureFunction row .boolean :=
  conjunction ((fork owner (constant subject)).compose (fixedEquality 63).compare)
    ((fork tenant (constant tenantId)).compose (fixedEquality 63).compare)

theorem ownerTenantFilter_spec (owner tenant : PureFunction row (FixedWord.type 63))
    (subject tenantId : Checked (FixedWord.type 63)) (value : Checked row) :
    (ownerTenantFilter row owner tenant subject tenantId).meaning value = boolean
      (decide (owner.meaning value = subject) && decide (tenant.meaning value = tenantId)) := by
  simp only [ownerTenantFilter, conjunction_spec, PureFunction.compose_meaning,
    fork_spec, constant_spec, Equality.correct, DomainAuthority.truth_boolean]

/-- Joined protected rows have two source identities, kept in pair order.
    These are already injectively encoded table+row identities at ingress,
    rather than unchecked hashes. The proof concerns retention and linkage;
    injectivity/authenticity of the ingress identity encoding stays explicit. -/
abbrev ProtectedPair := Ty.product .nat (.product .nat Projection)
def protectedProjection : PureFunction ProtectedPair Projection := (snd _ _).compose (snd _ _)
def protectedSources : PureFunction ProtectedPair (.list .nat) :=
  (sequenceCons (first (ref .zero))
    (sequenceCons (first (second (ref .zero))) (literal (sequence [])))).toFunction

theorem protectedSources_pair (root joined : Nat) (payload : Checked Projection) :
    protectedSources.meaning (.pair (.nat root) (.pair (.nat joined) payload)) =
      sequence [.nat root, .nat joined] := rfl

theorem all_joined_provenance (first second : Checked Projection) :
    (DomainRelational.flatten .nat).meaning
      ((map protectedSources).meaning
        (sequence [.pair (.nat 11) (.pair (.nat 201) first),
          .pair (.nat 12) (.pair (.nat 202) second)])) =
      sequence [.nat 11, .nat 201, .nat 12, .nat 202] := by
  rw [map_spec, DomainRelational.flatten_spec]
  rfl

/-- Requirements for the EXISTING native corpus runner, not a second runner.
    Entries describe observations still needing execution by the integrating agent. -/
def nativeCorpusRequirements : List String := [
  "typed_collections_smoke.py: Grouped, Joined, ParamFold, ParamGroups, ParamSmallGroups, ParamJoin",
  "collection_content_smoke.py: w2-content-overflow-intermediate and symbolic-prefix must reject",
  "typed_relational_smoke.py: link_page count=2, exact Detail/Ready payloads, frozen second page",
  "typed_relational_smoke.py: compound filter equality, canonical Bytes/BigInt rejection, compound order/sum rejection",
  "relational boundary: 1000 rows succeeds, 1001 and more reject (never truncate to success)",
  "relational boundary: limit=1 and 100 succeed; 0 and 101 reject",
  "relational boundary: 8 MiB exact succeeds, next byte rejects; aggregate overflow then cancellation rejects",
  "relational order: equal declared order keys break ties by a.id then b.id; duplicate join pairs retained",
  "relational admission: invalid selected row or joined authority rejects the whole snapshot",
  "collection admission: unsorted/duplicate raw maps reject; OUT exact and OUT+1; count range exact and overflow",
  "Snapshot integration: all provenance, including off-page joined sources, participates in currentAllowed"
]

end Ral.DomainRelationalCollectionExamples
