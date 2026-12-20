namespace Ral.ProofNative.Source.Layout

/-- Sizes and alignments measured in bytes in the selected 64-bit build. -/
structure Shape where
  size : Nat
  alignment : Nat
  deriving Repr, DecidableEq

structure Field where
  offset : Nat
  shape : Shape
  deriving Repr, DecidableEq

/-- This predicate treats zero-sized values as valid when their alignment is valid. -/
def valid (s : Shape) : Bool :=
  decide (0 < s.alignment ∧ 2 ^ Nat.log2 s.alignment = s.alignment ∧
    s.size % s.alignment = 0 ∧ s.size ≤ 2 ^ 63 - 1)

/-- Half-open byte ranges; empty fields cannot overlap even at the same offset. -/
def separated (f g : Field) : Prop :=
  f.shape.size = 0 ∨ g.shape.size = 0 ∨
    f.offset + f.shape.size ≤ g.offset ∨ g.offset + g.shape.size ≤ f.offset

instance (f g : Field) : Decidable (separated f g) := by
  unfold separated
  infer_instance

/-- A record's fields need not be in address or source order. -/
def record (s : Shape) (fields : List Field) : Bool :=
  valid s &&
  fields.all (fun f => decide (valid f.shape = true ∧
    f.shape.alignment ∣ s.alignment ∧ f.shape.alignment ∣ f.offset ∧
    f.offset + f.shape.size ≤ s.size)) &&
  decide (fields.Pairwise separated)

/-- A niche can encode a variant without a dedicated tag or payload prefix. -/
def variant (s : Shape) (payloads : List Shape) : Bool :=
  valid s && payloads.all (fun p => decide (valid p = true ∧
    p.alignment ∣ s.alignment ∧ p.size ≤ s.size))

theorem valid_accepted {s : Shape} (h : valid s = true) :
    0 < s.alignment ∧ (∃ k : Nat, s.alignment = 2 ^ k) ∧
      s.alignment ∣ s.size ∧ s.size ≤ 2 ^ 63 - 1 := by
  have ⟨ha, hp, hd, hb⟩ : 0 < s.alignment ∧
      2 ^ Nat.log2 s.alignment = s.alignment ∧
      s.size % s.alignment = 0 ∧ s.size ≤ 2 ^ 63 - 1 := by
    simpa only [valid, decide_eq_true_eq] using h
  exact ⟨ha, ⟨Nat.log2 s.alignment, hp.symm⟩, Nat.dvd_of_mod_eq_zero hd, hb⟩

theorem record_accepted {s : Shape} {fs : List Field} (h : record s fs = true) :
    valid s = true ∧
    (∀ f ∈ fs, valid f.shape = true ∧ f.shape.alignment ∣ s.alignment ∧
      f.shape.alignment ∣ f.offset ∧ f.offset + f.shape.size ≤ s.size) ∧
    fs.Pairwise separated := by
  simp only [record, Bool.and_eq_true] at h
  rcases h with ⟨⟨hs, hf⟩, hp⟩
  refine ⟨hs, ?_, by simpa only [decide_eq_true_eq] using hp⟩
  intro f hmem
  have hf' := List.all_eq_true.mp hf f hmem
  simpa only [decide_eq_true_eq] using hf'

theorem variant_accepted {s : Shape} {ps : List Shape} (h : variant s ps = true) :
    valid s = true ∧
    ∀ p ∈ ps, valid p = true ∧ p.alignment ∣ s.alignment ∧ p.size ≤ s.size := by
  simp only [variant, Bool.and_eq_true] at h
  rcases h with ⟨hs, hp⟩
  refine ⟨hs, ?_⟩
  intro p hmem
  simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hp p hmem)

/-- Field starts and ends stay in their containing array element. -/
theorem array_field_bounds {s : Shape} {fs : List Field} {f : Field}
    (h : record s fs = true) (hf : f ∈ fs) (base i : Nat) :
    base + i * s.size ≤ base + i * s.size + f.offset ∧
    base + i * s.size + f.offset + f.shape.size ≤ base + (i + 1) * s.size := by
  have hf' := (record_accepted h).2.1 f hf
  simp only [Nat.add_mul, Nat.one_mul]
  constructor <;> omega

/-- Relative bounds imply bounds in any allocated array of at least n elements.
    This is about requested logical storage, not Rust Vec's spare capacity. -/
theorem array_field_in_allocation {s : Shape} {fs : List Field} {f : Field}
    (h : record s fs = true) (hf : f ∈ fs) (base i n allocatedBytes : Nat)
    (hi : i < n) (halloc : n * s.size ≤ allocatedBytes) :
    base + i * s.size + f.offset + f.shape.size ≤ base + allocatedBytes := by
  have hb := (array_field_bounds h hf base i).2
  have hmul : (i + 1) * s.size ≤ n * s.size :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- An aligned array base gives an aligned start for every field. -/
theorem array_field_aligned {s : Shape} {fs : List Field} {f : Field}
    (h : record s fs = true) (hf : f ∈ fs) (base i : Nat)
    (hbase : s.alignment ∣ base) :
    f.shape.alignment ∣ base + i * s.size + f.offset := by
  have ⟨hs, hf', _⟩ := record_accepted h
  have hsize := (valid_accepted hs).2.2.1
  have ⟨_, hparent, hoff, _⟩ := hf' f hf
  have hstride : f.shape.alignment ∣ i * s.size := by
    rcases Nat.dvd_trans hparent hsize with ⟨k, hk⟩
    refine ⟨i * k, ?_⟩
    rw [hk]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_trans hparent hbase) hstride) hoff

/-- Two nonempty fields at distinct list positions occupy disjoint half-open
    ranges, regardless of the order of their offsets. -/
theorem record_fields_disjoint {s : Shape} {fs : List Field} {f g : Field}
    (h : record s fs = true) (pre mid post : List Field)
    (hpos : fs = pre ++ f :: mid ++ g :: post)
    (hf : f.shape.size ≠ 0) (hg : g.shape.size ≠ 0) (base i : Nat) :
    base + i * s.size + f.offset + f.shape.size ≤ base + i * s.size + g.offset ∨
    base + i * s.size + g.offset + g.shape.size ≤ base + i * s.size + f.offset := by
  have hp := (record_accepted h).2.2
  rw [hpos] at hp
  have htail : (f :: mid ++ g :: post).Pairwise separated := by
    simpa [List.append_assoc, List.drop_append] using
      (List.Pairwise.drop (i := pre.length) hp)
  have hfg : separated f g :=
    (List.pairwise_cons.mp htail).1 g (by simp)
  rcases hfg with hz | hz | hleft | hright
  · exact False.elim (hf hz)
  · exact False.elim (hg hz)
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Distinct array elements cannot intersect at nonempty field ranges. -/
theorem array_fields_disjoint {s : Shape} {fs : List Field} {f g : Field}
    (h : record s fs = true) (hf : f ∈ fs) (hg : g ∈ fs)
    (base i j : Nat) (hij : i < j) :
    base + i * s.size + f.offset + f.shape.size ≤
      base + j * s.size + g.offset := by
  have hfi := (array_field_bounds h hf base i).2
  have hgj := (array_field_bounds h hg base j).1
  have hstep : i + 1 ≤ j := by omega
  have hmul : (i + 1) * s.size ≤ j * s.size := Nat.mul_le_mul_right _ hstep
  omega

/-- A nested record can be positioned by composing its parent offset with its
    field offset; no assumption about the nested record's source ordering. -/
theorem nested_field_bounds {outer inner : Shape} {outerFields innerFields : List Field}
    {parent child : Field}
    (ho : record outer outerFields = true) (hi : record inner innerFields = true)
    (hp : parent ∈ outerFields) (hc : child ∈ innerFields)
    (hshape : parent.shape = inner) (base i : Nat) :
    base + i * outer.size + parent.offset + child.offset + child.shape.size ≤
      base + (i + 1) * outer.size := by
  have hparent := ((record_accepted ho).2.1 parent hp).2.2.2
  have hchild := ((record_accepted hi).2.1 child hc).2.2.2
  rw [← hshape] at hchild
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- Sibling payload fields stay disjoint after composing a parent offset. -/
theorem nested_fields_disjoint {outer inner : Shape} {innerFields : List Field}
    {f g : Field} (hi : record inner innerFields = true)
    (pre mid post : List Field)
    (hpos : innerFields = pre ++ f :: mid ++ g :: post)
    (hf : f.shape.size ≠ 0) (hg : g.shape.size ≠ 0)
    (base i parentOffset : Nat) :
    base + i * outer.size + parentOffset + f.offset + f.shape.size ≤
      base + i * outer.size + parentOffset + g.offset ∨
    base + i * outer.size + parentOffset + g.offset + g.shape.size ≤
      base + i * outer.size + parentOffset + f.offset := by
  have hsep := record_fields_disjoint hi pre mid post hpos hf hg
    (base + i * outer.size + parentOffset) 0
  simpa only [Nat.zero_mul, Nat.add_zero] using hsep

/-- Nested fields in different elements inherit array-element separation. -/
theorem nested_array_fields_disjoint {outer inner : Shape}
    {outerFields innerFields : List Field} {parent left right : Field}
    (ho : record outer outerFields = true)
    (hi : record inner innerFields = true)
    (hp : parent ∈ outerFields) (hl : left ∈ innerFields)
    (_hr : right ∈ innerFields) (hshape : parent.shape = inner)
    (base i j : Nat) (hij : i < j) :
    base + i * outer.size + parent.offset + left.offset + left.shape.size ≤
      base + j * outer.size + parent.offset + right.offset := by
  have hb := nested_field_bounds ho hi hp hl hshape base i
  have hstart := (array_field_bounds ho hp base j).1
  have hmul : (i + 1) * outer.size ≤ j * outer.size :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem nested_field_aligned {outer inner : Shape} {outerFields innerFields : List Field}
    {parent child : Field}
    (ho : record outer outerFields = true) (hi : record inner innerFields = true)
    (hp : parent ∈ outerFields) (hc : child ∈ innerFields)
    (hshape : parent.shape = inner) (base i : Nat)
    (hbase : outer.alignment ∣ base) :
    child.shape.alignment ∣ base + i * outer.size + parent.offset + child.offset := by
  have houter := (valid_accepted (record_accepted ho).1).2.2.1
  have ⟨_, hpa, hpo, _⟩ := (record_accepted ho).2.1 parent hp
  have ⟨_, hca, hco, _⟩ := (record_accepted hi).2.1 child hc
  rw [hshape] at hpa hpo
  have htrans : child.shape.alignment ∣ outer.alignment := Nat.dvd_trans hca hpa
  have hstep : child.shape.alignment ∣ outer.size := Nat.dvd_trans htrans houter
  have hstride : child.shape.alignment ∣ i * outer.size := by
    rcases hstep with ⟨k, hk⟩
    refine ⟨i * k, ?_⟩
    rw [hk]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_add (Nat.dvd_trans htrans hbase)
    hstride) (Nat.dvd_trans hca hpo)) hco

/-- Each constructor carries the acceptance proof of the containing record.
    Repeated `extend` steps represent arbitrarily deep field paths. -/
inductive Subfield (root : Shape) : Shape → Nat → Prop where
  | self : Subfield root root 0
  | extend {parent offset fields} (path : Subfield root parent offset)
      (accepted : record parent fields = true) (f : Field) (mem : f ∈ fields) :
      Subfield root f.shape (offset + f.offset)

/-- Every descendant remains inside the root's byte range. -/
theorem subfield_bounds {root leaf : Shape} {offset : Nat}
    (path : Subfield root leaf offset) : offset + leaf.size ≤ root.size := by
  induction path with
  | self => simp
  | extend path accepted f mem ih =>
      have hfield := ((record_accepted accepted).2.1 f mem).2.2.2
      omega

/-- Descendant offsets and root alignment are divisible by the descendant's
    alignment; this composition is independent of field declaration order. -/
theorem subfield_alignment {root leaf : Shape} {offset : Nat}
    (path : Subfield root leaf offset) :
    leaf.alignment ∣ root.alignment ∧ leaf.alignment ∣ offset := by
  induction path with
  | self => exact ⟨Nat.dvd_refl _, Nat.dvd_zero _⟩
  | extend path accepted f mem ih =>
      have ⟨_, ha, ho, _⟩ := (record_accepted accepted).2.1 f mem
      exact ⟨Nat.dvd_trans ha ih.1, Nat.dvd_add (Nat.dvd_trans ha ih.2) ho⟩

theorem subfield_array_bounds {root leaf : Shape} {offset : Nat}
    (path : Subfield root leaf offset) (base i : Nat) :
    base + i * root.size + offset + leaf.size ≤
      base + (i + 1) * root.size := by
  have hb := subfield_bounds path
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem subfield_array_aligned {root leaf : Shape} {offset : Nat}
    (path : Subfield root leaf offset) (hroot : valid root = true)
    (base i : Nat) (hbase : root.alignment ∣ base) :
    leaf.alignment ∣ base + i * root.size + offset := by
  have ⟨ha, ho⟩ := subfield_alignment path
  have hsize := (valid_accepted hroot).2.2.1
  have hstep : leaf.alignment ∣ root.size := Nat.dvd_trans ha hsize
  have hstride : leaf.alignment ∣ i * root.size := by
    rcases hstep with ⟨k, hk⟩
    refine ⟨i * k, ?_⟩
    rw [hk]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_trans ha hbase) hstride) ho

theorem subfields_different_elements {root left right : Shape}
    {leftOffset rightOffset : Nat}
    (hl : Subfield root left leftOffset)
    (_hr : Subfield root right rightOffset)
    (base i j : Nat) (hij : i < j) :
    base + i * root.size + leftOffset + left.size ≤
      base + j * root.size + rightOffset := by
  have hb := subfield_array_bounds hl base i
  have hstep : (i + 1) * root.size ≤ j * root.size :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end Ral.ProofNative.Source.Layout
