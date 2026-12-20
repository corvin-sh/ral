import Ral.NativeCode

namespace Ral.Native.Graph

/-- A static block with only zero-based indices at executable child positions. -/
inductive Block where
  | load (index : Nat)
  | literal (value : Value)
  | bind (value body : Nat)
  | successor (value : Nat)
  | pair (first second : Nat)
  | first (value : Nat)
  | second (value : Nat)
  | left (value : Nat)
  | right (value : Nat)
  | cases (value left right : Nat)
  | natFold (count initial body : Nat)
  | roll (value : Nat)
  | unroll (value : Nat)
  | fold (layout : Shape) (value body : Nat)
  | call (function argument : Nat)
  | get (index : Nat)
  | put (index : Nat) (value : Nat)
  | emit (value : Nat)
  | fail (code : Nat)
  deriving DecidableEq, Repr

structure Program where
  nodes : Array Block
  root : Nat
  deriving DecidableEq, Repr

/-- Structural payload hashes preserve the equality laws without rendering text. -/
private def hashValue : Value → UInt64
  | .unit => 1
  | .nat n => mixHash 2 (hash n)
  | .left x => mixHash 3 (hashValue x)
  | .right x => mixHash 4 (hashValue x)
  | .pair x y => mixHash (mixHash 5 (hashValue x)) (hashValue y)
  | .roll x => mixHash 6 (hashValue x)

private def hashShape : Shape → UInt64
  | .constant => 1
  | .recursive => 2
  | .sum x y => mixHash (mixHash 3 (hashShape x)) (hashShape y)
  | .product x y => mixHash (mixHash 4 (hashShape x)) (hashShape y)

/-- Hashes only compact child IDs and scalar payloads; structural equality
still disambiguates collisions. No expanded Code subtree is hashed. -/
instance : Hashable Block := ⟨fun
  | .load i => mixHash 1 (hash i)
  | .literal v => mixHash 2 (hashValue v)
  | .bind a b => mixHash (mixHash 3 (hash a)) (hash b)
  | .successor a => mixHash 4 (hash a)
  | .pair a b => mixHash (mixHash 5 (hash a)) (hash b)
  | .first a => mixHash 6 (hash a)
  | .second a => mixHash 7 (hash a)
  | .left a => mixHash 8 (hash a)
  | .right a => mixHash 9 (hash a)
  | .cases a b c => mixHash (mixHash (mixHash 10 (hash a)) (hash b)) (hash c)
  | .natFold a b c => mixHash (mixHash (mixHash 11 (hash a)) (hash b)) (hash c)
  | .roll a => mixHash 12 (hash a)
  | .unroll a => mixHash 13 (hash a)
  | .fold layout a b =>
      mixHash (mixHash (mixHash 14 (hashShape layout)) (hash a)) (hash b)
  | .call a b => mixHash (mixHash 15 (hash a)) (hash b)
  | .get i => mixHash 16 (hash i)
  | .put i a => mixHash (mixHash 17 (hash i)) (hash a)
  | .emit a => mixHash 18 (hash a)
  | .fail i => mixHash 19 (hash i)⟩

/-- Resolve child indices against the already decoded prefix. -/
def Block.resolve (codes : Array Code) : Block → Option Code
  | .load i => some (.load i)
  | .literal v => some (.literal v)
  | .bind a b => .bind <$> codes[a]? <*> codes[b]?
  | .successor a => .successor <$> codes[a]?
  | .pair a b => .pair <$> codes[a]? <*> codes[b]?
  | .first a => .first <$> codes[a]?
  | .second a => .second <$> codes[a]?
  | .left a => .left <$> codes[a]?
  | .right a => .right <$> codes[a]?
  | .cases a b c => .cases <$> codes[a]? <*> codes[b]? <*> codes[c]?
  | .natFold a b c => .natFold <$> codes[a]? <*> codes[b]? <*> codes[c]?
  | .roll a => .roll <$> codes[a]?
  | .unroll a => .unroll <$> codes[a]?
  | .fold layout a b => .fold layout <$> codes[a]? <*> codes[b]?
  | .call a b => .call <$> codes[a]? <*> codes[b]?
  | .get i => some (.get i)
  | .put i a => .put i <$> codes[a]?
  | .emit a => .emit <$> codes[a]?
  | .fail n => some (.fail n)

/-- Ordered construction rejects each forward or missing reference at the first
block that uses it. A missing root is rejected as well. -/
def decodeNodes (nodes : Array Block) : Option (Array Code) :=
  nodes.foldlM (fun codes block => (codes.push ·) <$> block.resolve codes) #[]

private theorem decodeNodes_push (nodes : Array Block) (block : Block) :
    decodeNodes (nodes.push block) =
      decodeNodes nodes >>= fun codes => (codes.push ·) <$> block.resolve codes := by
  simp [decodeNodes, Array.foldlM_push]

def decode (program : Program) : Option Code := do
  let codes ← decodeNodes program.nodes
  codes[program.root]?

private structure State where
  nodes : Array Block := #[]
  memo : Std.HashMap Block Nat := ∅

/-- Semantic witness computed only in proofs, never accumulated by compilation. -/
private def State.codes (s : State) : Array Code :=
  (decodeNodes s.nodes).getD #[]

private def State.Good (s : State) : Prop :=
  decodeNodes s.nodes = some s.codes ∧
  s.nodes.size = s.codes.size ∧
  (∀ (b : Block) (i : Nat), s.memo.get? b = some i →
    ∃ code, s.codes[i]? = some code ∧ b.resolve s.codes = some code)
private def State.Preserves (s t : State) : Prop :=
  ∀ (i : Nat) (code : Code), s.codes[i]? = some code → t.codes[i]? = some code
private theorem preserves_refl (s : State) : s.Preserves s :=
  fun _ _ h => h

private theorem preserves_trans {s t u : State} (hst : s.Preserves t)
    (htu : t.Preserves u) : s.Preserves u :=
  fun i code h => htu i code (hst i code h)


private theorem get_push_old {xs : Array α} {i : Nat} {x : α} (h : xs[i]? = some x) (y : α) :
    (xs.push y)[i]? = some x := by
  have hi : i < xs.size := (Array.getElem?_eq_some_iff).mp h |>.1
  simpa [Array.getElem?_push, Nat.ne_of_lt hi] using h

private theorem unary_push (f : Code → Code) {xs : Array Code} {i : Nat}
    {result : Code} (h : (f <$> xs[i]?) = some result) (new : Code) :
    (f <$> (xs.push new)[i]?) = some result := by
  cases hi : xs[i]? with
  | none => simp [hi] at h
  | some x =>
    rw [get_push_old hi new]
    simpa [hi] using h

private theorem binary_push (f : Code → Code → Code) {xs : Array Code}
    {i j : Nat} {result : Code}
    (h : (f <$> xs[i]? <*> xs[j]?) = some result) (new : Code) :
    (f <$> (xs.push new)[i]? <*> (xs.push new)[j]?) = some result := by
  cases hi : xs[i]? with
  | none =>
    simp only [hi] at h
    change (none : Option Code) = some result at h
    cases h
  | some x =>
    cases hj : xs[j]? with
    | none =>
      simp only [hi, hj] at h
      change (none : Option Code) = some result at h
      cases h
    | some y =>
      rw [get_push_old hi new, get_push_old hj new]
      simpa only [hi, hj] using h

private theorem ternary_push (f : Code → Code → Code → Code) {xs : Array Code}
    {i j k : Nat} {result : Code}
    (h : (f <$> xs[i]? <*> xs[j]? <*> xs[k]?) = some result) (new : Code) :
    (f <$> (xs.push new)[i]? <*> (xs.push new)[j]? <*>
      (xs.push new)[k]?) = some result := by
  cases hi : xs[i]? with
  | none =>
    simp only [hi] at h
    change (none : Option Code) = some result at h
    cases h
  | some x =>
    cases hj : xs[j]? with
    | none =>
      simp only [hi, hj] at h
      change (none : Option Code) = some result at h
      cases h
    | some y =>
      cases hk : xs[k]? with
      | none =>
        simp only [hi, hj, hk] at h
        change (none : Option Code) = some result at h
        cases h
      | some z =>
        rw [get_push_old hi new, get_push_old hj new, get_push_old hk new]
        simpa only [hi, hj, hk] using h

private theorem resolve_push {xs : Array Code} {b : Block} {code : Code}
    (h : b.resolve xs = some code) (new : Code) :
    b.resolve (xs.push new) = some code := by
  cases b with
  | load _ => exact h
  | literal _ => exact h
  | bind _ _ => exact binary_push .bind h new
  | successor _ => exact unary_push .successor h new
  | pair _ _ => exact binary_push .pair h new
  | first _ => exact unary_push .first h new
  | second _ => exact unary_push .second h new
  | left _ => exact unary_push .left h new
  | right _ => exact unary_push .right h new
  | cases _ _ _ => exact ternary_push .cases h new
  | natFold _ _ _ => exact ternary_push .natFold h new
  | roll _ => exact unary_push .roll h new
  | unroll _ => exact unary_push .unroll h new
  | fold layout _ _ => exact binary_push (.fold layout) h new
  | call _ _ => exact binary_push .call h new
  | get _ => exact h
  | put i _ => exact unary_push (.put i) h new
  | emit _ => exact unary_push .emit h new
  | fail _ => exact h

private theorem empty_good : State.Good {} := by
  refine ⟨rfl, rfl, ?_⟩
  intro b i h
  simp at h

/-- Interning is collision-safe: memoized hits use structural Block equality.
Fresh blocks are appended after their children. -/
private def intern (s : State) (block : Block) : Nat × State :=
  match s.memo.get? block with
  | some i => (i, s)
  | none =>
    let i := s.nodes.size
    (i, { nodes := s.nodes.push block
          memo := s.memo.insert block i })

private theorem intern_good (s : State) (h : s.Good) (b : Block) (code : Code)
    (hb : b.resolve s.codes = some code) :
    let (i, t) := intern s b
    t.Good ∧ t.codes[i]? = some code ∧ s.Preserves t := by
  rcases h with ⟨hnodes, hsize, hmemo⟩
  unfold intern
  cases hlookup : s.memo.get? b with
  | some i =>
    obtain ⟨found, hfound, hresolve⟩ := hmemo b i hlookup
    have heq : found = code := Option.some.inj (hresolve.symm.trans hb)
    subst found
    exact ⟨⟨hnodes, hsize, hmemo⟩, hfound, preserves_refl s⟩
  | none =>
    let t : State := { nodes := s.nodes.push b, memo := s.memo.insert b s.nodes.size }
    have hdecoded : decodeNodes t.nodes = some (s.codes.push code) := by
      simp only [t, decodeNodes_push, hnodes]
      simp [hb]
    have hcodes : t.codes = s.codes.push code := by
      simp [State.codes, hdecoded]
    change t.Good ∧ t.codes[s.nodes.size]? = some code ∧ s.Preserves t
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hcodes]; exact hdecoded
    · rw [hcodes]
      simp [t, hsize]
    · intro b' i' hi'
      rw [show t.memo = s.memo.insert b s.nodes.size from rfl,
        Std.HashMap.get?_insert] at hi'
      split at hi'
      · have heq : b = b' := eq_of_beq (by assumption)
        subst b'
        cases hi'
        exact ⟨code, by simp [hcodes, hsize],
          by rw [hcodes]; exact resolve_push hb code⟩
      · obtain ⟨prior, hprior, hresolve⟩ := hmemo b' i' hi'
        exact ⟨prior, by rw [hcodes]; exact get_push_old hprior code,
          by rw [hcodes]; exact resolve_push hresolve code⟩
    · simp [hcodes, hsize]
    · intro i x hx
      rw [hcodes]
      exact get_push_old hx code

/-- Recursive postorder traversal. The table is keyed by compact child IDs. -/
private def compileInto : Code → State → Nat × State
  | .load i, s => intern s (.load i)
  | .literal v, s => intern s (.literal v)
  | .bind a b, s =>
      let (ia, s) := compileInto a s
      let (ib, s) := compileInto b s
      intern s (.bind ia ib)
  | .successor a, s =>
      let (ia, s) := compileInto a s
      intern s (.successor ia)
  | .pair a b, s =>
      let (ia, s) := compileInto a s
      let (ib, s) := compileInto b s
      intern s (.pair ia ib)
  | .first a, s =>
      let (ia, s) := compileInto a s
      intern s (.first ia)
  | .second a, s =>
      let (ia, s) := compileInto a s
      intern s (.second ia)
  | .left a, s =>
      let (ia, s) := compileInto a s
      intern s (.left ia)
  | .right a, s =>
      let (ia, s) := compileInto a s
      intern s (.right ia)
  | .cases a b c, s =>
      let (ia, s) := compileInto a s
      let (ib, s) := compileInto b s
      let (ic, s) := compileInto c s
      intern s (.cases ia ib ic)
  | .natFold a b c, s =>
      let (ia, s) := compileInto a s
      let (ib, s) := compileInto b s
      let (ic, s) := compileInto c s
      intern s (.natFold ia ib ic)
  | .roll a, s =>
      let (ia, s) := compileInto a s
      intern s (.roll ia)
  | .unroll a, s =>
      let (ia, s) := compileInto a s
      intern s (.unroll ia)
  | .fold layout a b, s =>
      let (ia, s) := compileInto a s
      let (ib, s) := compileInto b s
      intern s (.fold layout ia ib)
  | .call a b, s =>
      let (ia, s) := compileInto a s
      let (ib, s) := compileInto b s
      intern s (.call ia ib)
  | .get i, s => intern s (.get i)
  | .put i a, s =>
      let (ia, s) := compileInto a s
      intern s (.put i ia)
  | .emit a, s =>
      let (ia, s) := compileInto a s
      intern s (.emit ia)
  | .fail i, s => intern s (.fail i)

private def Certified (code : Code) (s : State) : Prop :=
  let (i, t) := compileInto code s
  t.Good ∧ t.codes[i]? = some code ∧ s.Preserves t

private theorem unary_good (a : Code) (s : State) (h : s.Good)
    (ih : ∀ s, s.Good → Certified a s)
    (mkBlock : Nat → Block) (mkCode : Code → Code)
    (hresolve : ∀ xs ia, xs[ia]? = some a →
      (mkBlock ia).resolve xs = some (mkCode a)) :
    let (ia, sa) := compileInto a s
    let (i, t) := intern sa (mkBlock ia)
    t.Good ∧ t.codes[i]? = some (mkCode a) ∧ s.Preserves t := by
  cases hstep : compileInto a s with
  | mk ia sa =>
    simp only [hstep]
    have hcert := ih s h
    simp only [Certified, hstep] at hcert
    obtain ⟨ha, hia, hsa⟩ := hcert
    cases hfinal : intern sa (mkBlock ia) with
    | mk i t =>
      simp only [hfinal]
      have hgood :=
        intern_good sa ha (mkBlock ia) (mkCode a) (hresolve sa.codes ia hia)
      simp only [hfinal] at hgood
      obtain ⟨hb, hib, hsb⟩ := hgood
      exact ⟨hb, hib, preserves_trans hsa hsb⟩

private theorem binary_good (a b : Code) (s : State) (h : s.Good)
    (iha : ∀ s, s.Good → Certified a s)
    (ihb : ∀ s, s.Good → Certified b s)
    (mkBlock : Nat → Nat → Block) (mkCode : Code → Code → Code)
    (hresolve : ∀ xs ia ib, xs[ia]? = some a → xs[ib]? = some b →
      (mkBlock ia ib).resolve xs = some (mkCode a b)) :
    let (ia, sa) := compileInto a s
    let (ib, sb) := compileInto b sa
    let (i, t) := intern sb (mkBlock ia ib)
    t.Good ∧ t.codes[i]? = some (mkCode a b) ∧ s.Preserves t := by
  cases hstepa : compileInto a s with
  | mk ia sa =>
    cases hstepb : compileInto b sa with
    | mk ib sb =>
      simp only [hstepa, hstepb]
      have hcertA := iha s h
      simp only [Certified, hstepa] at hcertA
      obtain ⟨ha, hia, hsa⟩ := hcertA
      have hcertB := ihb sa ha
      simp only [Certified, hstepb] at hcertB
      obtain ⟨hb, hib, hsb⟩ := hcertB
      cases hfinal : intern sb (mkBlock ia ib) with
      | mk i t =>
        simp only [hfinal]
        have hgood := intern_good sb hb (mkBlock ia ib) (mkCode a b)
          (hresolve sb.codes ia ib (hsb ia a hia) hib)
        simp only [hfinal] at hgood
        obtain ⟨hc, hic, hsc⟩ := hgood
        exact ⟨hc, hic, preserves_trans hsa (preserves_trans hsb hsc)⟩

private theorem ternary_good (a b c : Code) (s : State) (h : s.Good)
    (iha : ∀ s, s.Good → Certified a s)
    (ihb : ∀ s, s.Good → Certified b s)
    (ihc : ∀ s, s.Good → Certified c s)
    (mkBlock : Nat → Nat → Nat → Block) (mkCode : Code → Code → Code → Code)
    (hresolve : ∀ xs ia ib ic,
      xs[ia]? = some a → xs[ib]? = some b → xs[ic]? = some c →
      (mkBlock ia ib ic).resolve xs = some (mkCode a b c)) :
    let (ia, sa) := compileInto a s
    let (ib, sb) := compileInto b sa
    let (ic, sc) := compileInto c sb
    let (i, t) := intern sc (mkBlock ia ib ic)
    t.Good ∧ t.codes[i]? = some (mkCode a b c) ∧ s.Preserves t := by
  cases hstepa : compileInto a s with
  | mk ia sa =>
    cases hstepb : compileInto b sa with
    | mk ib sb =>
      cases hstepc : compileInto c sb with
      | mk ic sc =>
        simp only [hstepa, hstepb, hstepc]
        have hcertA := iha s h
        simp only [Certified, hstepa] at hcertA
        obtain ⟨ha, hia, hsa⟩ := hcertA
        have hcertB := ihb sa ha
        simp only [Certified, hstepb] at hcertB
        obtain ⟨hb, hib, hsb⟩ := hcertB
        have hcertC := ihc sb hb
        simp only [Certified, hstepc] at hcertC
        obtain ⟨hc, hic, hsc⟩ := hcertC
        cases hfinal : intern sc (mkBlock ia ib ic) with
        | mk i t =>
          simp only [hfinal]
          have hgood := intern_good sc hc (mkBlock ia ib ic) (mkCode a b c)
            (hresolve sc.codes ia ib ic (hsc ia a (hsb ia a hia))
              (hsc ib b hib) hic)
          simp only [hfinal] at hgood
          obtain ⟨hd, hid, hsd⟩ := hgood
          exact ⟨hd, hid, preserves_trans hsa
            (preserves_trans hsb (preserves_trans hsc hsd))⟩

private theorem compileInto_good (code : Code) (s : State) (h : s.Good) :
    Certified code s := by
  induction code generalizing s with
  | load i => exact intern_good s h _ _ rfl
  | literal v => exact intern_good s h _ _ rfl
  | bind a b iha ihb =>
    exact binary_good a b s h iha ihb .bind .bind
      (by intros; simp_all [Block.resolve]; rfl)
  | successor a ih =>
    exact unary_good a s h ih .successor .successor
      (by intros; simp_all [Block.resolve])
  | pair a b iha ihb =>
    exact binary_good a b s h iha ihb .pair .pair
      (by intros; simp_all [Block.resolve]; rfl)
  | first a ih =>
    exact unary_good a s h ih .first .first
      (by intros; simp_all [Block.resolve])
  | second a ih =>
    exact unary_good a s h ih .second .second
      (by intros; simp_all [Block.resolve])
  | left a ih =>
    exact unary_good a s h ih .left .left
      (by intros; simp_all [Block.resolve])
  | right a ih =>
    exact unary_good a s h ih .right .right
      (by intros; simp_all [Block.resolve])
  | cases a b c iha ihb ihc =>
    exact ternary_good a b c s h iha ihb ihc .cases .cases
      (by intros; simp_all [Block.resolve]; rfl)
  | natFold a b c iha ihb ihc =>
    exact ternary_good a b c s h iha ihb ihc .natFold .natFold
      (by intros; simp_all [Block.resolve]; rfl)
  | roll a ih =>
    exact unary_good a s h ih .roll .roll
      (by intros; simp_all [Block.resolve])
  | unroll a ih =>
    exact unary_good a s h ih .unroll .unroll
      (by intros; simp_all [Block.resolve])
  | fold layout a b iha ihb =>
    exact binary_good a b s h iha ihb (.fold layout) (.fold layout)
      (by intros; simp_all [Block.resolve]; rfl)
  | call a b iha ihb =>
    exact binary_good a b s h iha ihb .call .call
      (by intros; simp_all [Block.resolve]; rfl)
  | get i => exact intern_good s h _ _ rfl
  | put i a ih =>
    exact unary_good a s h ih (.put i) (.put i)
      (by intros; simp_all [Block.resolve])
  | emit a ih =>
    exact unary_good a s h ih .emit .emit
      (by intros; simp_all [Block.resolve])
  | fail i => exact intern_good s h _ _ rfl

/-- Stable, first-occurrence postorder IDs; identical blocks share one ID. -/
def compile (code : Code) : Program :=
  let (root, result) := compileInto code {}
  { nodes := result.nodes, root }

/-- The emitted node order admits an incremental decode, and its root is bound.
Since `decodeNodes` resolves each block against the preceding prefix only, this
also certifies all child references are backward references. -/
theorem compile_topological (code : Code) :
    ∃ codes, decodeNodes (compile code).nodes = some codes ∧
      codes[(compile code).root]? = some code := by
  cases hstep : compileInto code {} with
  | mk root result =>
    have hcert := compileInto_good code {} empty_good
    simp only [Certified, hstep] at hcert
    obtain ⟨h, hroot, _⟩ := hcert
    exact ⟨result.codes, by simpa [compile, hstep] using h.1,
      by simpa [compile, hstep] using hroot⟩

/-- No unproved substitution: the decoded graph is exactly the original Code. -/
theorem decode_compile (code : Code) : decode (compile code) = some code := by
  obtain ⟨codes, hnodes, hroot⟩ := compile_topological code
  simpa [decode, hnodes] using hroot

end Ral.Native.Graph
