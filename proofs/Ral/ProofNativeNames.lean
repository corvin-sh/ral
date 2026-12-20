namespace Ral.ProofNative.Source

private def imported (u : UnitSource) (owner : String) : Bool :=
  u.imports.any fun path =>
    ((path.splitOn "/").getLast?.getD "").toLower == (owner ++ ".ral").toLower

/-- The source loader separately checks canonical paths, symlinks, and filename
identity. A path-free closure can check its declared relative imports and names. -/
private def closedImport (units : List UnitSource) (path : String) : Bool :=
  let parts := path.splitOn "/"
  let basename := parts.getLast?.getD ""
  let file := basename.splitOn "."
  !parts.isEmpty &&
    parts.all (fun component => component != "" && component != "." && component != "..") &&
    path.toList.all (fun c =>
      (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
      (c >= '0' && c <= '9') || c == '/' || c == '_' || c == '.' || c == '-') &&
    match file with
    | [moduleName, "ral"] =>
      units.any (fun u => u.owner.toLower == moduleName.toLower)
    | _ => false

private def declaredType (u : UnitSource) (name : String) : Bool :=
  u.records.any (fun p => p.1 == name) || u.variants.any (fun p => p.1 == name)

private def nominalType (units : List UnitSource) (owner name : String) : Bool :=
  match name.splitOn "." with
  | [moduleName, basename] =>
    match units.find? (fun u => u.owner == moduleName),
          units.find? (fun u => u.owner == owner) with
    | some target, some source =>
      declaredType target basename &&
        (if moduleName == owner then true
         else imported source moduleName && target.exports.contains basename)
    | _, _ => false
  | _ => false

/-- Parse a canonical type and return its suffix and directly inline nominal dependencies.
`Seq` is an owning indirection, unlike `Option` and `Result`. -/
private def parseType (units : List UnitSource) (owner : String) : Nat → List Char →
    Option (List Char × List String)
  | 0, _ => none
  | fuel + 1, cs =>
    match cs with
    | 'S'::'e'::'q'::'['::rest => do
        let (tail, _) ← parseType units owner fuel rest
        match tail with
        | ']'::tail => some (tail, [])
        | _ => none
    | 'O'::'p'::'t'::'i'::'o'::'n'::'['::rest => do
        let (tail, deps) ← parseType units owner fuel rest
        match tail with
        | ']'::tail => some (tail, deps)
        | _ => none
    | 'R'::'e'::'s'::'u'::'l'::'t'::'['::rest => do
        let (tail, left) ← parseType units owner fuel rest
        match tail with
        | ','::rest => do
            let (tail, right) ← parseType units owner fuel rest
            match tail with
            | ']'::tail => some (tail, left ++ right)
            | _ => none
        | _ => none
    | _ =>
      let chars := cs.takeWhile (fun c => c != ']' && c != ',')
      let tail := cs.dropWhile (fun c => c != ']' && c != ',')
      let n := String.ofList chars
      if ["Int", "Bool", "Bytes", "Process"].contains n then some (tail, [])
      else if nominalType units owner n then some (tail, [n]) else none

/-- A parser-qualified, fully closed type spelling (no implicit imports). -/
def validType (units : List UnitSource) (owner ty : String) : Bool :=
  match parseType units owner (ty.length + 1) ty.toList with
  | some ([], _) => true
  | _ => false

private def inlineRefs (units : List UnitSource) (owner ty : String) : List String :=
  match parseType units owner (ty.length + 1) ty.toList with
  | some ([], refs) => refs
  | _ => []

private def nameOf (full : String) : String := (full.splitOn ".").getLast?.getD ""
private def ownerOf (full : String) : String := (full.splitOn ".").head?.getD ""

private def successors (units : List UnitSource) (name : String) : List String :=
  match units.find? (fun u => u.owner == ownerOf name) with
  | none => []
  | some u =>
    match u.records.find? (fun p => p.1 == nameOf name) with
    | some (_, fields) => fields.flatMap (fun p => inlineRefs units u.owner p.2)
    | none => match u.variants.find? (fun p => p.1 == nameOf name) with
      | some (_, cases) => cases.flatMap (fun p => p.2.toList.flatMap (inlineRefs units u.owner))
      | none => []

/-- Iterative DFS; `visited` memoizes completed nodes, while `stack` detects
back edges and bounds the active type depth as in the Rust backend. -/
private def acyclicWalk (units : List UnitSource) :
    Nat → List String → List String → List (String × Bool) → Bool
  | 0, _, _, pending => pending.isEmpty
  | _ + 1, _, _, [] => true
  | fuel + 1, stack, visited, (name, closing) :: pending =>
    if closing then
      acyclicWalk units fuel stack.tail (name :: visited) pending
    else if visited.contains name then
      acyclicWalk units fuel stack visited pending
    else if stack.contains name || stack.length >= 128 then
      false
    else
      acyclicWalk units fuel (name :: stack) visited
        ((successors units name).map (fun child => (child, false)) ++
         (name, true) :: pending)

private def acyclicWorld (units : List UnitSource) : Bool :=
  let names := units.flatMap (fun u =>
    (u.records.map Prod.fst ++ u.variants.map Prod.fst).map (qualify u.owner))
  let edges := names.flatMap (successors units)
  acyclicWalk units (2 * names.length + edges.length + 1) [] []
    (names.map (fun name => (name, false)))

private def borrowedOK (p : Parameter) : Bool :=
  if p.access == "shared" then
    p.ty != "Int" && p.ty != "Bool" && p.ty != "Process"
  else if p.access == "exclusive" then
    p.ty != "Int" && p.ty != "Bool" && p.ty != "Process" &&
      !p.ty.startsWith "Option[" && !p.ty.startsWith "Result["
  else p.access == (if p.ty == "Int" || p.ty == "Bool" then "copy" else "move")

private def distinctNames (names : List String) : Bool := decide names.Nodup

private def unitOK (units : List UnitSource) (u : UnitSource) : Bool :=
  let names := u.records.map Prod.fst ++ u.variants.map Prod.fst ++
    u.functions.map Decl.name
  distinctNames names &&
  u.imports.all (closedImport units) &&
  (u.records.map Prod.fst ++ u.variants.map Prod.fst).all
    (fun n => !["Int", "Bool", "Bytes", "Process", "Seq", "Option", "Result"].contains n) &&
  u.exports.all (declaredType u) &&
  u.records.all (fun p => !p.2.isEmpty &&
    distinctNames (p.2.map Prod.fst) &&
    p.2.all (fun field => validType units u.owner field.2)) &&
  u.variants.all (fun p => !p.2.isEmpty &&
    distinctNames (p.2.map Prod.fst) &&
    p.2.all (fun c => c.2.all (validType units u.owner))) &&
  distinctNames (u.functions.map Decl.name) &&
  u.functions.all (fun f =>
    distinctNames (f.params.map Parameter.name) &&
    f.params.all (fun p => validType units u.owner p.ty && borrowedOK p) &&
    validType units u.owner f.result)

private def worldCheck (units : List UnitSource) : Bool :=
  distinctNames (units.map UnitSource.owner) &&
    units.all (unitOK units) &&
    acyclicWorld units &&
    (units.getLast?).any (fun u => u.functions.any (fun f =>
      f.name == "main" && f.isPublic && f.params.isEmpty && f.result == "Int"))

/-- Well-formed path-free module closure, with an executable certificate.
Filesystem identity and symlink safety remain responsibilities of the loader. -/
def WorldOK (units : List UnitSource) : Prop := worldCheck units = true

def certifyWorld (units : List UnitSource) : Except String (PLift (WorldOK units)) :=
  if h : worldCheck units = true then .ok ⟨h⟩
  else .error "invalid module closure, declaration, type, or public main"

def visibleFn (units : List UnitSource) (owner : String)
    (u : UnitSource) (f : Decl) : Prop :=
  u ∈ units ∧ f ∈ u.functions ∧
  (u.owner = owner ∨
    (f.isPublic = true ∧ ∃ source ∈ units, source.owner = owner ∧ imported source u.owner = true))

/-- The selected declaration must be in the requested module, not merely in a
same-spelled transitive dependency. Cross-module calls require a direct import. -/
def resolveFn (units : List UnitSource) (owner id : String) : Except String Decl := do
  let full := qualify owner id
  match full.splitOn "." with
  | [targetName, fnName] =>
    let some target := units.find? (fun u => u.owner == targetName)
      | throw s!"unknown module {targetName}"
    let some f := target.functions.find? (fun d => d.name == fnName)
      | throw s!"unknown function {full}"
    if targetName != owner then
      let some source := units.find? (fun u => u.owner == owner)
        | throw s!"unknown calling module {owner}"
      unless f.isPublic && imported source targetName do
        throw s!"private or unimported function {full}"
    return f
  | _ => throw s!"invalid function name {full}"

private theorem find_mem {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (h : xs.find? p = some x) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.find?] at h
    split at h
    · simp_all
    · exact List.Mem.tail _ (ih h)

private theorem find_key {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (h : xs.find? p = some x) : p x = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.find?] at h
    split at h
    · simp_all
    · exact ih h

private theorem unique_named {α : Type} (key : α → String) (xs : List α)
    (h : (xs.map key).Nodup) (a b : α) (ha : a ∈ xs) (hb : b ∈ xs)
    (heq : key a = key b) : a = b := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · have : key b ∈ xs.map key := List.mem_map.mpr ⟨b, hb', rfl⟩
        exact False.elim (hn.1 (heq ▸ this))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have : key a ∈ xs.map key := List.mem_map.mpr ⟨a, ha', rfl⟩
        exact False.elim (hn.1 (heq.symm ▸ this))
      · exact ih hn.2 a b ha' hb' heq

/-- Successful resolution has an actual visible declaration in the closure;
no second function with the same qualified name can bind differently. -/
theorem resolveFn_sound (units : List UnitSource) (owner id : String) (f : Decl)
    (h : resolveFn units owner id = .ok f) (hw : WorldOK units) :
    ∃ target ∈ units, ∃ name : String,
      (qualify owner id).splitOn "." = [target.owner, name] ∧
      f ∈ target.functions ∧ f.name = name ∧
      visibleFn units owner target f ∧
      (∀ target' ∈ units, ∀ f' ∈ target'.functions,
        target'.owner = target.owner → f'.name = name → target' = target ∧ f' = f) := by
  exact (by
    have hu : (units.map UnitSource.owner).Nodup := by
      have hworld := hw
      unfold WorldOK worldCheck at hworld
      simp only [Bool.and_eq_true] at hworld
      have hh := hworld.1.1.1
      simpa only [distinctNames, decide_eq_true_eq] using hh
    have hunit (u : UnitSource) (hm : u ∈ units) :
        (u.functions.map Decl.name).Nodup := by
      have hworld := hw
      unfold WorldOK worldCheck at hworld
      simp only [Bool.and_eq_true] at hworld
      have all := hworld.1.1.2
      have ok := (List.all_eq_true.mp all) u hm
      simp only [unitOK, Bool.and_eq_true] at ok
      simpa only [distinctNames, decide_eq_true_eq] using ok.1.2
    have finish (target : UnitSource) (name : String) (chosen : Decl)
        (hp : (qualify owner id).splitOn "." = [target.owner, name])
        (ht : target ∈ units) (hf : chosen ∈ target.functions)
        (hn : chosen.name = name)
        (hv : visibleFn units owner target chosen)
        (he : chosen = f) :
        ∃ target ∈ units, ∃ name : String,
          (qualify owner id).splitOn "." = [target.owner, name] ∧
          f ∈ target.functions ∧ f.name = name ∧
          visibleFn units owner target f ∧
          (∀ target' ∈ units, ∀ f' ∈ target'.functions,
            target'.owner = target.owner → f'.name = name → target' = target ∧ f' = f) := by
      subst f
      refine ⟨target, ht, name, hp, hf, hn, hv, ?_⟩
      intro target' hm f' hf' he hn'
      have ht' : target' = target :=
        unique_named UnitSource.owner units hu target' target hm ht he
      subst target'
      exact ⟨rfl, unique_named Decl.name target.functions (hunit target ht)
        f' chosen hf' hf (hn'.trans hn.symm)⟩
    simp only [resolveFn] at h
    split at h
    · rename_i targetName fnName hparts
      split at h
      · rename_i target ht
        split at h
        · rename_i chosen hf
          have htarget := find_mem _ _ _ ht
          have hchosen := find_mem _ _ _ hf
          have howner := find_key _ _ _ ht
          have hname := find_key _ _ _ hf
          have hp : (qualify owner id).splitOn "." = [target.owner, fnName] := by
            simpa [beq_iff_eq.mp howner] using hparts
          have hn : chosen.name = fnName := beq_iff_eq.mp hname
          split at h
          · rename_i hother
            split at h
            · rename_i source hs
              split at h
              · rename_i hvisible
                have hsowner : source.owner = owner :=
                  beq_iff_eq.mp (find_key (fun u : UnitSource => u.owner == owner) units source hs)
                simp only [Bool.and_eq_true] at hvisible
                have hpublic := hvisible.1
                have himport := hvisible.2
                exact finish target fnName chosen hp htarget hchosen hn
                  ⟨htarget, hchosen, Or.inr ⟨hpublic,
                    ⟨source, find_mem _ _ _ hs, hsowner, by simpa [beq_iff_eq.mp howner] using himport⟩⟩⟩
                  (Except.ok.inj h)
              · change Except.error _ = Except.ok f at h
                cases h
            · change Except.error _ = Except.ok f at h
              cases h
          · rename_i hsame
            have heq : target.owner = owner := by
              have : targetName = owner := by simpa using hsame
              exact (beq_iff_eq.mp howner).trans this
            exact finish target fnName chosen hp htarget hchosen hn
              ⟨htarget, hchosen, Or.inl heq⟩ (Except.ok.inj h)
        · simp at h
      · simp at h
    · simp at h
  )

end Ral.ProofNative.Source
