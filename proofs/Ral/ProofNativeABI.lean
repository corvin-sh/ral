namespace Ral.ProofNative.Source.ABI

/-- The compiler supplies sizes, alignments and declaration-order offsets,
not a claim about their validity or a list of the expected source types. -/
abbrev Rows := List (String × List Nat)

private def sequenceTypes : Nat → Tree → Except String (List String)
  | 0, _ => .error "layout: syntax depth"
  | fuel+1, t => do
    let rest := (← (children t).mapM (sequenceTypes fuel)).flatten
    match t with
    | .call "seq" _ [ty] _ => return rustType ty :: rest
    | _ => return rest

private def required (units : List UnitSource) : Except String (List String) := do
  let mut names := ["i64","bool","host::Buffer<u8>","host::Process"]
  for u in units do
    for (n,fields) in u.records do
      names := rustType (qualify u.owner n) :: fields.map (fun x => rustType x.2) ++ names
    for (n,cases) in u.variants do
      names := rustType (qualify u.owner n) :: (cases.filterMap Prod.snd).map rustType ++ names
    for d in u.functions do
      names := (← sequenceTypes 4096 d.body) ++ names
  return names.eraseDups

private def lookup (table : Storage.Table) (name : String) : Except String Layout.Shape := do
  let some shape := table.lookup name | throw s!"layout: missing {name}"
  return shape

private def checkRecord (table : Storage.Table) (rows : Rows) (name : String)
    (fields : List (String × String)) : Except String Unit := do
  let parent ← lookup table name
  let some (_ :: _ :: offsets) := rows.lookup name | throw s!"layout: missing record {name}"
  unless offsets.length == fields.length do throw s!"layout: wrong field count for {name}"
  let children ← (offsets.zip fields).mapM fun (offset,_,ty) => do
    return (⟨offset,← lookup table (rustType ty)⟩ : Layout.Field)
  unless Layout.record parent children do throw s!"layout: invalid record {name}"

private def decode (row : String × List Nat) : Except String (String × Layout.Shape) := do
  let size :: alignment :: _ := row.2 | throw s!"layout: malformed row {row.1}"
  let shape : Layout.Shape := ⟨size,alignment⟩
  unless Layout.valid shape do throw s!"layout: invalid size or alignment for {row.1}"
  return (row.1,shape)

def check (units : List UnitSource) (rows : Rows) : Except String Storage.Table := do
  let wanted ← required units
  let keys := rows.map Prod.fst
  unless keys.length == wanted.length && keys.Nodup && wanted.all keys.contains do
    throw "layout: incomplete, extra or duplicate type"
  let table ← rows.mapM decode
  unless (← lookup table "i64").size == 8 && (← lookup table "bool") == ⟨1,1⟩ do
    throw "layout: incompatible scalar ABI"
  let mut records := []
  for u in units do
    for (name,fields) in u.records do
      let key := rustType (qualify u.owner name)
      checkRecord table rows key fields
      records := key :: records
    for (name,cases) in u.variants do
      let key := rustType (qualify u.owner name)
      let payloads ← (cases.filterMap Prod.snd).mapM fun ty => lookup table (rustType ty)
      unless Layout.variant (← lookup table key) payloads do throw s!"layout: invalid variant {key}"
  for (key,values) in rows do
    if !records.contains key && values.length != 2 then throw s!"layout: extra offsets for {key}"
  return table

end Ral.ProofNative.Source.ABI
