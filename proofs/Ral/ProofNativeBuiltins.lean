namespace Ral.ProofNative.Source

/-- The unqualified intrinsic names handled by `Context::call` in the Core backend.
Variant cases and user functions are resolved separately. -/
def builtinNames : List String :=
  ["bytes", "read", "arg", "arg_count", "length", "get", "at", "seq",
   "push", "append", "replace", "append_to", "set_at", "push_to",
   "pop", "truncate", "append_bytes_to", "slice", "equal", "compare",
   "sha256", "write", "host_stderr", "host_read", "host_read_output",
   "host_write_new", "host_mkdir_new", "host_mkdir_parents", "host_run_dir",
   "host_self_sha256", "host_self_path", "host_stamp", "host_source_root",
   "host_output_root", "host_source_path", "host_install_executable",
   "host_run", "fail", "some", "none", "ok", "err"]

private def owned (ty : String) : String :=
  if ty == "Int" || ty == "Bool" then "copy" else "move"

private def byValue (ts : List String) : List (String × String) :=
  ts.map fun t => (t, owned t)

private def seqElement (ty : String) : Option String :=
  if ty.startsWith "Seq[" && ty.endsWith "]" then
    let inner := ((ty.drop 4).dropEnd 1).toString
    if inner.isEmpty then none else some inner
  else none

private def required (id : String) (types args wantedTypes wantedArgs : List String)
    (params : List (String × String)) (result : String) : Except String Signature := do
  unless types == wantedTypes do
    throw s!"{id}: incorrect explicit type arguments; expected {wantedTypes}"
  unless args == wantedArgs do
    throw s!"{id}: incorrect argument types or arity; expected {wantedArgs}"
  return ⟨params, result⟩

private def builtinShape (id : String) (types args : List String) : Except String Signature := do
  match id with
  | "bytes" | "read" =>
    required id types args [] ["Int"] (byValue ["Int"]) "Bytes"
  | "arg" => required id types args [] ["Int", "Int"] (byValue ["Int", "Int"]) "Bytes"
  | "arg_count" => required id types args [] [] [] "Int"
  | "length" =>
    match args with
    | [t] =>
      if t == "Bytes" || (seqElement t).isSome then
        required id types args [] [t] [(t, "implicit")] "Int"
      else throw "length expects Bytes or Seq"
    | _ => throw "length(collection) expected"
  | "get" =>
    required id types args [] ["Bytes", "Int"] [("Bytes", "implicit"), ("Int", "copy")] "Int"
  | "at" =>
    match args with
    | [t, "Int"] =>
      match seqElement t with
      | some element => required id types args [] [t, "Int"] [(t, "implicit"), ("Int", "copy")] element
      | none => throw "at expects Seq"
    | _ => throw "at(seq,index) expected"
  | "seq" =>
    match types with
    | [t] => required id types args [t] ["Int"] (byValue ["Int"]) ("Seq[" ++ t ++ "]")
    | _ => throw "seq[T](cap) expected"
  | "push" =>
    required id types args [] ["Bytes", "Int"] (byValue ["Bytes", "Int"]) "Bytes"
  | "append" =>
    match types with
    | [t] => required id types args [t] ["Seq[" ++ t ++ "]", t] (byValue ["Seq[" ++ t ++ "]", t]) ("Seq[" ++ t ++ "]")
    | _ => throw "append[T](seq,item) expected"
  | "replace" =>
    match types with
    | [t] => required id types args [t] ["Seq[" ++ t ++ "]", "Int", t] (byValue ["Seq[" ++ t ++ "]", "Int", t]) ("Seq[" ++ t ++ "]")
    | _ => throw "replace[T](seq,index,item) expected"
  | "append_to" =>
    match types with
    | [t] => required id types args [t] ["Seq[" ++ t ++ "]", t] [("Seq[" ++ t ++ "]", "exclusive"), (t, owned t)] "Int"
    | _ => throw "append_to[T](&mut seq,item) expected"
  | "set_at" =>
    match types with
    | [t] => required id types args [t] ["Seq[" ++ t ++ "]", "Int", t] [("Seq[" ++ t ++ "]", "exclusive"), ("Int", "copy"), (t, owned t)] "Int"
    | _ => throw "set_at[T](&mut seq,index,item) expected"
  | "push_to" =>
    required id types args [] ["Bytes", "Int"] [("Bytes", "exclusive"), ("Int", "copy")] "Int"
  | "pop" =>
    match types with
    | [t] => required id types args [t] ["Seq[" ++ t ++ "]"] [("Seq[" ++ t ++ "]", "exclusive")] t
    | _ => throw "pop[T](&mut seq) expected"
  | "truncate" =>
    match types with
    | [t] => required id types args [t] ["Seq[" ++ t ++ "]", "Int"] [("Seq[" ++ t ++ "]", "exclusive"), ("Int", "copy")] "Int"
    | _ => throw "truncate[T](&mut seq,length) expected"
  | "append_bytes_to" =>
    required id types args [] ["Bytes", "Bytes", "Int", "Int"]
      [("Bytes", "exclusive"), ("Bytes", "implicit"), ("Int", "copy"), ("Int", "copy")] "Int"
  | "slice" =>
    required id types args [] ["Bytes", "Int", "Int", "Int"]
      [("Bytes", "implicit"), ("Int", "copy"), ("Int", "copy"), ("Int", "copy")] "Bytes"
  | "equal" =>
    required id types args [] ["Bytes", "Bytes"] [("Bytes", "implicit"), ("Bytes", "implicit")] "Bool"
  | "compare" =>
    required id types args [] ["Bytes", "Bytes"] [("Bytes", "implicit"), ("Bytes", "implicit")] "Int"
  | "sha256" =>
    required id types args [] ["Bytes"] [("Bytes", "implicit")] "Bytes"
  | "write" | "host_stderr" | "host_mkdir_new" | "host_mkdir_parents" =>
    required id types args [] ["Bytes"] [("Bytes", "implicit")] "Int"
  | "host_read" | "host_read_output" =>
    required id types args [] ["Bytes", "Int"] [("Bytes", "implicit"), ("Int", "copy")] "Bytes"
  | "host_write_new" =>
    required id types args [] ["Bytes", "Bytes"] [("Bytes", "implicit"), ("Bytes", "implicit")] "Int"
  | "host_run_dir" | "host_source_path" =>
    required id types args [] ["Bytes"] [("Bytes", "implicit")] "Bytes"
  | "host_self_sha256" | "host_self_path" | "host_stamp" | "host_source_root" | "host_output_root" =>
    required id types args [] [] [] "Bytes"
  | "host_install_executable" =>
    required id types args [] ["Bytes", "Bytes"] [("Bytes", "implicit"), ("Bytes", "implicit")] "Int"
  | "host_run" =>
    required id types args [] ["Bytes", "Seq[Bytes]", "Int", "Int"]
      [("Bytes", "implicit"), ("Seq[Bytes]", "implicit"), ("Int", "copy"), ("Int", "copy")] "Process"
  | "fail" =>
    match types with
    | [t] => required id types args [t] ["Bytes"] [("Bytes", "implicit")] t
    | _ => throw "fail[T](bytes) requires explicit result type"
  | "some" =>
    match types with
    | [t] => required id types args [t] [t] [(t, owned t)] ("Option[" ++ t ++ "]")
    | _ => throw "some[T](value) expected"
  | "none" =>
    match types with
    | [t] => required id types args [t] [] [] ("Option[" ++ t ++ "]")
    | _ => throw "none[T]() expected"
  | "ok" =>
    match types with
    | [t, e] => required id types args [t, e] [t] [(t, owned t)] ("Result[" ++ t ++ "," ++ e ++ "]")
    | _ => throw "ok[T,E](value) expected"
  | "err" =>
    match types with
    | [t, e] => required id types args [t, e] [e] [(e, owned e)] ("Result[" ++ t ++ "," ++ e ++ "]")
    | _ => throw "err[T,E](value) expected"
  | _ => throw s!"unknown builtin {id}"

/-- `none` is reserved for ordinary/variant calls. A reserved builtin always
returns an `Except`, including wrong generic/argument arity. `implicit` means
an automatic immutable borrow (explicit `&` is also allowed by the backend). -/
def builtinSig (id : String) (types args : List String) : Option (Except String Signature) :=
  if builtinNames.contains id then
    some <| match builtinShape id types args with
      | .error e => .error e
      | .ok sig =>
        if sig.params.map Prod.fst == args && sig.params.all (fun p => !p.1.isEmpty) then
          .ok sig
        else .error s!"{id}: builtin signature does not type every argument"
  else none

/-- An accepted intrinsic is reserved and has exactly one nonempty type for
*each* actual argument: no wildcard or untyped trailing argument is admitted. -/
theorem builtinSig_sound (id : String) (types args : List String) (sig : Signature)
    (h : builtinSig id types args = some (.ok sig)) :
    builtinNames.contains id = true ∧
      sig.params.map Prod.fst = args ∧ sig.params.all (fun p => !p.1.isEmpty) = true := by
  by_cases hn : id ∈ builtinNames
  · simp only [builtinSig] at h
    cases hs : builtinShape id types args with
    | error e => simp [hs] at h
    | ok s =>
      by_cases hg : (s.params.map Prod.fst == args && s.params.all (fun p => !p.1.isEmpty)) = true
      · simp [hs, hg] at h
        simp at hg
        rcases hg with ⟨htypes, hnonempty⟩
        rcases h with ⟨_, rfl⟩
        exact ⟨by simpa using hn, htypes, by simpa using hnonempty⟩
      · simp [hs, hg] at h
  · simp [builtinSig, hn] at h

end Ral.ProofNative.Source
