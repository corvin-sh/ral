namespace Ral.ProofNative.Source

/-- Grammar of the only normalized Rust blocks. Operands are the rendered
subexpressions, not text recovered from a receipt. -/
inductive RustBlock where
  | append (dst item : String)
  | set (dst index item : String)
  | push (dst item : String)
  deriving Repr

def RustBlock.text : RustBlock → String
  | .append dst item => "{ let __pn_dst = " ++ dst ++ "; let __pn_item = " ++ item ++
      "; host::append_to(__pn_dst, __pn_item)? }"
  | .set dst index item => "{ let __pn_dst = " ++ dst ++ "; let __pn_index = " ++ index ++
      "; let __pn_item = " ++ item ++ "; host::set_at(__pn_dst, __pn_index, __pn_item)? }"
  | .push dst item => "{ let __pn_dst = " ++ dst ++ "; let __pn_item = " ++ item ++
      "; host::push_to(__pn_dst, __pn_item)? }"

def lowerBlock (id : String) (args : List String) : Except String RustBlock :=
  match id, args with
  | "append_to", [dst, item] => .ok (.append dst item)
  | "set_at", [dst, index, item] => .ok (.set dst index item)
  | "push_to", [dst, item] => .ok (.push dst item)
  | _, _ => .error s!"invalid normalized mutation {id}"

def renderMutation (id : String) (args : List String) : Except String String :=
  RustBlock.text <$> lowerBlock id args

end Ral.ProofNative.Source
