namespace Ral.ProofNative.Source

private def byte (b : ByteArray) (i : Nat) : UInt8 := (b[i]?).getD 0

private def letter (c : UInt8) : Bool :=
  (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 95

private def digit (c : UInt8) : Bool := c >= 48 && c <= 57

private def identRest (c : UInt8) : Bool := letter c || digit c

private def punctuation (c : UInt8) : Bool :=
  c == 40 || c == 41 || c == 123 || c == 125 || c == 91 || c == 93 ||
  c == 58 || c == 59 || c == 44 || c == 46 || c == 43 || c == 45 ||
  c == 42 || c == 47 || c == 37 || c == 33 || c == 61 || c == 60 ||
  c == 62 || c == 38 || c == 124

private def pair (c d : UInt8) : Bool :=
  (c == 45 && d == 62) || (c == 61 && (d == 62 || d == 61)) ||
  (c == 33 && d == 61) || (c == 60 && d == 61) ||
  (c == 62 && d == 61) || (c == 38 && d == 38) ||
  (c == 124 && d == 124) || (c == 46 && d == 46)

private def message (line : Nat) (reason : String) : String :=
  s!"line {line}: {reason}"

private def rawText (b : ByteArray) (start stop : Nat) : String :=
  -- Identifiers, numbers and punctuation contain ASCII only.
  (String.fromUTF8? (b.extract start stop)).getD ""

/-- One step records both its input interval and its (optional) output.
The intervals are essential: trivia is not silently discarded in the coverage proof. -/
private structure LexStep where
  stop : Nat
  line : Nat
  token : Option Token

private def nextStep (b : ByteArray) (start line : Nat) : Except String LexStep := Id.run do
  let c := byte b start
  if c == 32 || c == 9 || c == 13 then
    return .ok ⟨start + 1, line, none⟩
  if c == 10 then
    return .ok ⟨start + 1, line + 1, none⟩
  if c == 47 && byte b (start + 1) == 47 && start + 1 < b.size then
    let mut i := start + 2
    for j in [start + 2 : b.size] do
      if byte b j == 10 then break
      i := j + 1
    return .ok ⟨i, line, none⟩
  if letter c then
    let mut i := start + 1
    for j in [start + 1 : b.size] do
      if !identRest (byte b j) then break
      i := j + 1
    return .ok ⟨i, line, some ⟨rawText b start i, line, 1⟩⟩
  if digit c then
    let mut i := start + 1
    for j in [start + 1 : b.size] do
      if !digit (byte b j) then break
      i := j + 1
    return .ok ⟨i, line, some ⟨rawText b start i, line, 2⟩⟩
  if c == 34 then
    let mut i := start + 1
    let mut bytes := ByteArray.empty
    let mut closed := false
    for _ in [start + 1 : b.size] do
      if i >= b.size then break
      let d := byte b i
      if d == 34 then
        i := i + 1
        closed := true
        break
      if d == 10 then
        return .error (message line "newline in string")
      if d == 92 then
        i := i + 1
        if i >= b.size then
          return .error (message line "unterminated escape")
        let e := byte b i
        let decoded ← if e == 110 then pure (10 : UInt8)
          else if e == 114 then pure 13
          else if e == 116 then pure 9
          else if e == 34 then pure 34
          else if e == 92 then pure 92
          else return .error (message line "invalid escape")
        bytes := bytes.push decoded
        i := i + 1
      else
        bytes := bytes.push d
        i := i + 1
    if !closed then
      return .error (message line "unterminated string")
    match String.fromUTF8? bytes with
    | none => return .error (message line "invalid UTF-8 literal")
    | some text => return .ok ⟨i, line, some ⟨text, line, 3⟩⟩
  if punctuation c then
    let stop := if start + 1 < b.size && pair c (byte b (start + 1))
      then start + 2 else start + 1
    if c == 124 && stop == start + 1 then
      return .error (message line "incomplete operator")
    return .ok ⟨stop, line, some ⟨rawText b start stop, line, 0⟩⟩
  return .error (message line "unexpected character")

private def triviaSpan (b : ByteArray) (i j : Nat) : Bool :=
  let c := byte b i
  (j == i + 1 && (c == 32 || c == 9 || c == 13 || c == 10)) ||
    (i + 1 < b.size && c == 47 && byte b (i + 1) == 47 && i + 2 <= j &&
      (j == b.size || byte b j == 10) &&
      (b.extract (i+2) j).data.all (· != 10))

/-- Classifies the first byte independently of the lexer dispatch. String
contents may differ from the raw interval due to escape decoding. -/
private def tokenSpan (b : ByteArray) (i j : Nat) (t : Token) : Bool :=
  let c := byte b i
  let d := byte b (i+1)
  if t.kind == 3 then
    c == 34 && i + 2 ≤ j && byte b (j-1) == 34 && (b.extract (i+1) (j-1)).data.all (· != 10)
  else
    t.text == rawText b i j && (
      (t.kind == 1 && letter c && (b.extract (i+1) j).data.all identRest && !identRest (byte b j)) ||
      (t.kind == 2 && digit c && (b.extract (i+1) j).data.all digit && !digit (byte b j)) ||
      (t.kind == 0 && punctuation c && !(c == 47 && d == 47) &&
        (if pair c d then j == i+2 else c != 124 && j == i+1)))

/-- A scan partitions the input bytes into consecutive nonempty intervals.
Only whitespace and comments can be ignored; emitted tokens have the correct
lexical category at their start. The `ignored` case still retains its original
interval, including every byte of a comment or whitespace. -/
inductive LexScan (b : ByteArray) : Nat → Array Token → Prop where
  | empty : LexScan b 0 #[]
  | ignored {i j : Nat} {ts : Array Token} :
      LexScan b i ts → i < j → j ≤ b.size →
      triviaSpan b i j = true → LexScan b j ts
  | emitted {i j : Nat} {ts : Array Token} (t : Token) :
      LexScan b i ts → i < j → j ≤ b.size →
      tokenSpan b i j t = true → LexScan b j (ts.push t)

private def scanLoop (b : ByteArray) :
    (fuel i line : Nat) → (out : Array Token) → LexScan b i out →
    i ≤ b.size → b.size ≤ i + fuel →
    Except String { ts : Array Token // LexScan b b.size ts }
  | 0, i, _, out, covered, bounded, enough =>
    if h : i = b.size then
      .ok ⟨out, h ▸ covered⟩
    else
      False.elim (by omega)
  | fuel + 1, i, line, out, covered, bounded, enough =>
    if h : i = b.size then
      .ok ⟨out, h ▸ covered⟩
    else
      match nextStep b i line with
      | .error e => .error e
      | .ok step =>
        if hs : i < step.stop ∧ step.stop ≤ b.size then
          match step.token with
          | none =>
            if ht : triviaSpan b i step.stop = true then
              scanLoop b fuel step.stop step.line out
                (.ignored covered hs.1 hs.2 ht) hs.2 (by omega)
            else
              .error (message line "unexpected character")
          | some tok =>
            if ht : tokenSpan b i step.stop tok = true then
              scanLoop b fuel step.stop step.line (out.push tok)
                (.emitted tok covered hs.1 hs.2 ht) hs.2 (by omega)
            else
              .error (message line "unexpected character")
        else
          .error (message line "unexpected character")

private def scan (b : ByteArray) : Except String (Array Token) :=
  (scanLoop b b.size 0 1 #[] .empty (by omega) (by omega)).map Subtype.val

/-- Tokenize the original Core source without the parser's internal EOF sentinel. -/
def lex (source : String) : Except String (Array Token) :=
  scan source.toByteArray

/-- Every successful lexing accounts for all UTF-8 bytes of the original
source, in order; intervals that produce no token remain explicit trivia. -/
theorem lex_scan_complete (source : String) (ts : Array Token)
    (h : lex source = .ok ts) :
    LexScan source.toByteArray source.toByteArray.size ts := by
  unfold lex scan at h
  cases hresult : scanLoop source.toByteArray source.toByteArray.size 0 1 #[] .empty
      (by omega) (by omega) with
  | error e =>
    rw [hresult] at h
    contradiction
  | ok result =>
    rw [hresult] at h
    cases h
    exact result.property

#print axioms lex_scan_complete

end Ral.ProofNative.Source
