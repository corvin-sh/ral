import Ral.NamedForms

namespace Ral.Surface.Destructure

/- The third slot is the private saved pair. Named clients cannot refer to an
   anonymous slot; it preserves the outer environment without fresh strings. -/
def rest (body : Term store event (b :: a :: .product a b :: context) result) :
    Term store event (.product a b :: context) result :=
  .bind (.first (.variable .zero)) (.bind (.second (.variable (.successor .zero))) body)

def code (value : Term store event context (.product a b))
    (body : Term store event (b :: a :: .product a b :: context) result) : Term store event context result :=
  .bind value (rest body)

def form (value : Expr store event context (.product a b))
    (body : Expr store event (b :: a :: .product a b :: context) result) : Expr store event context result :=
  .binary "destructure" code value body

def rawCode (value body : Raw) : Raw :=
  .bind value (.bind (.first (.variable 0)) (.bind (.second (.variable 1)) body))

def namedRule (firstName secondName : String) : Named.Rule where
  identity := ⟨"destructure", 1⟩
  arity := 2
  scopes := Fin.cases (motive := fun _ => Named.Scope) (.inherit [])
    (fun _ => .inherit [some secondName, some firstName, none])
  template := .bind none (.hole 0 rfl)
    (.bind (some firstName) (.first (.bound ⟨0, Nat.zero_lt_succ 0⟩))
      (.bind (some secondName) (.second (.bound ⟨1, Nat.lt_succ_self 1⟩)) (.hole 1 rfl)))
  expand := fun args => rawCode (args 0) (args 1)
  correct := fun _ => rfl

def registry : Text.Registry
  | "destructure", .arr ⟨[.str firstName, .str secondName]⟩ =>
    if firstName = secondName then .error "duplicate destructuring binder"
    else .ok (namedRule firstName secondName)
  | name, parameters => Named.registry name parameters

theorem erase_code (value : Term store event context (.product a b))
    (body : Term store event (b :: a :: .product a b :: context) result) :
    (code value body).erase = rawCode value.erase body.erase := rfl

theorem form_meaning (value : Expr store event context (.product a b))
    (body : Expr store event (b :: a :: .product a b :: context) result) :
    (form value body).meaning = code value.meaning body.meaning := rfl

theorem anonymous_preserves_outer (found : Named.Reference names requested index) :
    Named.Reference (none :: names) requested (index + 1) :=
  .there (by simp) found

/- The pair is evaluated once. Projection/binding has this fixed cost and
   cannot mutate memory or publish an event before entering the body. -/
theorem enter_body (x : Checked a) (y : Checked b) (env : Environment context)
    (body : Term store event (b :: a :: .product a b :: context) output)
    (world : World store event) (continuation : Continuation store event output result) :
    Reaches (.returning (Checked.pair x y) (.bind env (rest body) continuation)) world
      (.evaluate body (Environment.cons y (Environment.cons x (Environment.cons (Checked.pair x y) env))) continuation) world 11 7 := by
  apply Reaches.next (steps := 10) (cells := 6) (cost := 1)
  · rfl
  apply Reaches.next (steps := 9) (cells := 5) (cost := 1)
  · rfl
  apply Reaches.next (steps := 8) (cells := 4) (cost := 1)
  · rfl
  apply Reaches.next (steps := 7) (cells := 4) (cost := 0)
  · rfl
  apply Reaches.next (steps := 6) (cells := 4) (cost := 0)
  · rfl
  apply Reaches.next (steps := 5) (cells := 3) (cost := 1)
  · rfl
  apply Reaches.next (steps := 4) (cells := 2) (cost := 1)
  · rfl
  apply Reaches.next (steps := 3) (cells := 1) (cost := 1)
  · rfl
  apply Reaches.next (steps := 2) (cells := 1) (cost := 0)
  · rfl
  apply Reaches.next (steps := 1) (cells := 1) (cost := 0)
  · rfl
  apply Reaches.next (steps := 0) (cells := 0) (cost := 1)
  · rfl
  exact .refl

theorem evaluation_once (value : Term store event context (.product a b))
    (body : Term store event (b :: a :: .product a b :: context) result)
    (env : Environment context) (x : Checked a) (y : Checked b)
    (path : Reaches (.evaluate value env .done) initial (.returning (Checked.pair x y) .done) final steps cells) :
    Reaches (.evaluate (code value body) env .done) initial
      (.evaluate body (Environment.cons y (Environment.cons x (Environment.cons (Checked.pair x y) env))) .done) final (steps + 12) (cells + 8) := by
  have initialPath := path.append (.bind env (rest body) .done)
  have joined := initialPath.trans (enter_body x y env body final .done)
  simpa [code, Control.append, Continuation.append, Nat.add_assoc] using
    Reaches.next (state := .evaluate (code value body) env .done) (world := initial) (cost := 1) (by rfl) joined

end Ral.Surface.Destructure
