import Ral.SurfaceText

namespace Ral.Surface.Text
open Lean

/- These are ordinary definitions for P0's finite positive data descriptions.
   No parser branch can introduce an unchecked eliminator or negative type. -/
mutual
  def typeOf : Json → Except String Ty
    | .str "Unit" => .ok .unit
    | .str "Nat" => .ok .nat
    | .str "Bool" => .ok .boolean
    | .arr ⟨[.str "Sum", a, b]⟩ => return .sum (← typeOf a) (← typeOf b)
    | .arr ⟨[.str "Pair", a, b]⟩ => return .product (← typeOf a) (← typeOf b)
    | .arr ⟨[.str "Mu", description]⟩ => return .mu (← descriptionOf description)
    | .arr ⟨[.str "Option", a]⟩ => return .option (← typeOf a)
    | .arr ⟨[.str "List", a]⟩ => return .list (← typeOf a)
    | .arr ⟨[.str "Tree", a]⟩ => return .tree (← typeOf a)
    | _ => .error "invalid P0 type"
  termination_by json => sizeOf json

  def descriptionOf : Json → Except String Desc
    | .str "Rec" => .ok .recursive
    | .arr ⟨[.str "Const", type]⟩ => return .constant (← typeOf type)
    | .arr ⟨[.str "Sum", lhs, rhs]⟩ => return .sum (← descriptionOf lhs) (← descriptionOf rhs)
    | .arr ⟨[.str "Pair", lhs, rhs]⟩ => return .product (← descriptionOf lhs) (← descriptionOf rhs)
    | _ => .error "invalid positive data description"
  termination_by json => sizeOf json
end

def valueOf : Json → Except String Value
  | .str "unit" => .ok .unit
  | .arr ⟨[.str "nat", value]⟩ => return .nat (← value.getNat?)
  | .arr ⟨[.str "left", value]⟩ => return .left (← valueOf value)
  | .arr ⟨[.str "right", value]⟩ => return .right (← valueOf value)
  | .arr ⟨[.str "pair", lhs, rhs]⟩ => return .pair (← valueOf lhs) (← valueOf rhs)
  | .arr ⟨[.str "roll", value]⟩ => return .roll (← valueOf value)
  | _ => .error "invalid P0 value"
termination_by json => sizeOf json

mutual
  def typeJson : Ty → Json
    | .unit => .str "Unit"
    | .nat => .str "Nat"
    | .sum a b => .arr ⟨[.str "Sum", typeJson a, typeJson b]⟩
    | .product a b => .arr ⟨[.str "Pair", typeJson a, typeJson b]⟩
    | .mu d => .arr ⟨[.str "Mu", descriptionJson d]⟩
  def descriptionJson : Desc → Json
    | .constant type => .arr ⟨[.str "Const", typeJson type]⟩
    | .recursive => .str "Rec"
    | .sum a b => .arr ⟨[.str "Sum", descriptionJson a, descriptionJson b]⟩
    | .product a b => .arr ⟨[.str "Pair", descriptionJson a, descriptionJson b]⟩
end

def valueJson : Value → Json
  | .unit => .str "unit"
  | .nat n => .arr ⟨[.str "nat", .num (.fromNat n)]⟩
  | .left value => .arr ⟨[.str "left", valueJson value]⟩
  | .right value => .arr ⟨[.str "right", valueJson value]⟩
  | .pair lhs rhs => .arr ⟨[.str "pair", valueJson lhs, valueJson rhs]⟩
  | .roll value => .arr ⟨[.str "roll", valueJson value]⟩

mutual
  theorem type_roundtrip (type : Ty) : typeOf (typeJson type) = .ok type := by
    cases type with
    | unit => simp [typeJson, typeOf]
    | nat => simp [typeJson, typeOf]
    | sum a b => simp [typeJson, typeOf, type_roundtrip a, type_roundtrip b] <;> rfl
    | product a b => simp [typeJson, typeOf, type_roundtrip a, type_roundtrip b] <;> rfl
    | mu d => simp [typeJson, typeOf, description_roundtrip d] <;> rfl
  termination_by sizeOf type

  theorem description_roundtrip (description : Desc) : descriptionOf (descriptionJson description) = .ok description := by
    cases description with
    | constant type => simp [descriptionJson, descriptionOf, type_roundtrip type] <;> rfl
    | recursive => simp [descriptionJson, descriptionOf]
    | sum a b => simp [descriptionJson, descriptionOf, description_roundtrip a, description_roundtrip b] <;> rfl
    | product a b => simp [descriptionJson, descriptionOf, description_roundtrip a, description_roundtrip b] <;> rfl
  termination_by sizeOf description
end

theorem value_roundtrip (value : Value) : valueOf (valueJson value) = .ok value := by
  induction value with
  | unit => simp [valueJson, valueOf]
  | nat n => simp [valueJson, valueOf, Json.getNat?, JsonNumber.fromNat] <;> rfl
  | left value ih => simp [valueJson, valueOf, ih] <;> rfl
  | right value ih => simp [valueJson, valueOf, ih] <;> rfl
  | pair lhs rhs ihl ihr => simp [valueJson, valueOf, ihl, ihr] <;> rfl
  | roll value ih => simp [valueJson, valueOf, ih] <;> rfl

end Ral.Surface.Text
