/-! An inductive type with an index: the type of a vector holds its length. -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

namespace Vec

/-- The type leaves out the case of an empty vector. -/
def head {α : Type} {n : Nat} : Vec α (n + 1) → α
  | cons a _ => a

def toList {α : Type} {n : Nat} : Vec α n → List α
  | nil => []
  | cons a v => a :: toList v

theorem length_toList {α : Type} {n : Nat} : (v : Vec α n) → (toList v).length = n
  | nil => rfl
  | cons _ v => congrArg (· + 1) (length_toList v)

end Vec

#eval Vec.head (Vec.cons 7 Vec.nil)
#print axioms Vec.length_toList
