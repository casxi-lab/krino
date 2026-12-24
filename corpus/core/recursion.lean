/-! A function that ends because a number gets smaller, not because of the
structure of its argument. -/

def euclid (a b : Nat) : Nat :=
  if h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem euclid_zero (a : Nat) : euclid a 0 = a := by
  unfold euclid
  simp

#eval euclid 1071 462
#print axioms euclid_zero
