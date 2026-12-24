/-! Integers as a quotient of pairs of natural numbers, and the axioms that a
proof about them uses. -/

/-- `a` and `b` stand for the same difference. -/
def Same (a b : Nat × Nat) : Prop :=
  a.1 + b.2 = b.1 + a.2

theorem Same.equivalence : Equivalence Same where
  refl _ := rfl
  symm h := by unfold Same at *; omega
  trans h k := by unfold Same at *; omega

def Difference : Type :=
  Quot Same

def Difference.mk (m n : Nat) : Difference :=
  Quot.mk Same (m, n)

theorem Difference.shift (m n k : Nat) : mk (m + k) (n + k) = mk m n :=
  Quot.sound (by unfold Same; omega)

#print axioms Difference.shift
