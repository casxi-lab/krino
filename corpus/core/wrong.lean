/-! Proofs that are wrong. Lean reports an error for each of them. -/

theorem false_by_decide : 2 + 2 = 5 := by
  decide

theorem false_by_rfl (n : Nat) : n + 1 = n :=
  rfl

theorem wrong_type (n : Nat) : n = n :=
  Nat.zero_le n
