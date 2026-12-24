/-! Statements about large numbers, which the kernel decides by computing. -/

theorem factors_of_mersenne_67 : 2 ^ 67 - 1 = 193707721 * 761838257287 := by
  decide

theorem remainder : 3 ^ 200 % 1000000007 = 136318165 := by
  decide +kernel

#print axioms factors_of_mersenne_67
#print axioms remainder
