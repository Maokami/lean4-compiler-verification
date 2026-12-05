open Chapter01 (Matrix transpose)
example : ∀ m : Matrix, transpose (transpose (transpose (transpose m))) = m := four_transposes
#print axioms four_transposes
