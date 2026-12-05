open Chapter01 (Matrix transpose)
example : ∀ m : Matrix, transpose (transpose (transpose m)) = transpose m := transpose_three
#print axioms transpose_three
