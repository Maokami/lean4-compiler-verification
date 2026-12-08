import Chapter01
open Chapter01

example : ∀ m : Matrix, transpose (transpose (transpose m)) = transpose m := transpose_three
#print axioms transpose_three
