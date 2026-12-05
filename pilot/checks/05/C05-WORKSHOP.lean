example (xs ys : List Nat) (s : Nat) : book (xs ++ ys) s = (book xs s >>= book ys) := batch xs ys s
#print axioms batch
