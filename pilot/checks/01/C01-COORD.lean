import Chapter01
open Chapter01

example (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j := coordinate m i j
#print axioms coordinate
