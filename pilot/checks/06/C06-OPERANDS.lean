import Chapter04
example : Chapter04.run Chapter03.ρA Chapter04.shortCode [] =
    .error (.stackUnderflow 2) :=
  operands_short
example : Chapter04.run Chapter03.ρD Chapter04.foldedCode [] =
    .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  operands_mismatch
example : Chapter04.run Chapter03.ρA Chapter04.foldedCode [] = .ok [Chapter04.S] :=
  operands_sum
#print axioms operands_short
#print axioms operands_mismatch
#print axioms operands_sum
