import Chapter06
example : Chapter06.run Chapter04.ρA Chapter06.shortCode [] =
    .error (.stackUnderflow 2) :=
  operands_short
example : Chapter06.run Chapter04.ρD Chapter06.foldedCode [] =
    .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  operands_mismatch
example : Chapter06.run Chapter04.ρA Chapter06.foldedCode [] = .ok [Chapter06.S] :=
  operands_sum
#print axioms operands_short
#print axioms operands_mismatch
#print axioms operands_sum
