import Chapter06
example : Chapter06.run Chapter04.ρA (Chapter06.foldedCode ++ [.add]) [] =
    .error (.stackUnderflow 2) :=
  failure_on_A
example : Chapter06.run Chapter04.ρD (Chapter06.foldedCode ++ [.add]) [] =
    .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  failure_on_D
#print axioms failure_on_A
#print axioms failure_on_D
