import Chapter04
example : Chapter04.run Chapter03.ρA (Chapter04.foldedCode ++ [.add]) [] =
    .error (.stackUnderflow 2) :=
  failure_on_A
example : Chapter04.run Chapter03.ρD (Chapter04.foldedCode ++ [.add]) [] =
    .error (.eval (.shapeMismatch (3, 1) (2, 3))) :=
  failure_on_D
#print axioms failure_on_A
#print axioms failure_on_D
