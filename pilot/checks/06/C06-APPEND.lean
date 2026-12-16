import Chapter04
example (ρ : Chapter02.Env) (first second : List Chapter04.ScaleInstr)
    (stack : Chapter04.Stack) :
    Chapter04.runScale ρ (first ++ second) stack =
      (Chapter04.runScale ρ first stack >>= Chapter04.runScale ρ second) :=
  runScale_append ρ first second stack
#print axioms runScale_append
