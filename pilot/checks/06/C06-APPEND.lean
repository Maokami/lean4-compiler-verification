import Chapter06
example (ρ : Chapter02.Env) (first second : List Chapter06.ScaleInstr)
    (stack : Chapter06.Stack) :
    Chapter06.runScale ρ (first ++ second) stack =
      (Chapter06.runScale ρ first stack >>= Chapter06.runScale ρ second) :=
  runScale_append ρ first second stack
#print axioms runScale_append
