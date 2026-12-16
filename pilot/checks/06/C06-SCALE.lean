import Chapter04
example (ρ : Chapter02.Env) (a : Int) :
    Chapter04.stepScale ρ (.scale a) [] = .error (.stackUnderflow 1) :=
  scale_empty ρ a
example (ρ : Chapter02.Env) (a : Int) (m : Chapter01.Matrix) (rest : Chapter04.Stack) :
    Chapter04.stepScale ρ (.scale a) (m :: rest) =
      .ok (Chapter01.scaleMatrix a m :: rest) :=
  scale_top ρ a m rest
example : Chapter04.stepScale Chapter03.ρA (.scale 0) [] = .error (.stackUnderflow 1) :=
  scale_zero_empty
example : Chapter04.stepScale Chapter03.ρA (.scale 0) [Chapter03.A, Chapter03.D] =
    .ok [Chapter01.scaleMatrix 0 Chapter03.A, Chapter03.D] :=
  scale_zero_top
#print axioms scale_empty
#print axioms scale_top
#print axioms scale_zero_empty
#print axioms scale_zero_top
