import Chapter04
example : Chapter04.runScale Chapter03.ρA [.base (.load "x"), .scale 0] [] =
    .ok [Chapter01.scaleMatrix 0 Chapter03.A] :=
  position_load_first
example : Chapter04.runScale Chapter03.ρA [.scale 0, .base (.load "x")] [] =
    .error (.stackUnderflow 1) :=
  position_scale_first
#print axioms position_load_first
#print axioms position_scale_first
