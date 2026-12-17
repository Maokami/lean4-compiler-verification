import Chapter06
example : Chapter06.runScale Chapter04.ρA [.base (.load "x"), .scale 0] [] =
    .ok [Chapter01.scaleMatrix 0 Chapter04.A] :=
  position_load_first
example : Chapter06.runScale Chapter04.ρA [.scale 0, .base (.load "x")] [] =
    .error (.stackUnderflow 1) :=
  position_scale_first
#print axioms position_load_first
#print axioms position_scale_first
