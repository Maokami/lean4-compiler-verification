import Chapter06
example : prepare = [.load "x", .push Chapter04.B] := rfl
example : combine = [.add, .transpose] := rfl
example : Chapter06.run Chapter04.ρA prepare [Chapter04.D] =
    .ok [Chapter04.B, Chapter04.A, Chapter04.D] :=
  prepare_on_D
example : Chapter06.run Chapter04.ρA (prepare ++ combine) [Chapter04.D] =
    .ok [Chapter01.transpose Chapter06.S, Chapter04.D] :=
  prepare_then_combine
#print axioms prepare_on_D
#print axioms prepare_then_combine
