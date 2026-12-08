import Chapter04
example : prepare = [.load "x", .push Chapter03.B] := rfl
example : combine = [.add, .transpose] := rfl
example : Chapter04.run Chapter03.ρA prepare [Chapter03.D] =
    .ok [Chapter03.B, Chapter03.A, Chapter03.D] :=
  prepare_on_D
example : Chapter04.run Chapter03.ρA (prepare ++ combine) [Chapter03.D] =
    .ok [Chapter01.transpose Chapter04.S, Chapter03.D] :=
  prepare_then_combine
#print axioms prepare_on_D
#print axioms prepare_then_combine
