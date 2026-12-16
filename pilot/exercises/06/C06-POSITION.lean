import Chapter04

open Chapter01 (scaleMatrix)
open Chapter03 (A ρA)
open Chapter04

theorem position_load_first :
    runScale ρA [.base (.load "x"), .scale 0] [] = .ok [scaleMatrix 0 A] := by
  sorry

theorem position_scale_first :
    runScale ρA [.scale 0, .base (.load "x")] [] = .error (.stackUnderflow 1) := by
  sorry
