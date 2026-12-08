import Chapter04

open Chapter01 (Matrix scaleMatrix)
open Chapter02 (Env)
open Chapter03 (A D ρA)
open Chapter04

theorem scale_empty (ρ : Env) (a : Int) :
    stepScale ρ (.scale a) [] = .error (.stackUnderflow 1) := by
  sorry

theorem scale_top (ρ : Env) (a : Int) (m : Matrix) (rest : Stack) :
    stepScale ρ (.scale a) (m :: rest) = .ok (scaleMatrix a m :: rest) := by
  sorry

-- 배율 0 · Factor 0
theorem scale_zero_empty : stepScale ρA (.scale 0) [] = .error (.stackUnderflow 1) := by
  sorry

theorem scale_zero_top : stepScale ρA (.scale 0) [A, D] = .ok [scaleMatrix 0 A, D] := by
  sorry
