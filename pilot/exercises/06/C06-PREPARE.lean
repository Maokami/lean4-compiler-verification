import Chapter04

open Chapter01 (transpose)
open Chapter03 (A B D ρA)
open Chapter04

def prepare : List Instr := [.load "x", .push B]
def combine : List Instr := [.add, .transpose]

theorem prepare_on_D : run ρA prepare [D] = .ok [B, A, D] := by
  sorry

-- 정리 4.3과 prepare_on_D를 쓴다 · Use Theorem 4.3 and prepare_on_D.
theorem prepare_then_combine :
    run ρA (prepare ++ combine) [D] = .ok [transpose S, D] := by
  sorry
