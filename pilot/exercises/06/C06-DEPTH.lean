import Chapter06

open Chapter02 (Env addMatrices)
open Chapter06

-- (1) 명령 하나 · One instruction
theorem step_length {ρ : Env} {i : Instr} {s t : Stack} (h : step ρ i s = .ok t) :
    (t.length : Int) = s.length + effect i := sorry

-- (2) 명령열 · An instruction sequence
theorem run_length {ρ : Env} {p : List Instr} {s t : Stack} (h : run ρ p s = .ok t) :
    (t.length : Int) = s.length + netEffect p := sorry
