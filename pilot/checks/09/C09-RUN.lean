import Chapter09

open Chapter02 (Env)
open Chapter06 (Instr Stack run)
open Chapter09 (MStar)

example (ρ : Env) (c : List Instr) (s t : Stack) (h : run ρ c s = .ok t) :
    MStar ρ (.run c s) (.run [] t) := successfulRunSteps ρ c s t h

#print axioms successfulRunSteps
