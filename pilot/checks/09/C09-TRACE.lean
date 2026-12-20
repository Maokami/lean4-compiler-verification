import Chapter09

open Chapter04 (ρA bigE)
open Chapter05 (opt)
open Chapter06 (S)
open Chapter07 (compile)
open Chapter09 (MStar)

example : MStar ρA (.run (compile (opt bigE)) []) (.run [] [S]) := traceFolded

#print axioms traceFolded
