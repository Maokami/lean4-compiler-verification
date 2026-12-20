import Chapter09

open Chapter01 (Matrix)
open Chapter02 (Env addMatrices)
open Chapter06 (Instr Stack)
open Chapter09 (State MStep)

example {ρ : Env} {c : List Instr} {a b m : Matrix} {s : Stack} {σ : State}
    (hs : MStep ρ (.run (.add :: c) (b :: a :: s)) σ)
    (ha : addMatrices a b = .ok m) : σ = .run c (m :: s) := addNextUnique hs ha

#print axioms addNextUnique
