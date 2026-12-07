import Redesign04.Scale
/-!
# 4장 Scale이 5장 Homework에 약속하는 정의 (통합 계약)

Homework 기계는 4장 명령을 `base`로 감싸고 `scale a`를 더한다. 5장 Homework 2가 이 상수를 import한다.
-/
open Chapter01 (Matrix)
open Chapter02 (Env)
open Redesign04 (Instr Stack VMError step ScaleInstr stepScale runScale)

example : ScaleInstr → Nat
  | .base (_ : Instr) => 0
  | .scale (_ : Int) => 1

example (ρ : Env) (i : Instr) (s : Stack) : stepScale ρ (.base i) s = step ρ i s := rfl
example (ρ : Env) (a : Int) (m : Matrix) (s : Stack) :
    stepScale ρ (.scale a) (m :: s) = .ok (Redesign01.scaleMatrix a m :: s) := rfl
example (ρ : Env) (a : Int) : stepScale ρ (.scale a) [] = .error (.stackUnderflow 1) := rfl
example : Env → List ScaleInstr → Stack → Except VMError Stack := runScale
