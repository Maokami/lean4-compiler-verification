import Redesign02.Scale
/-!
# 2장 Scale이 Homework 줄기에 약속하는 선언 (통합 계약)

스칼라곱 확장 언어는 `Redesign02.Scale` 한 곳에서 정의하고 3–5장 Homework가 import한다.
아래 등식은 3장 Homework(현재 임시 사본)의 증명이 기대는 모양이다. `do`로 써도 정의상 같으면 통과한다.
-/
open Chapter01 (Matrix transpose)
open Chapter02 (Env)

example : Redesign02.SExpr → Nat
  | .lit (_ : Matrix) => 0
  | .var (_ : String) => 1
  | .trans _ => 2
  | .add _ _ => 3
  | .scale (_ : Int) _ => 4

example (ρ : Env) (m : Matrix) : Redesign02.seval ρ (.lit m) = .ok m := rfl
example (ρ : Env) (x : String) : Redesign02.seval ρ (.var x) = .ok (ρ x) := rfl
example (ρ : Env) (e : Redesign02.SExpr) :
    Redesign02.seval ρ (.trans e) = (Redesign02.seval ρ e).map transpose := rfl
example (ρ : Env) (l r : Redesign02.SExpr) :
    Redesign02.seval ρ (.add l r) =
      (do let a ← Redesign02.seval ρ l; let b ← Redesign02.seval ρ r; Chapter02.addMatrices a b) := rfl
example (ρ : Env) (a : Int) (e : Redesign02.SExpr) :
    Redesign02.seval ρ (.scale a e) = (Redesign02.seval ρ e).map (Redesign01.scaleMatrix a) := rfl
