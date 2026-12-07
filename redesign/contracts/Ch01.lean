import Redesign01
import Chapter02.Core
/-!
# 1장이 다른 장에 약속하는 선언 (통합 계약)

`tools/redesign.py verify`가 1장이 있을 때 이 파일을 컴파일한다. 깨지면 1장이 계약을 바꾼 것이므로
2·3장 저자와 총괄에게 함께 알린다. 이 파일은 총괄만 고친다.
-/
open Chapter01 (Matrix transpose)

-- 소스 언어 L₁: 생성자는 정확히 셋(새 생성자가 생기면 아래 match가 실패한다).
example : Redesign01.Expr → Nat
  | .lit (_ : Matrix) => 0
  | .var (_ : String) => 1
  | .trans (_ : Redesign01.Expr) => 2

-- 환경은 2장 이후의 `Chapter02.Env`와 같은 타입이다.
example : Redesign01.Env = Chapter02.Env := rfl

-- 값의 세 등식(정의 1.2).
example (ρ : Redesign01.Env) (m : Matrix) : Redesign01.value ρ (.lit m) = m := rfl
example (ρ : Redesign01.Env) (x : String) : Redesign01.value ρ (.var x) = ρ x := rfl
example (ρ : Redesign01.Env) (e : Redesign01.Expr) :
    Redesign01.value ρ (.trans e) = transpose (Redesign01.value ρ e) := rfl

-- 정리 1.3의 행렬 법칙은 pilot 선언을 그대로 쓴다.
example (m : Matrix) : transpose (transpose m) = m := Chapter01.transpose_twice m

-- 스칼라곱: 행렬 연산과 전치와의 교환(1장 소유, Homework 줄기 전체가 쓴다).
example (a : Int) (m : Matrix) :
    Redesign01.scaleMatrix a m = ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩ := rfl
example (a : Int) (m : Matrix) :
    transpose (Redesign01.scaleMatrix a m) = Redesign01.scaleMatrix a (transpose m) :=
  Redesign01.transpose_scale a m
