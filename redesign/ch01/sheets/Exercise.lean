import Redesign01.Examples

/-!
# 1장 Exercise: 손계산과 짧은 증명

본문의 정의를 바로 써 보는 문항이다. 각 문항의 `sorry`를 채운다. 풀이는 `redesign/ch01/answers/Exercise.lean`에 있다.
먼저 종이에서 계산하고 Lean으로 확인한다.

실행: `redesign/`에서 `lake env lean ch01/sheets/Exercise.lean` (`sorry`가 남아 있으면 경고가 난다).
-/

namespace Redesign01

open Chapter01 (Matrix transpose transpose_entry transpose_twice view shape)

/-! ## 문항 1　열의 전치 (C01-CALC)

D의 전치 τ(D)를 종이에서 먼저 계산한다. 모양과 행 목록을 `ex1`에 적고, Lean이 계산한 `view (transpose D)`와 같음을 확인한다.
`ex1`의 형식은 `view`의 출력과 같다. 모양 `(행, 열)`과 행의 목록이다.
-/

def ex1 : (Nat × Nat) × List (List Int) := sorry

theorem ex1_check : view (transpose D) = ex1 := sorry

/-! ## 문항 2　가짜 전치를 가르는 입력 (C01-PROBE)

`T(T(x))`를 `T(x)`로 바꾸는 가짜 최적화를 시험한다. `twice m`은 입력 `m`에서 `T(T(x))`의 값, `once m`은 `T(x)`의 값이며
둘 다 `view` 형식이다(본문 §1.6, §1.2의 표). 입력 세 개를 직접 고르고, 두 값을 종이에서 먼저 계산해 `p₁`, `p₂`, `p₃`에 적는다.
쌍 `(a, b)`의 첫째는 `once`의 값, 둘째는 `twice`의 값이다. Lean은 `rfl`로 계산이 맞는지만 확인한다.

(2a) 가짜 변환이 들키지 않는 입력 `m₁`. 본문의 `P`는 쓰지 않는다.
(2b) 모양으로 들키는 입력 `m₂`.
(2c) 모양은 같고 원소로 들키는 입력 `m₃`.
(종이) 세 쌍에서 두 값을 비교해 (2a)는 같고, (2b)는 모양이 다르고, (2c)는 모양이 같지만 어느 좌표 한 쌍에서 원소가 다름을 확인한다.
원소가 다른 좌표는 `τ(m₃)[i,j]=m₃[j,i]`로 설명한다.
-/

def m₁ : Matrix := sorry
def m₂ : Matrix := sorry
def m₃ : Matrix := sorry

def p₁ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) := sorry
def p₂ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) := sorry
def p₃ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) := sorry

theorem probe₁ : (once m₁, twice m₁) = p₁ := sorry

theorem probe₂ : (once m₂, twice m₂) = p₂ := sorry

theorem probe₃ : (once m₃, twice m₃) = p₃ := sorry

/-! ## 문항 3　세 번 전치 (C01-GOAL)

정리 1.3 (가)를 쓸 자리를 하나 골라 세 번의 전치를 한 번으로 줄인다.
힌트: `transpose_twice`는 모든 행렬에 쓸 수 있다. 어떤 행렬에 쓰면 목표의 왼쪽 변이 나오는가?
-/

theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := sorry

/-! ## 문항 4　좌표 하나 읽기

본문 §1.5의 단계 2를 Lean으로 쓴다. 두 번 전치한 행렬의 좌표 `(i, j)`는 원래 행렬의 같은 좌표다.
`rfl`로 닫히는 이유를 `transpose`의 정의로 설명한다.
-/

theorem coordinate (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j := sorry

/-! ## 문항 5　식의 세 번 전치

정리 1.3 (나)를 한 번 써서 식에 대한 진술을 얻는다. 문항 3의 식 버전이다.
-/

theorem value_three (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) := sorry

end Redesign01
