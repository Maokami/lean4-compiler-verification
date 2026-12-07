import Redesign01.Examples

/-!
# 1장 Exercise 풀이

시작 파일 `ch01/sheets/Exercise.lean`의 `sorry`만 채우고 해설 주석을 붙였다.

실행: `redesign/`에서 `lake env lean ch01/answers/Exercise.lean` (메시지가 없어야 한다).
-/

namespace Redesign01

open Chapter01 (Matrix transpose transpose_entry transpose_twice view shape)

/-! ## 문항 1　열의 전치 (C01-CALC)

D는 3×1이고 `[2], [1], [0]`이다. 전치는 1×3이고 τ(D)[0,j]=D[j,0]이므로 행 하나 `[2, 1, 0]`이다.
`rfl`은 양변이 계산으로 같은 값이 되는지만 확인한다.
-/

def ex1 : (Nat × Nat) × List (List Int) := ((1, 3), [[2, 1, 0]])

theorem ex1_check : view (transpose D) = ex1 := rfl

/-! ## 문항 2　가짜 전치를 가르는 입력 (C01-PROBE)

(2a) 1×1 행렬은 전치해도 그대로다. 대칭이므로 가짜 변환이 들키지 않는다. 두 값이 모두 `((1, 1), [[5]])`다.
(2b) 1×2 행렬 `[0, 1]`은 전치하면 2×1 `[0], [1]`이다. `once`는 모양 (2, 1), `twice`는 (1, 2)로 모양이 다르다.
(2c) 정사각이고 `m₃[0,1]=1`, `m₃[1,0]=3`이어서 전치하면 좌표 (0,1)의 원소가 3으로 달라진다.
`once m₃`의 (0,1)은 `m₃[1,0]=3`이고 `twice m₃`의 (0,1)은 `m₃[0,1]=1`이다. 모양은 둘 다 (2, 2)다.
`rfl`은 양변이 계산으로 같은 값이 되는지 확인한다. 쌍의 두 성분이 `p`에 적은 값과 같으면 닫힌다.
-/

def m₁ : Matrix := ⟨1, 1, fun _ _ => 5⟩
def m₂ : Matrix := ⟨1, 2, fun _ j => Int.ofNat j.val⟩
def m₃ : Matrix := ⟨2, 2, fun i j => Int.ofNat (3 * i.val + j.val)⟩

def p₁ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((1, 1), [[5]]), ((1, 1), [[5]]))
def p₂ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((2, 1), [[0], [1]]), ((1, 2), [[0, 1]]))
def p₃ : ((Nat × Nat) × List (List Int)) × ((Nat × Nat) × List (List Int)) :=
  (((2, 2), [[0, 3], [1, 4]]), ((2, 2), [[0, 1], [3, 4]]))

theorem probe₁ : (once m₁, twice m₁) = p₁ := rfl

theorem probe₂ : (once m₂, twice m₂) = p₂ := rfl

theorem probe₃ : (once m₃, twice m₃) = p₃ := rfl

/-! ## 문항 3　세 번 전치 (C01-GOAL)

`transpose_twice`를 행렬 `transpose m`에 쓰면 `transpose (transpose (transpose m)) = transpose m`이 곧바로 나온다.
왼쪽 변의 앞 두 전치가 `transpose_twice`의 왼쪽 변이고, 마지막 하나는 인자 `transpose m`의 일부다.
-/

theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := transpose_twice (transpose m)

/-! ## 문항 4　좌표 하나 읽기

`(transpose (transpose m)).entry i j`는 `(transpose m).entry j i`로, 이어서 `m.entry i j`로 계산된다.
`transpose`의 정의가 새 `entry`를 `fun i j => m.entry j i`로 주기 때문이며, 두 번 쓰면 원래 좌표로 돌아온다.
-/

theorem coordinate (m : Matrix) (i : Fin m.rows) (j : Fin m.cols) :
    (transpose (transpose m)).entry i j = m.entry i j := rfl

/-! ## 문항 5　식의 세 번 전치

`value_trans_trans`를 식 `.trans e`에 쓴다. 왼쪽 변이 `value ρ (.trans (.trans (.trans e)))`이고 오른쪽 변이 `value ρ (.trans e)`다.
-/

theorem value_three (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) := value_trans_trans ρ (.trans e)

end Redesign01
