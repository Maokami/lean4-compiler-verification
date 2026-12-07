import Redesign01.Examples

/-!
# 1장 Homework 풀이

시작 파일 `ch01/sheets/Homework.lean`의 `sorry`만 채우고 해설 주석을 붙였다.
이 과제는 책 전체의 줄기다. 2장은 `a·e`의 오류 규칙을, 3장은 `a·e`를 지나는 순회를, 4장은 `scale` 명령을, 5장은 `a·e`의 번역을 더한다.

실행: `redesign/`에서 `lake env lean ch01/answers/Homework.lean` (메시지가 없어야 한다).
-/

namespace Redesign01

open Chapter01 (Matrix transpose view shape)

/-! ## 과제 1　값의 등식 하나

식에 정수 배율을 가진 `a·e`를 더한다. `a·e`의 값은 모양을 그대로 두고 모든 원소에 정수 `a`를 곱한 행렬이다(`scaleMatrix a m`).
아래 `svalue`는 `value`와 같은 세 줄에 넷째 줄 `scale`을 더한 것이다. 넷째 줄을 쓴다.

(종이) 정의 1.2의 형식으로 `v_ρ(a·e)=…`를 쓴다.

풀이. 종이의 등식은 v_ρ(a·e)=a·v_ρ(e)이다. `a·e`의 값은 자식 `e`의 값 하나로 정해지므로 전치와 같은 모양의 줄이다.
Lean에서는 `a·v_ρ(e)`가 `scaleMatrix a (svalue ρ e)`다. 자식에서 재귀를 한 번 부르므로 구조적 재귀가 그대로 성립한다.
-/

inductive SExpr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : SExpr)
  | scale (a : Int) (child : SExpr)

def svalue (ρ : Env) : SExpr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (svalue ρ e)
  | .scale a e => scaleMatrix a (svalue ρ e)

/-! ## 과제 2　좌표 하나로 증명하기

`a`배 한 행렬을 전치한 것과 전치한 행렬을 `a`배 한 것은 같다.

(종이) 모양이 `r×c`인 `m`과 좌표 `(i,j)`(`0≤i<c`, `0≤j<r`)를 잡고, 두 쪽의 모양과 `(i,j)`의 원소를 각각 계산한다.
(Lean) 같은 계산이 어느 정의를 펼치면 되는지 찾아 `rfl`로 닫는다.

풀이. 왼쪽 `τ(a·m)`은 모양이 `c×r`이다. `a·m`이 `r×c`이고 전치가 축을 맞바꾸기 때문이다. 오른쪽 `a·τ(m)`도 `τ(m)`이 `c×r`이고 `a`배가 모양을 그대로 두므로 `c×r`이다.
좌표 `(i,j)`의 원소는 왼쪽이 `(a·m)[j,i]=a·m[j,i]`이고 오른쪽이 `a·τ(m)[i,j]=a·m[j,i]`이다. 두 원소가 같다.
Lean에서는 `transpose`와 `scaleMatrix`를 펼치면 두 쪽이 모두 `⟨m.cols, m.rows, fun i j => a * m.entry j i⟩`가 되어 `rfl`이 닫는다.
모양 보존 `scale_shape`도 `scaleMatrix`의 두 축 필드가 `m`의 것이어서 `rfl`이다.
-/

theorem scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m := rfl

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl

/-! ## 과제 3　`T(a·e)`와 `a·T(e)`의 값

모든 환경에서 두 식의 값이 같다. 과제 2의 정리를 쓴다.

풀이. `svalue ρ (.trans (.scale a e))`는 정의를 펼치면 `transpose (scaleMatrix a (svalue ρ e))`이고,
`svalue ρ (.scale a (.trans e))`는 `scaleMatrix a (transpose (svalue ρ e))`이다. 이것이 과제 2의 정리를 행렬 `svalue ρ e`에 쓴 결론이다.
종이의 m=v_ρ(e)를 잡고 `τ(a·m)=a·τ(m)`을 쓰는 것과 같다. `e`의 모양에 대한 경우 나눔이 필요 없는 이유는 정리 1.3 (나)와 같다.
-/

theorem value_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    svalue ρ (.trans (.scale a e)) = svalue ρ (.scale a (.trans e)) :=
  transpose_scale a (svalue ρ e)

/-! ## 과제 4　손계산을 Lean으로 확인하기

`2·A`를 종이로 계산한다. `A`의 모든 원소를 두 배 한 행렬의 모양과 행을 `hw4a`에 적는다.
그다음 그 행렬을 전치한 `τ(2·A)`의 모양과 행을 `hw4b`에 적는다. 형식은 `view`의 출력과 같다(문항 1 참고).
Lean은 `rfl`로 계산이 맞는지 확인한다.

풀이. `A`의 행 `[−2, −1, 0]`, `[1, 2, 3]`을 두 배 하면 `[−4, −2, 0]`, `[2, 4, 6]`이다. 모양은 2×3이다.
전치는 3×2이고 `τ(2·A)[i,j]=(2·A)[j,i]`이므로 행이 `[−4, 2]`, `[−2, 4]`, `[0, 6]`이다. 과제 2에 따라 `2·τ(A)`와 같고 `τ(A)`의 행은 `[−2, 1]`, `[−1, 2]`, `[0, 3]`이다.
-/

def hw4a : (Nat × Nat) × List (List Int) := ((2, 3), [[-4, -2, 0], [2, 4, 6]])
def hw4b : (Nat × Nat) × List (List Int) := ((3, 2), [[-4, 2], [-2, 4], [0, 6]])

theorem two_times_A : view (scaleMatrix 2 A) = hw4a := rfl

theorem transpose_two_times_A : view (transpose (scaleMatrix 2 A)) = hw4b := rfl

/-! ## 과제 5　`0·e`는 상수가 아니다

`0·e`는 영행렬이지만 모양은 `e`의 값을 따른다. `0·x`를 모양 1×1인 영행렬 리터럴 `zeroLit`으로 바꾸는 변환을
모든 환경에 적용할 수 없음을 보인다. 환경 `ρA`에서 두 식의 값의 모양을 종이에서 먼저 구해 `hw5a`, `hw5b`에 적고 `rfl`로 확인한다.
`shape`는 모양 `(행의 수, 열의 수)`를 돌려준다.

(종이) 두 모양이 다르면 두 값은 같은 행렬이 아니다. `ρA`에서는 `0·x`와 `zeroLit`의 결과가 다르다. 따라서 이 변환을 모든 환경에 적용할 수는 없다. (`x`가 1×1 행렬인 환경에서는 두 결과가 일치할 수 있다. 변환이 옳으려면 모든 환경에서 같아야 하므로 환경 하나의 불일치로 충분하다.)

풀이. `ρA`에서 `x`의 값은 `A`이고 2×3이다. `0·x`는 모양을 그대로 두고 모든 원소에 0을 곱하므로 영행렬이지만 모양은 (2, 3)이다.
`zeroLit`의 값은 리터럴 그대로이고 모양이 (1, 1)이다. 두 모양 (2, 3)과 (1, 1)이 다르므로 값이 다르다.
모든 원소가 0인 두 영행렬이라도 모양이 다르면 같은 행렬이 아니라는 §1.1의 말이 여기서 쓰인다.
-/

def zeroLit : SExpr := .lit ⟨1, 1, fun _ _ => 0⟩

def hw5a : Nat × Nat := (2, 3)
def hw5b : Nat × Nat := (1, 1)

theorem zero_shape : shape (svalue ρA (.scale 0 (.var "x"))) = hw5a := rfl

theorem lit_shape : shape (svalue ρA zeroLit) = hw5b := rfl

end Redesign01
