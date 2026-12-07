import Redesign01.Examples

/-!
# 1장 Homework: 식에 스칼라곱 넣기

언어를 넓히는 과제다. 각 문항의 `sorry`를 채운다. 풀이는 `redesign/ch01/answers/Homework.lean`에 있다.
이 과제는 책 전체의 줄기다. 2장은 `a·e`의 오류 규칙을, 3장은 `a·e`를 지나는 순회를, 4장은 `scale` 명령을, 5장은 `a·e`의 번역을 더한다.

실행: `redesign/`에서 `lake env lean ch01/sheets/Homework.lean` (`sorry`가 남아 있으면 경고가 난다).
-/

namespace Redesign01

open Chapter01 (Matrix transpose view shape)

/-! ## 과제 1　값의 등식 하나

식에 정수 배율을 가진 `a·e`를 더한다. `a·e`의 값은 모양을 그대로 두고 모든 원소에 정수 `a`를 곱한 행렬이다(`scaleMatrix a m`).
아래 `svalue`는 `value`와 같은 세 줄에 넷째 줄 `scale`을 더한 것이다. 넷째 줄을 쓴다.

(종이) 정의 1.2의 형식으로 `v_ρ(a·e)=…`를 쓴다.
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
  | .scale a e => sorry

/-! ## 과제 2　좌표 하나로 증명하기

`a`배 한 행렬을 전치한 것과 전치한 행렬을 `a`배 한 것은 같다.

(종이) 모양이 `r×c`인 `m`과 좌표 `(i,j)`(`0≤i<c`, `0≤j<r`)를 잡고, 두 쪽의 모양과 `(i,j)`의 원소를 각각 계산한다.
(Lean) 같은 계산이 어느 정의를 펼치면 되는지 찾아 `rfl`로 닫는다.
-/

theorem scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m := sorry

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := sorry

/-! ## 과제 3　`T(a·e)`와 `a·T(e)`의 값

모든 환경에서 두 식의 값이 같다. 과제 2의 정리를 쓴다.
-/

theorem value_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    svalue ρ (.trans (.scale a e)) = svalue ρ (.scale a (.trans e)) := sorry

/-! ## 과제 4　손계산을 Lean으로 확인하기

`2·A`를 종이로 계산한다. `A`의 모든 원소를 두 배 하면 행이 `[−4, −2, 0]`, `[2, 4, 6]`이다.
그다음 `τ(2·A)`의 행을 쓴다. 두 값을 `view`로 확인한다.
-/

theorem two_times_A : view (scaleMatrix 2 A) = ((2, 3), [[-4, -2, 0], [2, 4, 6]]) := sorry

theorem transpose_two_times_A :
    view (transpose (scaleMatrix 2 A)) = ((3, 2), [[-4, 2], [-2, 4], [0, 6]]) := sorry

/-! ## 과제 5　`0·e`는 상수가 아니다

`0·e`는 영행렬이지만 모양은 `e`의 값을 따른다. `0·x`를 모양 `1×1`인 영행렬 리터럴 `zeroLit`으로 바꾸는 변환이
옳지 않음을 보인다. 환경 `ρA`에서 두 식의 값은 모양이 다르다.
-/

def zeroLit : SExpr := .lit ⟨1, 1, fun _ _ => 0⟩

theorem zero_not_constant :
    ¬ (∀ ρ : Env, svalue ρ (.scale 0 (.var "x")) = svalue ρ zeroLit) := sorry

end Redesign01
