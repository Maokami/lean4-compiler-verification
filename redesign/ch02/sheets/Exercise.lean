import Redesign02

/-!
# 2장 Exercise · 첫 오류의 평가

먼저 손으로 좌표나 유도 나무를 적은 뒤 빈칸을 채운다.
각 결과에서 오류가 처음 생긴 규칙과 이미 생긴 오류를 전달하는 규칙을 구별해 보자.
-/

namespace Redesign02

open Chapter01 (Matrix)
open Chapter02 (Expr inputs observe)

/-! ## 문항 1　행과 열을 모두 검사해야 하는 이유

왼쪽의 값은 항상 2×3인 `A`다. 오른쪽에 넣을 두 행렬을 만든다.
`rowOnly`는 열 수만 같고 `colOnly`는 행 수만 같다. 원소의 값은 자유롭게 고른다.
두 값이 어디까지 같은 좌표로 읽히고 어디부터 짝이 없는지도 종이에 적는다.
-/

def rowOnly : Matrix := sorry
def colOnly : Matrix := sorry

theorem row_mismatch :
    observe ρA (.add (.lit A) (.lit rowOnly)) =
      .error (.shapeMismatch (2, 3) (3, 3)) := sorry

theorem col_mismatch :
    observe ρA (.add (.lit A) (.lit colOnly)) =
      .error (.shapeMismatch (2, 3) (2, 1)) := sorry

/-! ## 문항 2　다른 실패 유도 읽기

`practiceTree`는 `T(x+y)`다. 성공 환경에서는 두 이름에 모두 `A`를 준다.
안쪽 합의 원소와 모양을 먼저 적고, 전치를 수행한 뒤의 원소 목록을 `trace_ok`에 적는다.
실패 환경에서는 `x`에 `D`, `y`에 `A`를 준다. 두 잎에서 시작해 `trace_failure`의 유도 트리를 그린다.
그다음 그 유도에서 오류가 생기는 가로줄과 오류가 전달되는 가로줄을 하나씩 표시한다.
-/

def practiceTree : Expr := .trans (.add (.var "x") (.var "y"))

def traceOkAnswer : Chapter02.Observation := sorry

theorem trace_ok :
    observe (inputs A A) practiceTree = traceOkAnswer := sorry

theorem trace_failure :
    Evaluates (inputs D A) practiceTree (.error (.shapeMismatch (3, 1) (2, 3))) := sorry

/-! ## 문항 3　오른쪽 우선과 피연산자 교환

오른쪽 우선 평가에서 `E`와 `⟨B⟩+x`의 결과를 두 환경에서 모두 구한다.
이 두 식에서 먼저 평가할 자식만 바뀔 때 모양 오류의 순서쌍도 바뀌는지 적는다.
왼쪽 우선과 다른 답을 얻는 식의 조건을 `competing`과 대조해 한 문장으로 설명한다.
-/

theorem order_E_A : evalRight ρA bigE = .ok S := sorry

theorem order_E_D : evalRight ρD bigE = .error (.shapeMismatch (3, 1) (2, 3)) := sorry

def swapAnswer : Matrix := sorry

theorem order_swap_A : evalRight ρA swapExpr = .ok swapAnswer := sorry

theorem order_swap_D : evalRight ρD swapExpr = .error (.shapeMismatch (2, 3) (3, 1)) := sorry

end Redesign02
