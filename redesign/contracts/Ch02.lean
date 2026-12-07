import Redesign02
import Redesign03
/-!
# 2장이 다른 장에 약속하는 선언 (통합 계약)

평가 함수와 오류는 pilot의 `Chapter02.Expr`·`eval`·`EvalError`를 그대로 쓴다(재정의 금지).
2장이 소유하는 것은 평가 판단 `Evaluates`, 정리 2.2(`evaluates_iff`), 포함 `embed`와 정리 2.3
(`eval_embed`), 관통 예제의 값이다. 3장과 같은 이름의 관통 예제는 같은 값이어야 한다.
-/
open Chapter01 (Matrix)
open Chapter02 (Env Expr EvalError eval)

-- 정리 2.2: 규칙과 계산의 대응.
example {ρ : Env} {e : Expr} {R : Except EvalError Matrix} :
    Redesign02.Evaluates ρ e R ↔ eval ρ e = R := Redesign02.evaluates_iff

-- 정리 2.3: 1장의 식을 넣어도 값이 그대로다.
example : Redesign01.Expr → Expr := Redesign02.embed
example (ρ : Env) (u : Redesign01.Expr) :
    eval ρ (Redesign02.embed u) = .ok (Redesign01.value ρ u) := Redesign02.eval_embed ρ u

-- 관통 예제: 2장과 3장의 같은 이름은 같은 식·값이다.
example : Redesign02.A = Redesign03.A := rfl
example : Redesign02.B = Redesign03.B := rfl
example : Redesign02.D = Redesign03.D := rfl
example : Redesign02.ρA = Redesign03.ρA := rfl
example : Redesign02.ρD = Redesign03.ρD := rfl
example : Redesign02.sumExpr = Redesign03.sumExpr := rfl
example : Redesign02.bigE = Redesign03.bigE := rfl
