import Redesign03.Scale
/-!
# 3장 Scale이 5장 Homework에 약속하는 정의 (통합 계약)

3장과 5장 Homework는 같은 순회 상수를 쓴다. 정리(`swalk_value`, `sopt_equiv` 등)는 각 시트가 소유한다.
-/
open Redesign02 (SExpr)

example (f : SExpr → SExpr) (e : SExpr) : Redesign03.swalk f (.trans e) = f (Redesign03.swalk f e) := rfl
example (f : SExpr → SExpr) (a : Int) (e : SExpr) :
    Redesign03.swalk f (.scale a e) = .scale a (Redesign03.swalk f e) := rfl
example (d : SExpr) : Redesign03.scancel (.trans d) = d := rfl
example (a : Int) (e : SExpr) : Redesign03.scancel (.scale a e) = .trans (.scale a e) := rfl
example (e : SExpr) : Redesign03.sopt e = Redesign03.swalk Redesign03.scancel e := rfl
