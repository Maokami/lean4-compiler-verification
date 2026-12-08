import Redesign02.Scale

/-!
# 스칼라곱 언어 위의 순회 (3·5장 Homework가 함께 쓰는 정의)

3장 Homework 5가 `swalk`와 `scancel`의 성질을 증명하고, 5장 Homework 2가 같은 정의로 번역의 새 가지를 증명한다.
두 시트가 같은 상수를 쓰도록 정의만 여기에 두고, 정리는 각 시트가 소유한다. 소스 `SExpr`는 `Redesign02.Scale`이 소유한다.
-/

namespace Redesign03

open Redesign02 (SExpr)

def swalk (f : SExpr → SExpr) : SExpr → SExpr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (swalk f e)
  | .add l r => .add (swalk f l) (swalk f r)
  | .scale a e => .scale a (swalk f e)

def scancel : SExpr → SExpr
  | .trans d => d
  | c => .trans c

def sopt (e : SExpr) : SExpr := swalk scancel e

end Redesign03
