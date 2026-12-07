import Redesign01.Core

/-!
# 스칼라곱의 행렬 법칙 (후속 장이 가져가는 정리)

1장 Homework의 정리 `transpose_scale`의 완성본이다. Homework는 같은 진술을 시트에서 직접 증명하게 하고,
2장 이후 Homework는 이 모듈을 import해 `scaleMatrix`와 이 법칙을 그대로 쓴다.
-/

namespace Redesign01

open Chapter01 (Matrix transpose)

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := rfl

end Redesign01
