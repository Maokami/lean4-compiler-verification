import Chapter01

open Chapter01

-- 뒤 장이 쓰는 Chapter01.transpose_scale과 이름을 나눈다 · Kept apart from Chapter01.transpose_scale
namespace C01Swap

theorem scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m := by
  sorry

theorem transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := by
  sorry

end C01Swap
