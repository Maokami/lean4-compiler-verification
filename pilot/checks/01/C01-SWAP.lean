import Chapter01
open Chapter01
open C01Swap

theorem checked_scale_shape (a : Int) (m : Matrix) : shape (scaleMatrix a m) = shape m :=
  scale_shape a m
theorem checked_transpose_scale (a : Int) (m : Matrix) :
    transpose (scaleMatrix a m) = scaleMatrix a (transpose m) := C01Swap.transpose_scale a m
#print axioms checked_scale_shape
#print axioms checked_transpose_scale
