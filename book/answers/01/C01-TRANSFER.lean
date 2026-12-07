import Chapter01.Start

open Chapter01

theorem four_transposes (m : Matrix) :
    transpose (transpose (transpose (transpose m))) = m := by
  rw [transpose_twice m, transpose_twice m]
