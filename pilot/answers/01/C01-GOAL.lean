import Chapter01.Start

open Chapter01

theorem transpose_three (m : Matrix) :
    transpose (transpose (transpose m)) = transpose m := by
  rw [transpose_twice m]
