import Chapter01.Core

namespace Chapter01

-- book:firstRun
#eval view sample
#eval view (transpose sample)
#check (shape (transpose sample) = (3, 2))
-- book:end

theorem computed : shape (transpose sample) = (3, 2) := by
  rfl

def fakeTranspose (m : Matrix) : Matrix := m

-- book:runCandidates
#eval [shape (transpose sample), shape (fakeTranspose sample)]
-- book:end

theorem transpose_entry (m : Matrix) (i : Fin m.cols) (j : Fin m.rows) :
    (transpose m).entry i j = m.entry j i := by
  rfl

theorem transpose_twice (m : Matrix) : transpose (transpose m) = m := by
  cases m
  rfl

end Chapter01
