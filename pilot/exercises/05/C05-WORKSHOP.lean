import Chapter05.Workshop

open Chapter05.Workshop (book)

theorem batch (xs ys : List Nat) (seats : Nat) :
    book (xs ++ ys) seats = (book xs seats >>= book ys) := by
  done
