def book : List Nat → Nat → Except String Nat
  | [], seats => .ok seats
  | n :: ns, seats => if n ≤ seats then book ns (seats - n) else .error "full"

theorem batch (xs ys : List Nat) (seats : Nat) :
    book (xs ++ ys) seats = (book xs seats >>= book ys) := by
  induction xs generalizing seats with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : n ≤ seats <;> simp [book, h, ih] <;> rfl
