namespace Chapter05.Workshop

def book : List Nat → Nat → Except String Nat
  | [], seats => .ok seats
  | n :: ns, seats => if n ≤ seats then book ns (seats - n) else .error "full"

abbrev BatchAppend :=
  ∀ (xs ys : List Nat) (seats : Nat),
    book (xs ++ ys) seats = (book xs seats >>= book ys)

example : book [2, 1] 4 = .ok 1 := rfl
example : book [2, 2] 3 = .error "full" := rfl

end Chapter05.Workshop
