def advance (hour steps : Nat) := (hour + steps) % 24

theorem clockWrap : advance 23 2 = 1 := by
  done
