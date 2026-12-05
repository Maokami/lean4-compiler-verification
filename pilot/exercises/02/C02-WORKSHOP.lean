def route (lookup : Except String Nat) : Except String Nat :=
  lookup

theorem parcelRoute : (∀ n, route (.ok n) = .ok (n + 1)) ∧
    (∀ msg, route (.error msg) = .error msg) := by
  done
