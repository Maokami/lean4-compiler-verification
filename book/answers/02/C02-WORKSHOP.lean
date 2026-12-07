def route (lookup : Except String Nat) : Except String Nat :=
  match lookup with
  | .error reason => .error reason
  | .ok n => .ok (n + 1)

theorem parcelRoute : (∀ n, route (.ok n) = .ok (n + 1)) ∧
    (∀ msg, route (.error msg) = .error msg) := by
  constructor <;> intro x <;> rfl
