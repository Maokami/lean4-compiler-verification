/-- info: (3, 3) -/
#guard_msgs in
-- book:addValues
#eval (3 + 0, 0 + 3)
-- book:end

-- book:addRight
example (n : Nat) : n + 0 = n := by rfl
-- book:end

-- book:addLeftAttempt
/--
error: Tactic `rfl` failed: The left-hand side
  0 + n
is not definitionally equal to the right-hand side
  n

n : Nat
⊢ 0 + n = n
-/
#guard_msgs in
example (n : Nat) : 0 + n = n := by rfl
-- book:end

-- book:addLeftProof
example (n : Nat) : 0 + n = n := by
  exact Nat.zero_add n
-- book:end
