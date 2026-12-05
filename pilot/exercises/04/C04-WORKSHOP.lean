inductive Tag where
  | price (n : Nat)
  | fee (n : Nat) (inner : Tag)

def cost : Tag → Nat
  | .price n => n
  | .fee n t => cost t + n

def simplify (t : Tag) := t

theorem tagRule : (∀ t, cost (simplify t) = cost t) ∧ (∀ t, simplify (.fee 0 t) = t) := by
  done
