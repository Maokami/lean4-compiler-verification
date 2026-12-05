inductive Tag where
  | price (n : Nat)
  | fee (n : Nat) (inner : Tag)

def cost : Tag → Nat
  | .price n => n
  | .fee n t => cost t + n

def simplify : Tag → Tag
  | .fee 0 t => t
  | t => t

theorem tagRule : (∀ t, cost (simplify t) = cost t) ∧ (∀ t, simplify (.fee 0 t) = t) := by
  constructor
  · intro t
    cases t with
    | price n => rfl
    | fee n t => cases n <;> rfl
  · intro t
    rfl
