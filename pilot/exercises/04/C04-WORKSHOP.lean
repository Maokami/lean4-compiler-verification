inductive Tag where
  | price (n : Nat)
  | fee (n : Nat) (inner : Tag)

def cost : Tag → Nat
  | .price n => n
  | .fee n t => cost t + n

def simplify (t : Tag) := t

theorem tagRule : (∀ t, cost (simplify t) = cost t) ∧ (∀ t, simplify (.fee 0 t) = t) := by
  done

-- 선택 · Optional: supply this proof if your unchanged cases need a lemma.
-- theorem unchangedTags :
--     (∀ n, simplify (.price n) = .price n) ∧
--     (∀ n t, simplify (.fee (n + 1) t) = .fee (n + 1) t) := by
--   ...
