example : (∀ t, cost (simplify t) = cost t) ∧ (∀ t, simplify (.fee 0 t) = t) := tagRule
#print axioms tagRule

theorem c04CheckedShape :
    (∀ n, simplify (.price n) = .price n) ∧
    (∀ n t, simplify (.fee (n + 1) t) = .fee (n + 1) t) := by
  first
  | exact unchangedTags
  | solve | constructor <;> intros <;> rfl
  | fail "simplify: preserve plain price tags and the complete positive-fee node."

#print axioms c04CheckedShape
