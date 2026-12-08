import Chapter02

open Chapter01 (Matrix)
open Chapter02

theorem order_E_A : evalRight ρA bigE = .ok S := sorry

theorem order_E_D : evalRight ρD bigE = .error (.shapeMismatch (3, 1) (2, 3)) := sorry

-- ⟨B⟩+x의 성공 값 · The successful value of ⟨B⟩+x
def swapAnswer : Matrix := sorry

theorem order_swap_A : evalRight ρA swapExpr = .ok swapAnswer := sorry

theorem order_swap_D :
    evalRight ρD swapExpr = .error (.shapeMismatch (2, 3) (3, 1)) := sorry
