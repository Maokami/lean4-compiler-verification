import Chapter02
namespace CheckC02Swap

open Chapter01 (view)
open Chapter02

private def computed : Result → (Nat × Nat) × List (List Int)
  | .ok m => view m
  | .error _ => ((0, 0), [])

example : view swapAnswer = computed (evalRight ρA swapExpr) := by
  first
  | decide
  | fail "swapAnswer: evaluate ⟨B⟩+x in ρA and check the shape and each entry."

example : evalRight ρA bigE = .ok S := order_E_A

example : evalRight ρD bigE = .error (.shapeMismatch (3, 1) (2, 3)) := order_E_D

example : evalRight ρA swapExpr = .ok swapAnswer := order_swap_A

example : evalRight ρD swapExpr = .error (.shapeMismatch (2, 3) (3, 1)) := order_swap_D

end CheckC02Swap

#print axioms order_E_A
#print axioms order_E_D
#print axioms swapAnswer
#print axioms order_swap_A
#print axioms order_swap_D
