open Chapter02 (Env Expr eval)
open Chapter03 (wrapVariables)

example : ∀ (ρ : Env) (e : Expr), eval ρ (wrapVariables e) = eval ρ e := eval_wrap
#print axioms eval_wrap
