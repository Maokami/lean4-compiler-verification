import Chapter01
open Chapter01

example (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans (.trans e))) = value ρ (.trans e) := value_three ρ e
#print axioms value_three
