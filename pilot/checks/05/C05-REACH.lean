import Chapter03
namespace CheckC03Reach

open Chapter02 (Expr)

example (e : Expr) : Chapter03.Steps e (Chapter03.opt e) := opt_steps e

end CheckC03Reach

#print axioms opt_steps
