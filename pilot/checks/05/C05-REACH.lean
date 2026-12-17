import Chapter05
namespace CheckC05Reach

open Chapter02 (Expr)

example (e : Expr) : Chapter04.Steps e (Chapter05.opt e) := opt_steps e

end CheckC05Reach

#print axioms opt_steps
