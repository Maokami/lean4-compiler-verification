import Chapter05
namespace CheckC05Idempotent

open Chapter02 (Expr)

example (e : Expr) (h : Chapter05.NoPair e) : Chapter05.opt e = e := opt_fixed e h
example (e : Expr) : Chapter05.opt (Chapter05.opt e) = Chapter05.opt e := opt_idem e

end CheckC05Idempotent

#print axioms opt_fixed
#print axioms opt_idem
