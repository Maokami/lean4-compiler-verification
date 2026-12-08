import Chapter03
namespace CheckC03Idempotent

open Chapter02 (Expr)

example (e : Expr) (h : Chapter03.NoPair e) : Chapter03.opt e = e := opt_fixed e h
example (e : Expr) : Chapter03.opt (Chapter03.opt e) = Chapter03.opt e := opt_idem e

end CheckC03Idempotent

#print axioms opt_fixed
#print axioms opt_idem
