import Chapter07
namespace CheckC07Length

example (e : Chapter02.Expr) : (Chapter07.compile e).length = Chapter05.size e :=
  compile_length e
example (e : Chapter02.Expr) : (Chapter07.rightFirst e).length = Chapter05.size e :=
  rightFirst_length e

end CheckC07Length

#print axioms compile_length
#print axioms rightFirst_length
