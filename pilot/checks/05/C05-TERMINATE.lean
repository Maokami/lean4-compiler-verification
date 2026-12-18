import Chapter05
namespace CheckC05Terminate

open Chapter02 (Expr)

example {u v : Expr} (h : Chapter04.Rewrites u v) : Chapter05.size v < Chapter05.size u :=
  rewrites_size_lt h
example {u v : Expr} (h : Chapter04.Steps u v) : Chapter05.size v ≤ Chapter05.size u :=
  steps_size_le h

end CheckC05Terminate

#print axioms rewrites_size_lt
#print axioms steps_size_le
