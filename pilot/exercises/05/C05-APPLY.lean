import Chapter05

open Chapter02 (Expr)
open Chapter04
open Chapter05

def four : Expr := .trans (.trans (.trans (.trans (.var "x"))))
def mixed : Expr := .add (.trans (.var "x")) (.trans (.lit B))

-- (1a) opt four의 결과 식 · The expression opt four returns
def ex1aAnswer : Expr := sorry

theorem ex1a : opt four = ex1aAnswer := sorry

-- (1b) 규칙을 두 번 쓴다 · Use the rules twice
theorem ex1b : Steps four (.var "x") := sorry

-- (1c), (1d)
theorem ex1c : NoPair mixed := sorry

theorem ex1d : opt mixed = mixed := sorry
