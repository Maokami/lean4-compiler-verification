import Chapter03

open Chapter02 (Expr)
open Chapter03

-- (2a)
def nested : Expr := .trans (.add (.lit B) (.trans (.trans (.var "x"))))

def ctxN : Ctx := sorry
def dN : Expr := sorry

theorem ex2a : nested = plug ctxN (.trans (.trans dN)) ∧
    Expr.trans (.add (.lit B) (.var "x")) = plug ctxN dN := sorry

theorem ex2a_rewrites : Rewrites nested (.trans (.add (.lit B) (.var "x"))) := sorry

-- (2b)
def pairs3 : Expr :=
  .add (.trans (.trans (.var "y"))) (.trans (.trans (.trans (.var "x"))))

-- 왼쪽 피연산자의 쌍 · The pair in the left operand
def ctxL : Ctx := sorry
def dL : Expr := sorry

-- 오른쪽 세 겹에서 뿌리의 쌍 · The outer pair of the three on the right
def ctxR : Ctx := sorry
def dR : Expr := sorry

-- 오른쪽 세 겹에서 한 겹 안쪽의 쌍 · The inner pair of the three on the right
def ctxI : Ctx := sorry
def dI : Expr := sorry

theorem ex2b : pairs3 = plug ctxL (.trans (.trans dL)) ∧
    pairs3 = plug ctxR (.trans (.trans dR)) ∧
    pairs3 = plug ctxI (.trans (.trans dI)) := sorry

theorem ex2b_same : plug ctxR dR = plug ctxI dI := sorry

theorem ex2b_differ : plug ctxL dL ≠ plug ctxR dR := sorry

-- (2c)
theorem ex2c (v : Expr) :
    ¬ Rewrites (.add (.trans (.var "x")) (.trans (.var "y"))) v := sorry
