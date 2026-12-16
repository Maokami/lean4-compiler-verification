import Chapter05

open Chapter01 (Matrix)
open Chapter02 (Expr inputs observe)
open Chapter04
open Chapter05

-- (4a) 두 정사각행렬 · Two square matrices
def blindM : Matrix := sorry
def sharpM : Matrix := sorry

theorem ex4a_blind :
    observe (inputs blindM blindM) (badDrop (.var "x")) =
      observe (inputs blindM blindM) (.trans (.var "x")) := sorry

theorem ex4a_sharp :
    observe (inputs sharpM sharpM) (badDrop (.var "x")) ≠
      observe (inputs sharpM sharpM) (.trans (.var "x")) := sorry

-- (4b)
def xs : Matrix := sorry
def ys : Matrix := sorry

theorem ex4b :
    observe (inputs xs ys) distLeft ≠ observe (inputs xs ys) distRight := sorry
