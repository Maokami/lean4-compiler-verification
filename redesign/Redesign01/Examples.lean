import Redesign01.Core

/-!
# 1장의 관통 예제와 반례

본문의 손계산·반례·경계 사례가 실제로 성립함을 `#guard`와 정리로 고정한다. 수치를 바꾸려면 본문의 해당 표와 이 파일을 함께 바꾼다.
`#eval`의 출력은 본문의 `class="out"` 블록과 `tools/redesign_ch01.py verify`가 대조한다.
-/

namespace Redesign01

open Chapter01 (Matrix sample column transpose transpose_twice view shape)

/-! ## 관통 예제 A, D, B와 두 환경 -/

-- book:matrices
def A : Matrix := sample
def D : Matrix := column
-- book:end

-- book:matrixB
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
-- book:end

-- book:inputs
def inputs (x y : Matrix) : Env :=
  fun name => if name == "x" then x else y

def ρA : Env := inputs A D
def ρD : Env := inputs D D
-- book:end

-- book:doubleT
def doubleT : Expr := .trans (.trans (.var "x"))
-- book:end

-- book:evalDoubleT
#eval view (value ρA doubleT)
#eval view (value ρD doubleT)
-- book:end

-- book:checks
#check @transpose_twice
#check Fin 3
#check transpose_twice A
-- book:end

-- book:natSub
def natSample : Matrix := ⟨2, 3, fun i j => Int.ofNat (3 * i.val + j.val - 2)⟩

#eval view natSample
-- book:end

-- book:exprs
def tx : Expr := .trans (.var "x")
def tD : Expr := .trans (.lit D)
-- book:end

#guard view natSample == ((2, 3), [[0, 0, 0], [1, 2, 3]])
#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])
#guard view (transpose A) == ((3, 2), [[-2, 1], [-1, 2], [0, 3]])
#guard view (transpose D) == ((1, 3), [[2, 1, 0]])
#guard view (transpose (transpose A)) == view A
#guard view (transpose (transpose D)) == view D
#guard view (value ρA doubleT) == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view (value ρD doubleT) == ((3, 1), [[2], [1], [0]])
#guard view (value ρA (.trans (.var "x"))) == ((3, 2), [[-2, 1], [-1, 2], [0, 3]])
#guard view (value ρA (.var "y")) == view D

/-! ## 가짜 전치: T(T(x))를 T(x)로 바꾸면 -/

-- book:trialMatrices
def P : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def Q : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
-- book:end

-- book:trial
def twice (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) doubleT)

def once (m : Matrix) : (Nat × Nat) × List (List Int) :=
  view (value (fun _ => m) (.trans (.var "x")))

#eval [twice P, once P]
#eval [twice A, once A]
#eval [twice Q, once Q]
-- book:end

#guard twice P == ((2, 2), [[0, 1], [1, 2]])
#guard once P == ((2, 2), [[0, 1], [1, 2]])
#guard twice A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard once A == ((3, 2), [[-2, 1], [-1, 2], [0, 3]])
#guard twice Q == ((2, 2), [[0, 1], [2, 3]])
#guard once Q == ((2, 2), [[0, 2], [1, 3]])

-- book:undetected
theorem undetected : once P = twice P := by decide
theorem shape_detects : (once A).1 ≠ (twice A).1 := by decide
theorem entry_detects : (once Q).1 = (twice Q).1 ∧ (once Q).2 ≠ (twice Q).2 := by decide
-- book:end

/-! ## 경계 사례 -/

-- book:emptyMatrices
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z30 : Matrix := ⟨3, 0, fun _ j => j.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

#eval view Z03
#eval view Z30
#eval view Z00
#eval view (transpose Z03)
-- book:end

#guard view Z03 == ((0, 3), [])
#guard view Z30 == ((3, 0), [[], [], []])
#guard view Z00 == ((0, 0), [])
#guard view (transpose Z03) == view Z30
#guard view (transpose (transpose Z03)) == view Z03
#guard (view Z03).2 == (view Z00).2 && (view Z03).1 != (view Z00).1

#guard view (transpose P) == view P
#guard view (transpose Q) == ((2, 2), [[0, 2], [1, 3]])
#guard view (transpose Q) != view Q
#guard shape (transpose A) != shape A

-- book:oneByOne
def single : Matrix := ⟨1, 1, fun _ _ => 7⟩
theorem single_symmetric : view (transpose single) = view single := by decide
-- book:end

/-! ## 모양이 맞는 덧셈 미리 보기 (§1.7) -/

#guard view (⟨2, 3, fun i j => A.entry i j + B.entry i j⟩ : Matrix) == ((2, 3), [[-1, 0, 1], [2, 3, 4]])

end Redesign01
