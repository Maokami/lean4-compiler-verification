import Chapter01.Start

/-!
# 1장 「행렬 식과 값」의 Lean 모듈 (개편판)

본문 `redesign/ch01/ko.html`이 인용하는 정의와 정리다. `-- book:이름` … `-- book:end`로 묶은 조각이 본문에 그대로 실린다.
`Matrix`, `transpose`, `transpose_entry`, `transpose_twice`는 `pilot/Chapter01`의 기존 선언이며 여기서 다시 쓰지 않는다.

2장 이후가 가져가는 것은 `Redesign01.Expr`(리터럴·변수·전치), `Redesign01.Env`, `Redesign01.value`,
`Redesign01.scaleMatrix`다. 덧셈과 오류는 2장의 `Chapter02.Expr`·`eval`이 맡고, 둘을 잇는 포함 사상과 정리 2.3은 2장이 소유한다.
-/

namespace Redesign01

open Chapter01 (Matrix transpose transpose_twice)

-- book:Expr
inductive Expr where
  | lit (matrix : Matrix)
  | var (name : String)
  | trans (child : Expr)
-- book:end

-- book:Env
abbrev Env := String → Matrix
-- book:end

-- book:value
def value (ρ : Env) : Expr → Matrix
  | .lit m => m
  | .var x => ρ x
  | .trans e => transpose (value ρ e)
-- book:end

-- book:value_eqs
theorem value_lit (ρ : Env) (m : Matrix) : value ρ (.lit m) = m := rfl

theorem value_var (ρ : Env) (x : String) : value ρ (.var x) = ρ x := rfl

theorem value_trans (ρ : Env) (e : Expr) :
    value ρ (.trans e) = transpose (value ρ e) := rfl
-- book:end

-- book:value_trans_trans
theorem value_trans_trans (ρ : Env) (e : Expr) :
    value ρ (.trans (.trans e)) = value ρ e := by
  rw [value_trans, value_trans, transpose_twice]
-- book:end

-- book:scaleMatrix
def scaleMatrix (a : Int) (m : Matrix) : Matrix :=
  ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩
-- book:end

end Redesign01
