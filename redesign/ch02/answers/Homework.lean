import Redesign02

/-!
# 2장 Homework · 정수 배율과 첫 오류

1장 Homework에서 정한 `scaleMatrix a m`은 모양을 그대로 두고 각 원소에 정수 `a`를 곱한다.
이번에는 덧셈과 스칼라곱을 함께 쓸 수 있는 언어를 평가한다. 공용 `Redesign02.Scale`을 가져와
`SExpr`의 마지막 생성자 `scale`, `seval`의 마지막 계산식, `SEvaluates`의 두 새 규칙을 쓴다.
-/

namespace Redesign02

open Chapter01 (Matrix transpose view)
open Chapter02 (Env addMatrices)
open Redesign01 (scaleMatrix transpose_scale)

/-! ## 과제 1　규칙을 두 줄로 적기

자식이 성공하는 경우와 실패하는 경우를 나누어 종이에 추론 규칙을 적는다.
그 아래에 계산식 하나를 `do`로 적는다. 그다음 `scaleOk`, `scaleError`, `seval_scale`과 대조한다.
배율 0을 주어도 자식의 유도를 요구하는지 확인한다.

## 과제 2　정리 2.2에 가지 더하기

두 방향의 이전 가지는 주어진다. 앞 방향에서 새 규칙마다 전제 유도로부터 얻은 귀납가정이 무엇인지
쓴 뒤, 그 등식으로 `seval_scale`을 계산한다. 뒤 방향에서는 자식의 계산 결과에 따라
두 가지로 나누고 자식의 귀납가정을 갈래에 맞게 고친다.
-/

theorem seval_trans (ρ : Env) (e : SExpr) :
    seval ρ (.trans e) = (seval ρ e).bind (fun m => .ok (transpose m)) := rfl

theorem seval_add (ρ : Env) (l r : SExpr) :
    seval ρ (.add l r) =
      (seval ρ l).bind fun a => (seval ρ r).bind fun b => addMatrices a b := rfl

/-! ScaleOk는 자식의 ok(m) 유도를 받아 ok(scaleMatrix a m)을 낸다.
ScaleError는 자식의 error(d) 유도를 받아 같은 error(d)를 낸다.
계산식은 `do let m ← seval ρ e` 다음 줄에 `return scaleMatrix a m`을 쓴다.
귀납의 정방향에서는 각각 자식 계산을 성공과 오류의 등식으로 고친다.
거꾸로는 그 계산의 결과부터 보고 어느 규칙을 쓸지 고른다. -/

theorem SEvaluates.toSeval {ρ : Env} {e : SExpr} {R : Result} (h : SEvaluates ρ e R) :
    seval ρ e = R := by
  induction h with
  | lit m => exact rfl
  | var x => exact rfl
  | transOk _ ih =>
    rw [seval_trans, ih]
    rfl
  | transError _ ih =>
    rw [seval_trans, ih]
    rfl
  | addLeftError _ _ ih =>
    rw [seval_add, ih]
    rfl
  | addRightError _ _ ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
  | addOk _ _ hr hc ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_ok _ _ hr hc
  | addMismatch _ _ hne ihL ihR =>
    rw [seval_add, ihL]
    simp only [Except.bind, ihR]
    exact addMatrices_mismatch _ _ hne
  | scaleOk a _ ih =>
    rw [seval_scale, ih]
    rfl
  | scaleError a _ ih =>
    rw [seval_scale, ih]
    rfl

theorem seval_has_derivation (ρ : Env) (e : SExpr) : SEvaluates ρ e (seval ρ e) := by
  induction e with
  | lit m => exact .lit m
  | var x => exact .var x
  | trans e ih =>
    rw [seval_trans]
    cases h : seval ρ e with
    | ok m =>
      rw [h] at ih
      exact .transOk ih
    | error d =>
      rw [h] at ih
      exact .transError ih
  | add l r ihL ihR =>
    rw [seval_add]
    cases hl : seval ρ l with
    | error d =>
      rw [hl] at ihL
      exact .addLeftError r ihL
    | ok a =>
      rw [hl] at ihL
      simp only [Except.bind]
      cases hr : seval ρ r with
      | error d =>
        rw [hr] at ihR
        exact .addRightError ihL ihR
      | ok b =>
        rw [hr] at ihR
        simp only []
        by_cases h : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b h.1 h.2]
          exact .addOk ihL ihR h.1 h.2
        · rw [addMatrices_mismatch a b h]
          exact .addMismatch ihL ihR h
  | scale a e ih =>
    rw [seval_scale]
    cases h : seval ρ e with
    | ok m =>
      rw [h] at ih
      exact .scaleOk a ih
    | error d =>
      rw [h] at ih
      exact .scaleError a ih

theorem sevaluates_iff {ρ : Env} {e : SExpr} {R : Result} :
    SEvaluates ρ e R ↔ seval ρ e = R :=
  ⟨SEvaluates.toSeval, fun h => h ▸ seval_has_derivation ρ e⟩

/-! ## 과제 3　0을 곱하기 전에

`0·(x+⟨B⟩)`는 `ρA`에서 2×3 영행렬을 낸다. 어떤 환경에서도 같은 2×3 영행렬을
돌려주도록 바꾸는 후보를 생각해 보라. `ρD`가 그 후보를 반박하는 이유를 규칙의 이름과 함께 설명한다.
-/

def zeroTimesSum : SExpr := .scale 0 (.add (.var "x") (.lit B))
def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_ok : seval ρA zeroTimesSum = .ok (scaleMatrix 0 S) := rfl

theorem zero_entries : view (scaleMatrix 0 S) = view Z23 := rfl

/-! A-dim(addMismatch)이 먼저 (3×1,2×3)을 낸다. ScaleError가 그 오류를 전달하므로
성공은 나올 수 없다. 배율 0도 ScaleError의 가능한 배율 가운데 하나다. -/

theorem zero_error : SEvaluates ρD zeroTimesSum (.error dDB) := .scaleError 0 (.addMismatch (.var "x") (.lit B) (fun h => by cases h.1))

theorem zero_const_differs : seval ρD zeroTimesSum ≠ seval ρD (.lit Z23) := by
  intro h
  cases h

/-! ## 과제 4　전치와 스칼라곱

1장 Homework에서 증명한 `transpose_scale`은 행렬 두 개를 비교한다.
이 법칙을 식에 적용한다. 자식이 실패할 때에도 두 식이 같은 결과를 내는 이유를 쓴다.
-/

/-! 자식이 오류면 어느 바깥 연산도 행렬을 받지 않으므로 두 식은 같은 오류를 낸다.
성공일 때 두 번의 성공 갈래를 펼치면 1장의 좌표 법칙이 남는다. -/

theorem seval_trans_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.trans (.scale a e)) = seval ρ (.scale a (.trans e)) := by
  rw [seval_trans, seval_scale, seval_scale, seval_trans]
  cases seval ρ e with
  | ok m => simp only [Except.bind, transpose_scale]
  | error d => rfl

end Redesign02
