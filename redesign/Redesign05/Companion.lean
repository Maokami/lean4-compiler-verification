import Redesign05.Core

/-!
# 5장의 긴 보조 증명 (동반 파일)

본문은 이 파일의 정리 진술만 싣고 증명은 여기에 둔다. 3장 동반 파일에서 본 `obtain`과
본문에서 쓰지 않는 `subst`, `funext`가 나온다. 각 전술의 역할은 줄 끝 주석에 적었다.
-/

namespace Redesign05

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env eval addMatrices)
open Redesign04 (Instr Stack VMError step run run_append)

/-! ## 구판의 직접 귀납: 시작 스택과 후속 코드를 함께 일반화한다 -/

-- book:compile_correct_direct
theorem compile_correct_direct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s k with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) =
            match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error d => .error (.eval d)
        simp only [step]
        cases addMatrices a b <;> rfl
-- book:end

/-! ## 성공하는 입력에서는 `rightFirst`도 같은 값을 남긴다 -/

-- book:addMatrices_swap
theorem addMatrices_swap {a b m : Matrix} (h : addMatrices a b = .ok m) :
    addMatrices b a = .ok m := by
  obtain ⟨ra, ca, fa⟩ := a  -- 구조체를 두 축과 원소 함수로 푼다
  obtain ⟨rb, cb, fb⟩ := b
  unfold addMatrices at h ⊢
  by_cases hr : ra = rb
  · subst hr  -- 행의 수가 같으면 한 이름으로 합친다
    by_cases hc : ca = cb
    · subst hc
      simp only [↓reduceDIte] at h ⊢
      rw [← h]
      congr 2
      funext i j  -- 두 원소 함수가 같음을 좌표마다 보인다
      exact Int.add_comm _ _
    · simp [hc] at h
  · simp [hr] at h
-- book:end

-- book:rightFirst_ok
theorem rightFirst_ok (ρ : Env) (e : Expr) (m : Matrix) (s : Stack)
    (h : eval ρ e = .ok m) : run ρ (rightFirst e) s = .ok (m :: s) := by
  induction e generalizing m s with
  | lit m' => cases h; rfl
  | var x => cases h; rfl
  | trans c ih =>
    cases hc : eval ρ c with
    | error d =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
    | ok n =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
      rw [rightFirst, run_append, ih n s hc]
      rfl
  | add l r ihL ihR =>
    cases hl : eval ρ l with
    | error d =>
      simp only [eval, hl] at h
      cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d =>
        simp only [eval, hl, hr] at h
        cases h
      | ok b =>
        simp only [eval, hl, hr] at h
        change addMatrices a b = .ok m at h
        rw [rightFirst, List.append_assoc, run_append, ihR b s hr]
        change run ρ (rightFirst l ++ [.add]) (b :: s) = _
        rw [run_append, ihL a (b :: s) hl]
        change run ρ [.add] (a :: b :: s) = _
        simp only [run, step, addMatrices_swap h]
        rfl
-- book:end

end Redesign05
