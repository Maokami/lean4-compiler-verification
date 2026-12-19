import Chapter08

open Chapter01 (shape transpose)
open Chapter02 (Expr Env evalRight sumMatrix addMatrices_ok)
open Chapter08 (Shape ShapeEnv HasShape Fits)

-- 오른쪽 자식을 먼저 평가하는 evalRight의 안전성 · safety of evalRight, which evaluates the right child first
theorem safe_right {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, evalRight ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · simp only [evalRight, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr => sorry
