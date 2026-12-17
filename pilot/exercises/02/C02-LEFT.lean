import Chapter02

open Chapter02

-- twoErrors가 ρA에서 내는 오류 · The error of twoErrors in ρA
def firstError₁ : EvalError := sorry
-- lateError가 ρA에서 내는 오류 · The error of lateError in ρA
def firstError₂ : EvalError := sorry

theorem first₁ : eval ρA twoErrors = .error firstError₁ := sorry

theorem first₂ : eval ρA lateError = .error firstError₂ := sorry
