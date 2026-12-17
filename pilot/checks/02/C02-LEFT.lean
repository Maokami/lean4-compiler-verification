import Chapter02
namespace CheckC02Left

open Chapter02

example : Observation.error firstError₁ = observe ρA twoErrors := by
  first
  | decide
  | fail "firstError₁: 왼쪽부터 평가한다. 전치가 기록된 두 모양을 바꾸는가? · Evaluate the left side first; does a transpose change the recorded shapes?"

example : Observation.error firstError₂ = observe ρA lateError := by
  first
  | decide
  | fail "firstError₂: 왼쪽이 성공하면 오른쪽을 평가한다 · The left side succeeds; evaluate the right side next."

example : eval ρA twoErrors = .error firstError₁ := first₁

example : eval ρA lateError = .error firstError₂ := first₂

end CheckC02Left

#print axioms firstError₁
#print axioms firstError₂
#print axioms first₁
#print axioms first₂
