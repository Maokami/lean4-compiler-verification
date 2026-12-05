import Chapter03.Core

namespace Chapter03

open Chapter01 (Matrix sample column transpose)
open Chapter02 (Expr Env eval inputs observe)

def sampleTree : Expr := .add (.trans (.var "x")) (.var "y")

def duplicateAtRoot : Expr → Expr
  | .add l _ => .add (rebuild l) (rebuild l)
  | e => rebuild e

def compareCandidates (y : Matrix) :=
  let ρ := inputs sample y
  (observe ρ (rebuild sampleTree), observe ρ (duplicateAtRoot sampleTree))

-- book:runCandidates
#eval compareCandidates (transpose sample)
#eval compareCandidates ⟨3, 2, fun _ _ => 1⟩
#eval compareCandidates column
-- book:end

theorem eval_rebuild (ρ : Env) (e : Expr) : eval ρ (rebuild e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name => rfl
  | trans child ih =>
    simp only [rebuild, eval]
    rw [ih]
  | add left right ihLeft ihRight =>
    simp only [rebuild, eval]
    rw [ihLeft, ihRight]

end Chapter03
