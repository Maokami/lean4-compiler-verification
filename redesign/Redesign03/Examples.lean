import Redesign03.Core

/-!
# 3장의 관통 예제와 반례 (시범판)

본문의 손계산·유도·반례가 실제로 성립함을 `#guard`와 정리로 고정한다.
수치를 바꾸려면 본문의 해당 표와 이 파일을 함께 바꾼다.
-/

namespace Redesign03

open Chapter01 (Matrix sample column transpose view)
open Chapter02 (Expr Env eval inputs observe Observation EvalError)

/-! ## 관통 예제 $A, B, D, S, E$ -/

-- book:matrices
def A : Matrix := sample
def D : Matrix := column
def B : Matrix := ⟨2, 3, fun _ _ => 1⟩
-- book:end

-- book:envs
def ρA : Env := inputs A D
def ρD : Env := inputs D D
-- book:end

-- book:sumExpr
def sumExpr : Expr := .add (.var "x") (.lit B)
def bigE : Expr := .trans (.trans sumExpr)
-- book:end

-- 행렬 값: A, D, B, 합 S와 두 전치
#guard view A == ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard view D == ((3, 1), [[2], [1], [0]])
#guard view B == ((2, 3), [[1, 1, 1], [1, 1, 1]])

-- E의 두 입력: 성공 S, 첫 오류 mismatch (3×1, 2×3)
#guard observe ρA sumExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρA (.trans sumExpr) == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])
#guard observe ρA bigE == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD sumExpr == .error (.shapeMismatch (3, 1) (2, 3))
#guard observe ρD bigE == .error (.shapeMismatch (3, 1) (2, 3))

-- 접은 식과 E는 두 환경에서 같은 관찰을 낸다
#guard observe ρA (opt bigE) == observe ρA bigE
#guard observe ρD (opt bigE) == observe ρD bigE

/-! ## §3.1 `x+⟨B⟩`와 `⟨B⟩+x` -/

-- book:swapExpr
def swapExpr : Expr := .add (.lit B) (.var "x")
-- book:end

#guard observe ρA swapExpr == .ok ((2, 3), [[-1, 0, 1], [2, 3, 4]])
#guard observe ρD swapExpr == .error (.shapeMismatch (2, 3) (3, 1))

-- book:not_equiv_comm
theorem not_equiv_comm : ¬ sumExpr ≈ swapExpr :=
  not_equiv_of_observe (ρ := ρD) (by decide)
-- book:end

/-! ## §3.2 손 유도 -/

-- book:derivations
example : Rewrites bigE sumExpr := .pair _

example : Rewrites (.add (.lit B) (.trans (.trans (.var "x")))) swapExpr := .inR _ (.pair _)

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .pair _

example : Rewrites (.trans (.trans (.trans (.var "x")))) (.trans (.var "x")) := .inT (.pair _)
-- book:end

-- book:two_results
def twoPairs : Expr := .add (.trans (.trans (.var "x"))) (.trans (.trans (.var "y")))

example : Rewrites twoPairs (.add (.var "x") (.trans (.trans (.var "y")))) := .inL _ (.pair _)

example : Rewrites twoPairs (.add (.trans (.trans (.var "x"))) (.var "y")) := .inR _ (.pair _)

theorem two_results_differ :
    Expr.add (.var "x") (.trans (.trans (.var "y"))) ≠
      Expr.add (.trans (.trans (.var "x"))) (.var "y") := by
  intro h
  cases h

example : Steps twoPairs (.add (.var "x") (.var "y")) :=
  .step (.inL _ (.pair _)) (.step (.inR _ (.pair _)) (.refl _))

example : Steps twoPairs (.add (.var "x") (.var "y")) :=
  .step (.inR _ (.pair _)) (.step (.inL _ (.pair _)) (.refl _))
-- book:end

-- 같은 판단을 문맥으로 읽기 (rewrites_iff_ctx의 사례)
example : ∃ (C : Ctx) (d : Expr),
    Expr.add (.lit B) (.trans (.trans (.var "x"))) = plug C (.trans (.trans d)) ∧
    swapExpr = plug C d := ⟨.addR (.lit B) .hole, .var "x", rfl, rfl⟩

-- book:badPair
inductive BadRewrites : Expr → Expr → Prop where
  | pair (d : Expr) : BadRewrites (.trans d) d

theorem BadRewrites.not_sound : ¬ ∀ {u v : Expr}, BadRewrites u v → u ≈ v := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (by decide) (h (BadRewrites.pair (.var "x")))
-- book:end

/-! ## §3.3 InR 경우의 두 입력 -/

-- 왼쪽이 성공하고 오른쪽 안쪽에서 고친다: ⟨B⟩ + T(T(x)), x = D
#guard observe ρD (.add (.lit B) (.trans (.trans (.var "x")))) == .error (.shapeMismatch (2, 3) (3, 1))
-- 왼쪽이 먼저 실패한다: (⟨B⟩ + ⟨D⟩) + T(T(x))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.trans (.trans (.var "x")))) ==
  .error (.shapeMismatch (2, 3) (3, 1))
#guard observe ρA (.add (.add (.lit B) (.lit D)) (.var "x")) ==
  .error (.shapeMismatch (2, 3) (3, 1))

/-! ## §3.5 `opt`의 손계산 -/

-- book:opt_examples
example : opt (.trans (.var "x")) = .trans (.var "x") := rfl
example : opt (.trans (.trans (.var "x"))) = .var "x" := rfl
example : opt (.trans (.trans (.trans (.var "x")))) = .trans (.var "x") := rfl
example : opt bigE = sumExpr := rfl
-- book:end

/-! ## §3.6 항등 변환과 `badDrop` -/

-- book:walk_trans_id
theorem walk_trans_id (e : Expr) : walk Expr.trans e = e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih => simp only [walk, ih]
  | add l r ihL ihR => simp only [walk, ihL, ihR]

theorem walk_trans_equiv (e : Expr) : walk Expr.trans e ≈ e :=
  walk_equiv Expr.trans (fun _ => equiv_refl _) e
-- book:end

-- book:badDrop_law
theorem badDrop_breaks_law : ¬ ∀ c, badDrop c ≈ .trans c := by
  intro h
  exact not_equiv_of_observe (ρ := ρA) (u := badDrop (.var "x")) (by decide) (h (.var "x"))

theorem walk_badDrop_unsound :
    ¬ walk badDrop (.trans (.var "x")) ≈ .trans (.var "x") :=
  not_equiv_of_observe (ρ := ρA) (u := walk badDrop (.trans (.var "x"))) (by decide)
-- book:end

-- book:badDrop_normal
theorem badDrop_normal (e : Expr) : NoPair (walk badDrop e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
-- book:end

#guard observe ρA (badDrop (.var "x")) == .ok ((2, 3), [[-2, -1, 0], [1, 2, 3]])
#guard observe ρA (.trans (.var "x")) == .ok ((3, 2), [[-2, 1], [-1, 2], [0, 3]])

-- 대칭 정사각행렬은 badDrop을 가리고, 비대칭 정사각행렬은 원소로 드러낸다
def symmetric : Matrix := ⟨2, 2, fun i j => Int.ofNat (i.val + j.val)⟩
def asymmetric : Matrix := ⟨2, 2, fun i j => Int.ofNat (2 * i.val + j.val)⟩
#guard observe (inputs symmetric symmetric) (badDrop (.var "x")) ==
  observe (inputs symmetric symmetric) (.trans (.var "x"))
#guard observe (inputs asymmetric asymmetric) (badDrop (.var "x")) !=
  observe (inputs asymmetric asymmetric) (.trans (.var "x"))
#guard observe (inputs asymmetric asymmetric) (.trans (.var "x")) ==
  .ok ((2, 2), [[0, 2], [1, 3]])

/-! ## §3.7 이상하지만 흥미로운 동치 네 개 -/

-- book:strange1
theorem strange1 :
    Expr.trans (.add (.lit B) (.lit D)) ≈ Expr.add (.lit B) (.lit D) :=
  fun _ => rfl
-- book:end

-- book:strange3
def distLeft : Expr := .add (.trans (.var "x")) (.trans (.var "y"))
def distRight : Expr := .trans (.add (.var "x") (.var "y"))

theorem not_equiv_dist : ¬ distLeft ≈ distRight :=
  not_equiv_of_observe (ρ := ρA) (by decide)
-- book:end

#guard observe ρA distLeft == .error (.shapeMismatch (3, 2) (1, 3))
#guard observe ρA distRight == .error (.shapeMismatch (2, 3) (3, 1))

-- 두 입력이 각자 정사각형이면 두 식의 오류가 같다 (2×2, 3×3)
def sq2 : Matrix := ⟨2, 2, fun _ _ => 1⟩
def sq3 : Matrix := ⟨3, 3, fun _ _ => 1⟩
#guard observe (inputs sq2 sq3) distLeft == .error (.shapeMismatch (2, 2) (3, 3))
#guard observe (inputs sq2 sq3) distRight == .error (.shapeMismatch (2, 2) (3, 3))

-- 성공하는 입력에서는 값이 같다 (같은 모양의 두 행렬)
#guard observe (inputs A A) distLeft == observe (inputs A A) distRight
#guard observe (inputs A B) distLeft == observe (inputs A B) distRight
#guard observe (inputs A B) distRight == .ok ((3, 2), [[-1, 2], [0, 3], [1, 4]])

-- book:zeroRows
def Z03 : Matrix := ⟨0, 3, fun i _ => i.elim0⟩
def Z00 : Matrix := ⟨0, 0, fun i _ => i.elim0⟩

theorem not_equiv_zero : ¬ Expr.lit Z03 ≈ Expr.lit Z00 :=
  not_equiv_of_observe (ρ := ρA) (by decide)
-- book:end

#guard Chapter01.toRows Z03 == Chapter01.toRows Z00
-- 같은 0×3과 0×0이어도 문맥에서는 갈린다
#guard observe ρA (.add (.lit Z03) (.lit Z03)) == .ok ((0, 3), [])
#guard observe ρA (.add (.lit Z03) (.lit Z00)) == .error (.shapeMismatch (0, 3) (0, 0))
#guard observe ρA (.lit Z03) == .ok ((0, 3), [])
#guard observe ρA (.lit Z00) == .ok ((0, 0), [])

/-! ## §3.8 한계: `T(x)+T(y)`는 이 장의 규칙으로 줄지 않는다 -/

example : opt distLeft = distLeft := rfl

/-! ## §3.9 공리 점검 -/

-- book:axioms
#print axioms Rewrites.sound
#print axioms opt_equiv
#print axioms opt_normal
-- book:end

/-! ## §3.5 `rw`의 함정 -/

-- book:pitfall_rw
example {ρ : Env} (f : Expr → Expr)
    (law : ∀ c, eval ρ (f c) = (eval ρ c).map transpose)
    (c : Expr) (ih : eval ρ (walk f c) = eval ρ c) :
    eval ρ (walk f (.trans c)) = eval ρ (.trans c) := by
  fail_if_success rw [law]
  change eval ρ (f (walk f c)) = (eval ρ c).map transpose
  fail_if_success rw [ih]
  rw [law, ih]
-- book:end

end Redesign03
