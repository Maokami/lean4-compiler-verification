import Redesign03

/-!
# 3장 Homework: 규칙을 넓히기 (시범판)

언어와 규칙을 넓히는 과제다. 각 문항의 `sorry`를 채운다. 풀이는 `redesign/ch03/answers/Homework.lean`에 있다.

실행: `redesign/`에서 `lake env lean ch03/sheets/Homework.lean` (`sorry`가 남아 있으면 경고가 난다).
-/

namespace Redesign03

open Chapter01 (Matrix transpose transpose_twice)
open Chapter02 (Expr Env eval inputs observe)

/-! ## 과제 1　리터럴 접기

규칙에 `T(⟨m⟩) ⟶ ⟨τ(m)⟩`를 더한다. 새 판단 `Rewrites₂`는 `Rewrites`의 네 규칙에 `lit`을 더한 것이다.
(1a) 정리 3.4의 새 가지를 증명한다. (1b) 본문의 `walk_equiv`를 재사용해 리터럴까지 접는 순회의 보존을 얻는다.
어느 자식에서 `walk_equiv`의 가정 `∀ c, f c ≈ T(c)`가 처음으로 새 증명을 요구하는지 `foldLiteral_equiv`의 경우 나눔에서 찾아라.
-/

inductive Rewrites₂ : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites₂ (.trans (.trans d)) d
  | lit (m : Matrix) : Rewrites₂ (.trans (.lit m)) (.lit (transpose m))
  | inT {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites₂ u v → Rewrites₂ (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites₂ u v → Rewrites₂ (.add l u) (.add l v)

theorem Rewrites₂.sound {u v : Expr} (h : Rewrites₂ u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | lit m => sorry
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih

def foldLiteral : Expr → Expr
  | .lit m => .lit (transpose m)
  | .trans d => d
  | c => .trans c

theorem foldLiteral_equiv (c : Expr) : foldLiteral c ≈ .trans c := by
  cases c with
  | lit m => sorry
  | trans d => exact equiv_symm (trans_trans d)
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _

theorem foldLiteral_walk (e : Expr) : walk foldLiteral e ≈ e :=
  walk_equiv foldLiteral foldLiteral_equiv e

/-- `T(⟨B⟩)`에 `opt`는 아무것도 하지 않지만 `walk foldLiteral`은 계산한다. 결과를 적어라. -/
def foldedB : Expr := sorry

theorem foldedB_spec : walk foldLiteral (.trans (.lit B)) = foldedB := sorry

/-! ## 과제 2　고정점과 멱등성

(2a) `NoPair e`이면 `opt e = e`이다. (2b) 이 사실과 정리 3.8로 `opt (opt e) = opt e`를 얻는다.
-/

theorem opt_fixed (e : Expr) (h : NoPair e) : opt e = e := sorry

theorem opt_idem (e : Expr) : opt (opt e) = opt e := sorry

/-! ## 과제 3　`opt e`는 `e`에서 규칙으로 도달한다 (심화)

`Steps`는 `Rewrites`를 0번 이상 쓴 것이다. 아래 세 보조정리는 주어진다. 이를 써서 `opt e`가
`e`에서 규칙 유한 번으로 얻어짐을 증명한다. 그다음 같은 보조정리로 변수마다 전치 두 개를 삽입해도
`Steps`로 원래 식에 돌아옴을 보인다(과제 4의 앞부분).
-/

theorem Steps.append {u v w : Expr} (h₁ : Steps u v) (h₂ : Steps v w) : Steps u w := by
  induction h₁ with
  | refl _ => exact h₂
  | step r _ ih => exact .step r (ih h₂)

theorem Steps.congrT {u v : Expr} (h : Steps u v) : Steps (.trans u) (.trans v) := by
  induction h with
  | refl _ => exact .refl _
  | step r _ ih => exact .step (.inT r) ih

theorem Steps.congrAdd {l l' r r' : Expr} (hl : Steps l l') (hr : Steps r r') :
    Steps (.add l r) (.add l' r') := by
  have left : ∀ {a b : Expr}, Steps a b → Steps (.add a r) (.add b r) := by
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inL r s) ih
  have right : ∀ {a b : Expr}, Steps a b → Steps (.add l' a) (.add l' b) := by
    intro a b h
    induction h with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.inR l' s) ih
  exact (left hl).append (right hr)

theorem opt_steps (e : Expr) : Steps e (opt e) := sorry

/-! ## 과제 4　변수마다 전치 두 개 넣기

`wrapVars`는 모든 변수 잎을 `T(T(x))`로 바꾼다. (4a) `Steps`로 원래 식에 돌아옴을 보인다.
(4b)는 그 결과로 따라 나온다. 규칙의 말로는 무엇이 일어났는지 한 문장으로 적어라.
-/

def wrapVars : Expr → Expr
  | .lit m => .lit m
  | .var x => .trans (.trans (.var x))
  | .trans e => .trans (wrapVars e)
  | .add l r => .add (wrapVars l) (wrapVars r)

theorem wrap_steps (e : Expr) : Steps (wrapVars e) e := sorry

theorem wrap_equiv (e : Expr) : wrapVars e ≈ e := (wrap_steps e).sound

/-! ## 과제 5　스칼라곱 (이어 푸는 독자용)

정수 배율 `a`를 가진 `a·e`를 소스 언어에 더한 확장 언어 `SExpr`다. 이 언어와 평가 `seval`은 1·2장 Homework가 소유하며(1장: 값의 등식, 2장: 성공·오류 규칙과 정리 2.2의 새 가지),
이 파일은 3장 문항에 필요한 만큼만 요약해 둔다. 이 장이 소유하는 것은 `swalk_value`와 `sopt_normal`의 새 가지, `SNoPair`의 `scale` 절이다.
(5a) `swalk_value`의 새 가지를 증명한다. (5b) `SNoPair`의 `scale` 절을 완성한다. `T(a·e)`의 `T`와 `e` 사이에
`scale`이 끼어 있을 때 규칙 `Pair`가 적용되는지를 따져 보자. 절을 정하고 나면 `sopt_normal`의 새 가지를 증명한다. (5c) `x`의 모양이 2×3인 환경에서 `0·(x + ⟨B⟩)`는 2×3 영행렬 `Z23`을 내므로 상수 `⟨Z23⟩`와 값이 같다(`A`와 `B`로 손으로 확인하라). 그러나 `x = D`에서는 같지 않다. 후자를 증명한다.
-/

inductive SExpr where
  | lit (m : Matrix)
  | var (x : String)
  | trans (e : SExpr)
  | add (l r : SExpr)
  | scale (a : Int) (e : SExpr)

def scaleMatrix (a : Int) (m : Matrix) : Matrix := ⟨m.rows, m.cols, fun i j => a * m.entry i j⟩

def seval (ρ : Env) : SExpr → Except Chapter02.EvalError Matrix
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => (seval ρ e).map transpose
  | .add l r => do
    let a ← seval ρ l
    let b ← seval ρ r
    Chapter02.addMatrices a b
  | .scale a e => (seval ρ e).map (scaleMatrix a)

def SEquiv (u v : SExpr) : Prop := ∀ ρ, seval ρ u = seval ρ v

def swalk (f : SExpr → SExpr) : SExpr → SExpr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (swalk f e)
  | .add l r => .add (swalk f l) (swalk f r)
  | .scale a e => .scale a (swalk f e)

def scancel : SExpr → SExpr
  | .trans d => d
  | c => .trans c

theorem swalk_value {ρ : Env} (f : SExpr → SExpr)
    (law : ∀ c, seval ρ (f c) = (seval ρ c).map transpose) (e : SExpr) :
    seval ρ (swalk f e) = seval ρ e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (f (swalk f c)) = (seval ρ c).map transpose
    rw [law, ih]
  | add l r ihL ihR =>
    simp only [swalk, seval]
    rw [ihL, ihR]
  | scale a c ih => sorry

def SNoPair : SExpr → Prop
  | .lit _ | .var _ => True
  | .add l r => SNoPair l ∧ SNoPair r
  | .trans (.trans _) => False
  | .trans e => SNoPair e
  | .scale _ e => sorry

theorem scancel_normal (c : SExpr) (h : SNoPair c) : SNoPair (scancel c) := by
  cases c with
  | trans d =>
    cases d with
    | trans d' => exact h.elim
    | lit m => exact h
    | var x => exact h
    | add l r => exact h
    | scale a e => exact h
  | lit m => exact h
  | var x => exact h
  | add l r => exact h
  | scale a e => exact h

theorem sopt_normal (e : SExpr) : SNoPair (swalk scancel e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact scancel_normal _ ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
  | scale a c ih => sorry

theorem scale_not_normal : ¬ SNoPair (.scale 2 (.trans (.trans (.var "x")))) := sorry

def Z23 : Matrix := ⟨2, 3, fun _ _ => 0⟩

theorem zero_const_not_equiv :
    ¬ SEquiv (.scale 0 (.add (.var "x") (.lit B))) (.lit Z23) := sorry

end Redesign03
