import Chapter01.Start
import Chapter02.Core

/-!
# 3장 「최적화와 의미 동치」의 Lean 모듈 (시범판)

본문 `redesign/ch03/ko.html`이 인용하는 정의와 정리를 모았다.
`-- book:이름` … `-- book:end`로 묶은 조각이 본문에 그대로 실린다.
`Chapter01`·`Chapter02`는 `pilot/`의 기존 모듈이며, 개편안에서 1·2장이 넘겨 주는 `Matrix`, `transpose_twice`,
`Expr`, `Env`, `eval`, `addMatrices`, `observe`를 그대로 쓴다. 3장은 이 위에 새 정의만 더한다.
-/

namespace Redesign03

open Chapter01 (Matrix shape transpose transpose_twice)
open Chapter02 (Expr Env eval observe)

/-! ## 2장에서 받는 평가 등식 -/

-- book:eval_eqs
theorem eval_lit (ρ : Env) (m : Matrix) : eval ρ (.lit m) = .ok m := rfl

theorem eval_var (ρ : Env) (x : String) : eval ρ (.var x) = .ok (ρ x) := rfl

theorem eval_trans (ρ : Env) (e : Expr) :
    eval ρ (.trans e) = (eval ρ e).map transpose := rfl

theorem eval_add (ρ : Env) (l r : Expr) :
    eval ρ (.add l r) =
      (eval ρ l).bind fun a => (eval ρ r).bind fun b => Chapter02.addMatrices a b := rfl
-- book:end

/-! ## §3.1 같은 결과라는 말 -/

-- book:Equiv
def Equiv (u v : Expr) : Prop := ∀ ρ, eval ρ u = eval ρ v

instance : HasEquiv Expr := ⟨Equiv⟩
-- book:end

theorem equiv_refl (e : Expr) : e ≈ e := fun _ => rfl

theorem equiv_symm {u v : Expr} (h : u ≈ v) : v ≈ u := fun ρ => (h ρ).symm

theorem equiv_trans {u v w : Expr} (h₁ : u ≈ v) (h₂ : v ≈ w) : u ≈ w :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)

-- book:not_equiv_of_observe
theorem not_equiv_of_observe {u v : Expr} {ρ : Env}
    (h : observe ρ u ≠ observe ρ v) : ¬ u ≈ v :=
  fun heq => h (by unfold observe; rw [heq ρ])
-- book:end

/-! ## §3.2 전치 한 쌍을 지우는 규칙 -/

-- book:Rewrites
inductive Rewrites : Expr → Expr → Prop where
  | pair (d : Expr) : Rewrites (.trans (.trans d)) d
  | inT {u v : Expr} : Rewrites u v → Rewrites (.trans u) (.trans v)
  | inL {u v : Expr} (r : Expr) : Rewrites u v → Rewrites (.add u r) (.add v r)
  | inR (l : Expr) {u v : Expr} : Rewrites u v → Rewrites (.add l u) (.add l v)
-- book:end

-- book:Ctx
inductive Ctx where
  | hole
  | trans (c : Ctx)
  | addL (c : Ctx) (r : Expr)
  | addR (l : Expr) (c : Ctx)

def plug : Ctx → Expr → Expr
  | .hole, u => u
  | .trans c, u => .trans (plug c u)
  | .addL c r, u => .add (plug c u) r
  | .addR l c, u => .add l (plug c u)
-- book:end

-- book:rewrites_iff_ctx
theorem rewrites_iff_ctx {u v : Expr} :
    Rewrites u v ↔ ∃ (C : Ctx) (d : Expr),
      u = plug C (.trans (.trans d)) ∧ v = plug C d := by
  constructor
  · intro h
    induction h with
    | pair d => exact ⟨.hole, d, rfl, rfl⟩
    | inT _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.trans C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inL r _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.addL C r, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inR l _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih
      exact ⟨.addR l C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
  · rintro ⟨C, d, rfl, rfl⟩
    induction C with
    | hole => exact .pair d
    | trans c ih => exact .inT ih
    | addL c r ih => exact .inL r ih
    | addR l c ih => exact .inR l ih
-- book:end

-- book:leaf_stuck
theorem leaf_stuck (x : String) (v : Expr) : ¬ Rewrites (.var x) v :=
  fun h => nomatch h
-- book:end

-- book:rewrites_trans_inv
theorem rewrites_trans_inv {u v : Expr} (h : Rewrites (.trans u) v) :
    (∃ d, u = .trans d ∧ v = d) ∨ (∃ w, v = .trans w ∧ Rewrites u w) := by
  cases h with
  | pair _ => exact .inl ⟨_, rfl, rfl⟩
  | inT h₁ => exact .inr ⟨_, rfl, h₁⟩
-- book:end

/-! ## §3.3 규칙이 결과를 바꾸지 않는 이유 -/

-- book:congr
theorem congr_trans {u v : Expr} (h : u ≈ v) : Expr.trans u ≈ Expr.trans v := by
  intro ρ
  simp only [eval, h ρ]

theorem congr_addL {u v : Expr} (r : Expr) (h : u ≈ v) : Expr.add u r ≈ Expr.add v r := by
  intro ρ
  simp only [eval, h ρ]

theorem congr_addR (l : Expr) {u v : Expr} (h : u ≈ v) : Expr.add l u ≈ Expr.add l v := by
  intro ρ
  simp only [eval, h ρ]
-- book:end

-- book:trans_trans
theorem trans_trans (d : Expr) : Expr.trans (.trans d) ≈ d := by
  intro ρ
  simp only [eval]
  cases eval ρ d with
  | error δ => rfl
  | ok m =>
    change Except.ok (transpose (transpose m)) = Except.ok m
    rw [transpose_twice]
-- book:end

-- book:Rewrites_sound
theorem Rewrites.sound {u v : Expr} (h : Rewrites u v) : u ≈ v := by
  induction h with
  | pair d => exact trans_trans d
  | inT _ ih => exact congr_trans ih
  | inL r _ ih => exact congr_addL r ih
  | inR l _ ih => exact congr_addR l ih
-- book:end

-- book:congr_ctx
theorem congr_ctx (C : Ctx) {u v : Expr} (h : u ≈ v) : plug C u ≈ plug C v := by
  induction C with
  | hole => exact h
  | trans c ih => exact congr_trans ih
  | addL c r ih => exact congr_addL r ih
  | addR l c ih => exact congr_addR l ih
-- book:end

-- book:Steps
inductive Steps : Expr → Expr → Prop where
  | refl (e : Expr) : Steps e e
  | step {u v w : Expr} : Rewrites u v → Steps v w → Steps u w

theorem Steps.sound {u v : Expr} (h : Steps u v) : u ≈ v := by
  induction h with
  | refl e => exact equiv_refl e
  | step r _ ih => exact equiv_trans r.sound ih
-- book:end

/-! ## §3.5 한 번의 순회로 모두 지우기 -/

-- book:walk
def walk (f : Expr → Expr) : Expr → Expr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (walk f e)
  | .add l r => .add (walk f l) (walk f r)
-- book:end

-- book:cancelPair
def cancelPair : Expr → Expr
  | .trans d => d
  | c => .trans c

def opt (e : Expr) : Expr := walk cancelPair e
-- book:end

-- book:cancelPair_equiv
theorem cancelPair_equiv (c : Expr) : cancelPair c ≈ .trans c := by
  cases c with
  | trans d => exact equiv_symm (trans_trans d)
  | lit m => exact equiv_refl _
  | var x => exact equiv_refl _
  | add l r => exact equiv_refl _
-- book:end

-- book:walk_value
theorem walk_value {ρ : Env} (f : Expr → Expr)
    (law : ∀ c, eval ρ (f c) = (eval ρ c).map transpose) (e : Expr) :
    eval ρ (walk f e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change eval ρ (f (walk f c)) = (eval ρ c).map transpose
    rw [law, ih]
  | add l r ihL ihR =>
    simp only [walk, eval]
    rw [ihL, ihR]
-- book:end

-- book:walk_equiv
theorem walk_equiv (f : Expr → Expr) (law : ∀ c, f c ≈ .trans c) (e : Expr) :
    walk f e ≈ e :=
  fun ρ => walk_value f (fun c => law c ρ) e

theorem opt_equiv (e : Expr) : opt e ≈ e :=
  walk_equiv cancelPair cancelPair_equiv e
-- book:end

/-! ## §3.6 정말 없어졌는가 -/

-- book:NoPair
def notTrans : Expr → Prop
  | .trans _ => False
  | _ => True

def NoPair : Expr → Prop
  | .lit _ | .var _ => True
  | .add l r => NoPair l ∧ NoPair r
  | .trans e => notTrans e ∧ NoPair e
-- book:end

-- book:cancel_normal
theorem cancel_normal (c : Expr) (h : NoPair c) : NoPair (cancelPair c) := by
  cases c with
  | trans d => exact h.2
  | lit m => exact ⟨True.intro, h⟩
  | var x => exact ⟨True.intro, h⟩
  | add l r => exact ⟨True.intro, h⟩
-- book:end

-- book:opt_normal
theorem opt_normal (e : Expr) : NoPair (opt e) := by
  induction e with
  | lit m => trivial
  | var x => trivial
  | trans c ih => exact cancel_normal _ ih
  | add l r ihL ihR => exact ⟨ihL, ihR⟩
-- book:end

-- book:unchanged
def unchanged (e : Expr) : Expr := e

theorem unchanged_equiv (e : Expr) : unchanged e ≈ e := equiv_refl e

theorem unchanged_not_normal : ¬ NoPair (unchanged (.trans (.trans (.var "x")))) :=
  fun h => h.1
-- book:end

-- book:badDrop
def badDrop (c : Expr) : Expr := c
-- book:end

end Redesign03
