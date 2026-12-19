import ToyJaxBook.Core.Ch07

namespace Chapter08

open Chapter01 (Matrix shape transpose)
open Chapter02 (Expr Env eval sumMatrix addMatrices addMatrices_ok addMatrices_mismatch
  eval_trans eval_add)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt cancelPair)
open Chapter06 (Stack run)
open Chapter07 (compile compile_stack)

#check @addMatrices_ok
#check @addMatrices_mismatch
#check @compile_stack

abbrev Shape := Nat × Nat

abbrev ShapeEnv := String → Shape

def shapeOf (Γ : ShapeEnv) : Expr → Option Shape
  | .lit m => some (shape m)
  | .var x => some (Γ x)
  | .trans e => (shapeOf Γ e).map Prod.swap
  | .add l r =>
    match shapeOf Γ l, shapeOf Γ r with
    | some p, some q => if p = q then some p else none
    | _, _ => none

def shapes (p q : Shape) : ShapeEnv :=
  fun name => if name == "x" then p else q

def ΓA : ShapeEnv := shapes (2, 3) (3, 1)

def ΓD : ShapeEnv := shapes (3, 1) (3, 1)

example : shapeOf ΓA sumExpr = some (2, 3) := rfl

example : shapeOf ΓA bigE = some (2, 3) := rfl

example : shapeOf ΓD bigE = none := rfl

#eval [shapeOf ΓA (.trans sumExpr), shapeOf ΓD (.trans (.var "x")), shapeOf ΓD sumExpr]

inductive HasShape (Γ : ShapeEnv) : Expr → Shape → Prop where
  | lit (m : Matrix) : HasShape Γ (.lit m) (shape m)
  | var (x : String) : HasShape Γ (.var x) (Γ x)
  | trans {e : Expr} {s : Shape} : HasShape Γ e s → HasShape Γ (.trans e) s.swap
  | add {l r : Expr} {s : Shape} :
      HasShape Γ l s → HasShape Γ r s → HasShape Γ (.add l r) s

theorem bigE_shape : HasShape ΓA bigE (2, 3) :=
  .trans (.trans (.add (.var "x") (.lit B)))

example (s : Shape) : ¬ HasShape ΓD sumExpr s := by
  intro h
  cases h with
  | add hl hr =>
    cases hl
    cases hr

def Fits (Γ : ShapeEnv) (ρ : Env) : Prop := ∀ x, shape (ρ x) = Γ x

theorem fitsA : Fits ΓA ρA := by
  intro x
  change shape (if x == "x" then A else D) = (if x == "x" then (2, 3) else (3, 1))
  cases x == "x" <;> rfl

theorem hasShape_iff {Γ : ShapeEnv} {e : Expr} {s : Shape} :
    HasShape Γ e s ↔ shapeOf Γ e = some s := by
  constructor
  · intro h
    induction h with
    | lit m => rfl
    | var x => rfl
    | trans _ ih => simp only [shapeOf, ih, Option.map_some]
    | add _ _ ihl ihr => simp only [shapeOf, ihl, ihr, ↓reduceIte]
  · intro h
    induction e generalizing s with
    | lit m =>
      cases h
      exact .lit m
    | var x =>
      cases h
      exact .var x
    | trans c ih =>
      cases hc : shapeOf Γ c with
      | none => simp only [shapeOf, hc, Option.map_none] at h; cases h
      | some p =>
        simp only [shapeOf, hc, Option.map_some, Option.some.injEq] at h
        subst h
        exact .trans (ih hc)
    | add l r ihl ihr =>
      cases hl : shapeOf Γ l with
      | none => simp only [shapeOf, hl] at h; cases h
      | some p =>
        cases hr : shapeOf Γ r with
        | none => simp only [shapeOf, hl, hr] at h; cases h
        | some q =>
          by_cases hpq : p = q
          · simp only [shapeOf, hl, hr, hpq, ↓reduceIte, Option.some.injEq] at h
            subst hpq h
            exact .add (ihl hl) (ihr hr)
          · simp only [shapeOf, hl, hr, hpq, ↓reduceIte] at h
            cases h

theorem hasShape_unique {Γ : ShapeEnv} {e : Expr} {s₁ s₂ : Shape}
    (h₁ : HasShape Γ e s₁) (h₂ : HasShape Γ e s₂) : s₁ = s₂ := by
  rw [hasShape_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

theorem safety {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) :
    ∃ m, eval ρ e = .ok m ∧ shape m = s := by
  induction h with
  | lit m => exact ⟨m, rfl, rfl⟩
  | var x => exact ⟨ρ x, rfl, hfit x⟩
  | trans _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨transpose m, ?_, ?_⟩
    · rw [eval_trans, hm]
      rfl
    · rw [← hs]
      rfl
  | add _ _ ihl ihr =>
    obtain ⟨a, ha, hsa⟩ := ihl
    obtain ⟨b, hb, hsb⟩ := ihr
    have hab : shape a = shape b := hsa.trans hsb.symm
    have hr : a.rows = b.rows := congrArg Prod.fst hab
    have hc : a.cols = b.cols := congrArg Prod.snd hab
    refine ⟨sumMatrix a b hr hc, ?_, hsa⟩
    rw [eval_add, ha, hb]
    exact addMatrices_ok a b hr hc

example : ∃ m, eval ρA bigE = .ok m ∧ shape m = (2, 3) := safety fitsA bigE_shape

theorem complete {Γ : ShapeEnv} {ρ : Env} {e : Expr} {m : Matrix}
    (hfit : Fits Γ ρ) (h : eval ρ e = .ok m) : HasShape Γ e (shape m) := by
  induction e generalizing m with
  | lit n =>
    cases h
    exact .lit n
  | var x =>
    cases h
    rw [hfit x]
    exact .var x
  | trans c ih =>
    cases hc : eval ρ c with
    | error d => rw [eval_trans, hc] at h; cases h
    | ok n =>
      rw [eval_trans, hc] at h
      cases h
      exact .trans (ih hc)
  | add l r ihl ihr =>
    cases hl : eval ρ l with
    | error d => rw [eval_add, hl] at h; cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d => rw [eval_add, hl, hr] at h; cases h
      | ok b =>
        rw [eval_add, hl, hr] at h
        change addMatrices a b = .ok m at h
        by_cases hab : a.rows = b.rows ∧ a.cols = b.cols
        · rw [addMatrices_ok a b hab.1 hab.2] at h
          cases h
          change HasShape Γ (.add l r) (shape a)
          have hs : shape b = shape a := by
            simp only [shape, hab.1, hab.2]
          have hb := ihr hr
          rw [hs] at hb
          exact .add (ihl hl) hb
        · rw [addMatrices_mismatch a b hab] at h
          cases h

theorem shapeOf_none {Γ : ShapeEnv} {ρ : Env} {e : Expr}
    (hfit : Fits Γ ρ) (h : shapeOf Γ e = none) : ∃ d, eval ρ e = .error d := by
  cases he : eval ρ e with
  | error d => exact ⟨d, rfl⟩
  | ok m =>
    have hs := hasShape_iff.mp (complete hfit he)
    rw [h] at hs
    cases hs

example : ¬ Fits ΓA ρD := by
  intro h
  have hx := h "x"
  revert hx
  decide

theorem opt_hasShape {Γ : ShapeEnv} {e : Expr} {s : Shape}
    (h : HasShape Γ e s) : HasShape Γ (opt e) s := by
  induction h with
  | lit m => exact .lit m
  | var x => exact .var x
  | add _ _ ihl ihr => exact .add ihl ihr
  | trans _ ih =>
    change HasShape Γ (cancelPair (opt _)) _
    generalize opt _ = c at ih
    cases c with
    | trans d =>
      cases ih with
      | trans hd => simpa [cancelPair] using hd
    | lit m => exact .trans ih
    | var x => exact .trans ih
    | add l r => exact .trans ih

theorem compiled_safe {Γ : ShapeEnv} {ρ : Env} {e : Expr} {s : Shape}
    (hfit : Fits Γ ρ) (h : HasShape Γ e s) (st : Stack) :
    ∃ m, run ρ (compile (opt e)) st = .ok (m :: st) ∧ shape m = s := by
  obtain ⟨m, hm, hs⟩ := safety hfit (opt_hasShape h)
  exact ⟨m, by rw [compile_stack, hm], hs⟩

example : ∃ m, run ρA (compile (opt bigE)) [D] = .ok [m, D] ∧ shape m = (2, 3) :=
  compiled_safe fitsA bigE_shape [D]

#print axioms hasShape_iff
#print axioms hasShape_unique
#print axioms safety
#print axioms complete
#print axioms shapeOf_none
#print axioms opt_hasShape
#print axioms compiled_safe

end Chapter08
