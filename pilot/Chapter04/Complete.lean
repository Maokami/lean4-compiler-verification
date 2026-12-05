import Chapter04.Core
import Chapter01.Start

namespace Chapter04

open Chapter01 (transpose transpose_twice)
open Chapter02 (Expr Env eval)

def cancelPair : Expr → Expr
  | .trans inner => inner
  | child => .trans child

theorem cancelPair_value (ρ : Env) (child : Expr) :
    eval ρ (cancelPair child) = (eval ρ child).map transpose := by
  cases child with
  | lit m => rfl
  | var name => rfl
  | add l r => rfl
  | trans inner =>
    simp only [cancelPair, eval]
    cases eval ρ inner with
    | error reason => rfl
    | ok m =>
      change Except.ok m = Except.ok (transpose (transpose m))
      rw [transpose_twice]

theorem walk_value {ρ : Env} (combine : Expr → Expr)
    (localLaw : ∀ child, eval ρ (combine child) = (eval ρ child).map transpose)
    (e : Expr) : eval ρ (walk combine e) = eval ρ e := by
  induction e with
  | lit m => rfl
  | var name => rfl
  | trans child ih =>
    change eval ρ (combine (walk combine child)) = (eval ρ child).map transpose
    rw [localLaw, ih]
  | add l r ihL ihR =>
    simp only [walk, eval]
    rw [ihL, ihR]

theorem fold_value (ρ : Env) (e : Expr) :
    eval ρ (walk cancelPair e) = eval ρ e :=
  walk_value cancelPair (cancelPair_value ρ) e

theorem single_shape : walk cancelPair probe = probe := by
  rfl

theorem pair_shape : walk cancelPair (.trans probe) = .var "x" := by
  rfl

def nested : Expr :=
  .add (.trans probe) (.trans (.trans (.var "y")))

theorem nested_shape : walk cancelPair nested = .add (.var "x") (.var "y") := by
  rfl

end Chapter04
