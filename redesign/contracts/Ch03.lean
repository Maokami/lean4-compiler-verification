import Redesign03
/-!
# 3장이 다른 장에 약속하는 선언 (통합 계약)

5장의 정리 5.3이 쓰는 것은 `Redesign03.opt`와 정리 3.6 `Redesign03.opt_equiv`다.
pilot의 `Chapter04.walk Chapter04.cancelPair`는 다른 상수이므로 새 판에서는 쓰지 않는다.
-/
open Chapter02 (Env Expr eval)

example (u v : Expr) : (u ≈ v) = (∀ ρ, eval ρ u = eval ρ v) := rfl
example (e : Expr) : Redesign03.opt e = Redesign03.walk Redesign03.cancelPair e := rfl
example (e : Expr) : Redesign03.opt e ≈ e := Redesign03.opt_equiv e
example (e : Expr) : Redesign03.NoPair (Redesign03.opt e) := Redesign03.opt_normal e
example {u v : Expr} (h : Redesign03.Rewrites u v) : u ≈ v := Redesign03.Rewrites.sound h
