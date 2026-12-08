import Redesign03
import Redesign04.Core

/-!
# 5장 「코드 생성의 정확성」의 Lean 모듈 (개편판)

본문 `redesign/ch05/ko.html`이 인용하는 정의와 정리를 모았다.
`-- book:이름` … `-- book:end`로 묶은 조각이 본문에 그대로 실린다.
앞 장에서 받는 것은 셋이다. 2장의 `eval`(pilot `Chapter02`), 3장의 `opt`와 `opt_equiv`(`Redesign03`),
4장의 `Instr`, `Stack`, `VMError`, `step`, `run`, `run_append`(`Redesign04.Core`). 5장은 그 위에 번역과 두 정리만 더한다.
-/

namespace Redesign05

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env eval addMatrices)
open Redesign03 (opt opt_equiv)
open Redesign04 (Instr Stack VMError step run run_append)

/-! ## §5.1 번역 규칙 -/

-- book:compile
def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]
-- book:end

/-! ## §5.3 생성 코드와 시작 스택 -/

-- book:compile_stack
theorem compile_stack (ρ : Env) (e : Expr) (s : Stack) :
    run ρ (compile e) s =
      match eval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [compile, run_append, ih]
    simp only [eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [compile, List.append_assoc, run_append, ihL]
    simp only [eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ [.add]) (a :: s) = _
      rw [run_append, ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change run ρ [.add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [run, step]
        cases addMatrices a b <;> rfl
-- book:end

-- book:compile_no_underflow
theorem compile_no_underflow (ρ : Env) (e : Expr) (s : Stack) (n : Nat) :
    run ρ (compile e) s ≠ .error (.stackUnderflow n) := by
  rw [compile_stack]
  cases eval ρ e <;> intro h <;> cases h
-- book:end

/-! ## §5.4 최적화와 후속 코드 -/

-- book:optimized_after
theorem optimized_after (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (opt e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc run ρ (compile (opt e) ++ k) s
      = (run ρ (compile (opt e)) s >>= run ρ k) := run_append ρ _ k s
    _ = ((match eval ρ (opt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= run ρ k) := by rw [compile_stack]
    _ = (match eval ρ e with
          | .ok m => run ρ k (m :: s)
          | .error d => .error (.eval d)) := by
        rw [opt_equiv e ρ]
        cases eval ρ e <;> rfl
-- book:end

/-! ## §5.5 오른쪽부터 번역하는 생성기 -/

-- book:rightFirst
def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]
-- book:end

end Redesign05
