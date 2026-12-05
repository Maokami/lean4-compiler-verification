import Chapter04.Complete
import Chapter05.Core

namespace Chapter06

open Chapter02 (Expr Env eval addMatrices)
open Chapter05 (Instr Stack run step)

def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var name => [.load name]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]

theorem compile_correct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error err => .error (.eval err) := by
  induction e generalizing s k with
  | lit m => rfl
  | var name => rfl
  | trans e ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ e <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error err => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error err => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) = match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error err => .error (.eval err)
        simp only [step]
        cases addMatrices a b <;> rfl

theorem optimized_correct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile (Chapter04.walk Chapter04.cancelPair e) ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error err => .error (.eval err) := by
  rw [compile_correct, Chapter04.fold_value]

end Chapter06
