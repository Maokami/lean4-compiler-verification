import ToyJaxBook.Core.Ch06

namespace Chapter07

open Chapter01 (Matrix transpose)
open Chapter02 (Expr Env EvalError eval addMatrices competing SExpr seval)
open Chapter04 (A B D ρA ρD sumExpr bigE)
open Chapter05 (opt opt_equiv sopt)
open Chapter06 (Instr Stack VMError step run run_append Observation observeStack
  ScaleInstr stepScale runScale)

#check @run_append
#check @opt_equiv

#check @Observation.ok
#check @Observation.error
#check @observeStack

def compile : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => compile e ++ [.transpose]
  | .add l r => compile l ++ compile r ++ [.add]

example : compile bigE =
    [.load "x", .push B, .add, .transpose, .transpose] := rfl

example : compile (opt bigE) = [.load "x", .push B, .add] := rfl

#guard observeStack (run ρA (compile (opt bigE)) [D]) ==
  .ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]

#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]

def nested : Expr := .add (.lit B) (.add (.var "x") (.lit B))

example : compile nested = [.push B, .load "x", .push B, .add, .add] := rfl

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

theorem compile_no_underflow (ρ : Env) (e : Expr) (s : Stack) (n : Nat) :
    run ρ (compile e) s ≠ .error (.stackUnderflow n) := by
  rw [compile_stack]
  cases eval ρ e <;> intro h <;> cases h

set_option linter.unusedVariables false in
example (ρ : Env) (r : Expr) (s : Stack) (a : Matrix)
    (ihR : run ρ (compile r) s =
      match eval ρ r with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d)) :
    run ρ (compile r) (a :: s) =
      match eval ρ r with
      | .ok m => .ok (m :: a :: s)
      | .error d => .error (.eval d) := by
  fail_if_success rw [ihR]
  exact compile_stack ρ r (a :: s)

set_option linter.unusedVariables false in
example (ρ : Env) (l r : Expr) (s : Stack)
    (ihL : ∀ s', run ρ (compile l) s' =
      match eval ρ l with
      | .ok m => .ok (m :: s')
      | .error d => .error (.eval d)) :
    run ρ (compile (.add l r)) s =
      match eval ρ (.add l r) with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  rw [compile, run_append]
  fail_if_success rw [ihL]
  rw [← run_append]
  exact compile_stack ρ (.add l r) s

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

#guard observeStack (run ρA (compile (opt bigE) ++ [.transpose]) [D]) ==
  .ok [((3, 2), [[-1, 2], [0, 3], [1, 4]]), ((3, 1), [[2], [1], [0]])]
#guard observeStack (run ρA (compile (opt bigE) ++ [.add]) []) ==
  .error (.stackUnderflow 2)
#guard observeStack (run ρD (compile (opt bigE) ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem compile_correct_direct (ρ : Env) (e : Expr) (s : Stack) (k : List Instr) :
    run ρ (compile e ++ k) s =
      match eval ρ e with
      | .ok m => run ρ k (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s k with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ih, eval]
    cases eval ρ c <;> rfl
  | add l r ihL ihR =>
    simp only [compile, List.append_assoc, List.cons_append, List.nil_append, ihL, eval]
    cases eval ρ l with
    | error d => rfl
    | ok a =>
      change run ρ (compile r ++ .add :: k) (a :: s) = _
      rw [ihR]
      cases eval ρ r with
      | error d => rfl
      | ok b =>
        change (do
          let next ← step ρ .add (b :: a :: s)
          run ρ k next) =
            match addMatrices a b with
            | .ok m => run ρ k (m :: s)
            | .error d => .error (.eval d)
        simp only [step]
        cases addMatrices a b <;> rfl

def rightFirst : Expr → List Instr
  | .lit m => [.push m]
  | .var x => [.load x]
  | .trans e => rightFirst e ++ [.transpose]
  | .add l r => rightFirst r ++ rightFirst l ++ [.add]

theorem addMatrices_swap {a b m : Matrix} (h : addMatrices a b = .ok m) :
    addMatrices b a = .ok m := by
  obtain ⟨ra, ca, fa⟩ := a
  obtain ⟨rb, cb, fb⟩ := b
  unfold addMatrices at h ⊢
  by_cases hr : ra = rb
  · subst hr
    by_cases hc : ca = cb
    · subst hc
      simp only [↓reduceDIte] at h ⊢
      rw [← h]
      congr 2
      funext i j
      exact Int.add_comm _ _
    · simp [hc] at h
  · simp [hr] at h

theorem rightFirst_ok (ρ : Env) (e : Expr) (m : Matrix) (s : Stack)
    (h : eval ρ e = .ok m) : run ρ (rightFirst e) s = .ok (m :: s) := by
  induction e generalizing m s with
  | lit m' => cases h; rfl
  | var x => cases h; rfl
  | trans c ih =>
    cases hc : eval ρ c with
    | error d =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
    | ok n =>
      rw [show eval ρ (.trans c) = (eval ρ c).map transpose from rfl, hc] at h
      cases h
      rw [rightFirst, run_append, ih n s hc]
      rfl
  | add l r ihL ihR =>
    cases hl : eval ρ l with
    | error d =>
      simp only [eval, hl] at h
      cases h
    | ok a =>
      cases hr : eval ρ r with
      | error d =>
        simp only [eval, hl, hr] at h
        cases h
      | ok b =>
        simp only [eval, hl, hr] at h
        change addMatrices a b = .ok m at h
        rw [rightFirst, List.append_assoc, run_append, ihR b s hr]
        change run ρ (rightFirst l ++ [.add]) (b :: s) = _
        rw [run_append, ihL a (b :: s) hl]
        change run ρ [.add] (a :: b :: s) = _
        simp only [run, step, addMatrices_swap h]
        rfl

example : competing =
    .add (.add (.var "x") (.var "y")) (.add (.trans (.var "x")) (.var "y")) := rfl

example : rightFirst competing =
    [.load "y", .load "x", .transpose, .add, .load "y", .load "x", .add, .add] := rfl

#guard observeStack (run ρA (compile competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (2, 3) (3, 1)))
#guard observeStack (run ρA (rightFirst competing ++ [.add]) []) ==
  .error (.eval (.shapeMismatch (3, 1) (3, 2)))

theorem rightFirst_wrong :
    ¬ ∀ (ρ : Env) (e : Expr) (s : Stack),
        run ρ (rightFirst e) s =
          match eval ρ e with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d) := by
  intro h
  have same := congrArg observeStack (h ρA competing [])
  revert same
  decide

#guard observeStack (run ρD ([.transpose] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.stackUnderflow 1)
#guard observeStack (run ρD ([.push B] ++ (compile (opt bigE) ++ [.add])) []) ==
  .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem compile_ok_source (ρ : Env) (e : Expr) (s : Stack) (m : Matrix)
    (h : run ρ (compile e) s = .ok (m :: s)) : eval ρ e = .ok m := by
  rw [compile_stack] at h
  cases he : eval ρ e with
  | error d => rw [he] at h; cases h
  | ok m' => rw [he] at h; cases h; rfl

example : run ρA (compile (.lit D) ++ [.transpose]) [] = .ok [transpose D] := rfl

example : eval ρA (.lit D) = .ok D := rfl

example : transpose D ≠ D := fun h => by
  have rows := congrArg Matrix.rows h
  revert rows
  decide

#print axioms compile_stack
#print axioms compile_no_underflow
#print axioms optimized_after

end Chapter07
