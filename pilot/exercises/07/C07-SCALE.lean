import Chapter07
import Chapter06
import Chapter05
import Chapter02

open Chapter02 (Env addMatrices SExpr seval)
open Chapter04 (B ρA ρD)
open Chapter05 (sopt)
open Chapter06 (Stack step ScaleInstr stepScale runScale Observation observeStack)

-- 6장 과제 C06-APPEND의 결과, 가정으로 받는다 · Chapter 6's result, taken as a hypothesis
def ScaleAppend : Prop :=
  ∀ (ρ : Env) (first second : List ScaleInstr) (stack : Stack),
    runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second)

-- 5장 과제 C05-SCALE의 결과, 가정으로 받는다 · Chapter 5's result, taken as a hypothesis
def SoptPreserves : Prop :=
  ∀ (ρ : Env) (e : SExpr), seval ρ (sopt e) = seval ρ e

def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => sorry

theorem scompile_stack (append : ScaleAppend) (ρ : Env) (e : SExpr) (s : Stack) :
    runScale ρ (scompile e) s =
      match seval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [scompile, append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [scompile, List.append_assoc, append, ihL]
    simp only [seval]
    cases seval ρ l with
    | error d => rfl
    | ok a =>
      change runScale ρ (scompile r ++ [.base .add]) (a :: s) = _
      rw [append, ihR]
      cases seval ρ r with
      | error d => rfl
      | ok b =>
        change runScale ρ [.base .add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [runScale, stepScale, step]
        cases addMatrices a b <;> rfl
  | scale a c ih => sorry

theorem soptimized_after (append : ScaleAppend) (preserve : SoptPreserves)
    (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) := sorry

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

-- x = D에서의 결과 · the result for x = D
def zeroOnD : Observation := sorry

theorem zeroScaled_onD :
    observeStack (runScale ρD (scompile zeroScaled) []) = zeroOnD := sorry

theorem zeroScaled_onA :
    observeStack (runScale ρA (scompile zeroScaled) []) =
      .ok [((2, 3), [[0, 0, 0], [0, 0, 0]])] := sorry
