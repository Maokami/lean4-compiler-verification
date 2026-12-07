import Redesign05
import Redesign04.Scale

/-!
# 5장 Homework 풀이: 번역을 넓히기

시작 파일 `redesign/ch05/sheets/Homework.lean`의 `sorry`만 채운 것이다. 블록 주석은 풀이 해설이다.

실행: `redesign/`에서 `lake env lean ch05/answers/Homework.lean`
-/

namespace Redesign05

open Chapter01 (Matrix transpose transpose_twice)
open Chapter02 (Expr Env eval EvalError addMatrices)
open Redesign03 (A B D ρA ρD bigE opt)
open Redesign04 (Instr Stack VMError step run run_append ScaleInstr stepScale runScale
  Observation observeStack)
open Redesign01 (scaleMatrix)

/-! ## 과제 1　준비 코드 뒤의 소스 오류 (구판 C06-WORKSHOP)

호출자가 준비 코드 `setup`, 접은 식의 코드, 후속 코드 `k`를 차례로 놓는다. `setup`이 성공해 스택 `prepared`를
남겼다는 가정(`ready`) 아래에서, 소스가 실패하면 전체 실행이 그 소스 오류를 낸다는 것을 증명한다.
(1a) `reject`를 증명한다. 첫 목표에 곧바로 `rw [optimized_after]`를 쓰면 실패한다. 지금 `run`이 맨 먼저 실행하는
코드가 무엇인지 보고, 정리 4.3과 정리 5.3이 각각 어디에 필요한지 표시하라.
(1b) `ready`를 빼면 같은 결론이 거짓임을 `x = D`, 준비 코드 `[transpose]`, 빈 시작 스택으로 보인다.
-/

theorem reject (ρ : Env) (e : Expr) (d : EvalError) (h : eval ρ e = .error d)
    (s prepared : Stack) (setup k : List Instr)
    (ready : run ρ setup s = .ok prepared) :
    run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  /- 맨 먼저 실행하는 코드는 setup이다. 정리 4.3으로 setup과 나머지를 자르고, ready로 setup의 결과를 대입한다.
     남는 실행은 prepared에서 시작하는 compile (opt e) ++ k이고, 정리 5.3과 h가 소스 오류를 준다. -/
  rw [run_append, ready]
  change run ρ (compile (opt e) ++ k) prepared = _
  rw [optimized_after, h]

theorem ready_needed :
    ¬ ∀ (ρ : Env) (e : Expr) (d : EvalError) (s : Stack) (setup k : List Instr),
        eval ρ e = .error d → run ρ (setup ++ (compile (opt e) ++ k)) s = .error (.eval d) := by
  /- E는 ρD에서 mismatch (3×1, 2×3)로 실패하지만, 준비 코드 transpose가 빈 스택에서 먼저 실패한다. -/
  intro h
  have claim := h ρD bigE (.shapeMismatch (3, 1) (2, 3)) [] [.transpose] [.add] rfl
  have seen := congrArg observeStack claim
  revert seen
  decide

/-! ## 과제 2　스칼라곱의 번역 (이어 푸는 독자용)

정수 배율 `a`를 가진 `a·e`를 소스와 기계에 더한 확장이다. 배율 곱 `scaleMatrix`는 1장(`Redesign01.Core`),
확장 명령 `ScaleInstr`, `stepScale`, `runScale`은 4장(`Redesign04.Scale`)에서 import한다. 정리 4.3의 확장
`runScale_append`는 4장 Homework의 결과이므로 증명과 함께 앞 장 결과로 둔다. 소스 `SExpr`, `seval`(2장 Homework)과
순회 `swalk`, `scancel`, 그 보존 `sopt_equiv`(3장 Homework)는 아직 공유 모듈이 없어 문항에 필요한 만큼 요약해 둔다.
이 장이 소유하는 것은 번역의 새 절 `G(a·e) = G(e) ++ [scale a]`와 정리 5.2·5.3의 새 가지다.
-/

inductive SExpr where
  | lit (m : Matrix)
  | var (x : String)
  | trans (e : SExpr)
  | add (l r : SExpr)
  | scale (a : Int) (e : SExpr)

def seval (ρ : Env) : SExpr → Except EvalError Matrix
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => (seval ρ e).map transpose
  | .add l r => do
    let a ← seval ρ l
    let b ← seval ρ r
    addMatrices a b
  | .scale a e => (seval ρ e).map (scaleMatrix a)

def swalk (f : SExpr → SExpr) : SExpr → SExpr
  | .lit m => .lit m
  | .var x => .var x
  | .trans e => f (swalk f e)
  | .add l r => .add (swalk f l) (swalk f r)
  | .scale a e => .scale a (swalk f e)

def scancel : SExpr → SExpr
  | .trans d => d
  | c => .trans c

def sopt (e : SExpr) : SExpr := swalk scancel e

theorem sopt_equiv (ρ : Env) (e : SExpr) : seval ρ (sopt e) = seval ρ e := by
  have law : ∀ c, seval ρ (scancel c) = (seval ρ c).map transpose := by
    intro c
    cases c with
    | trans d =>
      change seval ρ d = ((seval ρ d).map transpose).map transpose
      cases seval ρ d with
      | error δ => rfl
      | ok m =>
        change Except.ok m = Except.ok (transpose (transpose m))
        rw [transpose_twice]
    | lit m => rfl
    | var x => rfl
    | add l r => rfl
    | scale a e => rfl
  induction e with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    change seval ρ (scancel (swalk scancel c)) = (seval ρ c).map transpose
    rw [law]
    change (seval ρ (sopt c)).map transpose = _
    rw [ih]
  | add l r ihL ihR =>
    change seval ρ (.add (sopt l) (sopt r)) = _
    simp only [seval]
    rw [ihL, ihR]
  | scale a c ih =>
    change (seval ρ (sopt c)).map (scaleMatrix a) = _
    rw [ih]
    rfl

/-- 4장 Homework의 결과(정리 4.3의 확장). -/
theorem runScale_append (ρ : Env) (first second : List ScaleInstr) (stack : Stack) :
    runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.cons_append, runScale]
    cases stepScale ρ instr stack with
    | error reason => rfl
    | ok next => exact ih next

/-! (2a) 번역의 새 절을 채운다. 나머지 네 절은 정의 5.1과 같고, 기존 명령은 `base`로 감싼다. -/

def scompile : SExpr → List ScaleInstr
  | .lit m => [.base (.push m)]
  | .var x => [.base (.load x)]
  | .trans e => scompile e ++ [.base .transpose]
  | .add l r => scompile l ++ scompile r ++ [.base .add]
  | .scale a e => /- 자식의 코드가 값을 올린 뒤 그 값 하나에 배율을 곱한다 -/ scompile e ++ [.scale a]

/-! (2b) 정리 5.2의 새 가지. 다른 가지는 본문의 증명과 같다. 새 가지에서는 자식이 실패할 때와 성공할 때를
나눈다. 자식이 성공하면 `scale a`는 스택이 비어 있지 않은 규칙으로만 실행된다는 것을 확인하라.
-/

theorem scompile_stack (ρ : Env) (e : SExpr) (s : Stack) :
    runScale ρ (scompile e) s =
      match seval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) := by
  induction e generalizing s with
  | lit m => rfl
  | var x => rfl
  | trans c ih =>
    rw [scompile, runScale_append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl
  | add l r ihL ihR =>
    rw [scompile, List.append_assoc, runScale_append, ihL]
    simp only [seval]
    cases seval ρ l with
    | error d => rfl
    | ok a =>
      change runScale ρ (scompile r ++ [.base .add]) (a :: s) = _
      rw [runScale_append, ihR]
      cases seval ρ r with
      | error d => rfl
      | ok b =>
        change runScale ρ [.base .add] (b :: a :: s) =
          match addMatrices a b with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)
        simp only [runScale, stepScale, step]
        cases addMatrices a b <;> rfl
  | scale a c ih =>
    /- 정리 4.3의 확장으로 자식 코드와 [scale a]를 자르고, 자식의 귀납가정을 같은 스택 s에 쓴다.
       자식이 실패하면 >>=가 오류를 그대로 넘긴다. 성공하면 m :: s 위에서 scale a가 한 걸음 실행된다. -/
    rw [scompile, runScale_append, ih]
    simp only [seval]
    cases seval ρ c <;> rfl

/-! (2c) 정리 5.3의 확장을 새 귀납 없이 얻는다. 본문의 `calc` 세 줄을 따라가되, 각 줄이 어느 정리를 쓰는지 적어라. -/

theorem soptimized_after (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) := by
  calc runScale ρ (scompile (sopt e) ++ k) s
      = (runScale ρ (scompile (sopt e)) s >>= runScale ρ k) := runScale_append ρ _ k s
    _ = ((match seval ρ (sopt e) with
          | .ok m => .ok (m :: s)
          | .error d => .error (.eval d)) >>= runScale ρ k) := by rw [scompile_stack]
    _ = _ := by
        rw [sopt_equiv]
        cases seval ρ e <;> rfl

/-! (2d) 배율 0. `x = D`에서 `0·(x + ⟨B⟩)`의 코드는 영행렬을 내지 않는다. 확장 기계도 같은 스택과 오류를 쓰므로
본문의 `observeStack`으로 결과를 읽는다. 결과를 채우고, 2장 Homework의
"무조건 영행렬로 돌려주는 계산"과 어느 규칙에서 어긋나는지 한 문장으로 적는다.
-/

def zeroScaled : SExpr := .scale 0 (.add (.var "x") (.lit B))

def zeroOnD : Observation := /- 자식의 덧셈이 먼저 실패한다 -/ .error (.eval (.shapeMismatch (3, 1) (2, 3)))

theorem ex2d : observeStack (runScale ρD (scompile zeroScaled) []) = zeroOnD := by decide

theorem ex2d_onA : observeStack (runScale ρA (scompile zeroScaled) []) = .ok [((2, 3), [[0, 0, 0], [0, 0, 0]])] := by
  decide

/- 해설: scale 0은 자식 코드가 성공해 값을 올린 뒤에만 실행된다. 정리 5.2의 새 가지가 말하듯 자식이
   실패하면 그 오류가 그대로 결과다. 무조건 영행렬을 내는 계산은 2장의 scale 오류 규칙(자식의 오류를 전달)과 어긋난다. -/

end Redesign05
