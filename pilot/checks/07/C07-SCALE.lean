import Chapter05
open Chapter02 (Env SExpr seval)
open Chapter03 (B ρA ρD sopt)
open Chapter04 (Stack ScaleInstr runScale Observation observeStack)

example (m : Chapter01.Matrix) : scompile (.lit m) = [.base (.push m)] := rfl
example (x : String) : scompile (.var x) = [.base (.load x)] := rfl
example (e : SExpr) : scompile (.trans e) = scompile e ++ [.base .transpose] := rfl
example (l r : SExpr) : scompile (.add l r) = scompile l ++ scompile r ++ [.base .add] :=
  rfl
example (a : Int) (e : SExpr) : scompile (.scale a e) = scompile e ++ [.scale a] := by
  first
  | rfl
  | fail "scompile: scale a needs the value of the child on the stack; compare C04-POSITION."

example (append : ∀ (ρ : Env) (first second : List ScaleInstr) (stack : Stack),
      runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second))
    (ρ : Env) (e : SExpr) (s : Stack) :
    runScale ρ (scompile e) s =
      match seval ρ e with
      | .ok m => .ok (m :: s)
      | .error d => .error (.eval d) :=
  scompile_stack append ρ e s

example (append : ∀ (ρ : Env) (first second : List ScaleInstr) (stack : Stack),
      runScale ρ (first ++ second) stack = (runScale ρ first stack >>= runScale ρ second))
    (preserve : ∀ (ρ : Env) (e : SExpr), seval ρ (sopt e) = seval ρ e)
    (ρ : Env) (e : SExpr) (s : Stack) (k : List ScaleInstr) :
    runScale ρ (scompile (sopt e) ++ k) s =
      match seval ρ e with
      | .ok m => runScale ρ k (m :: s)
      | .error d => .error (.eval d) :=
  soptimized_after append preserve ρ e s k

example : zeroScaled = .scale 0 (.add (.var "x") (.lit B)) := rfl

example : zeroOnD = observeStack (runScale ρD (scompile zeroScaled) []) := by
  first
  | decide
  | fail "zeroOnD: the child's addition runs before scale 0."

example : observeStack (runScale ρD (scompile zeroScaled) []) = zeroOnD := zeroScaled_onD
example :
    observeStack (runScale ρA (scompile zeroScaled) []) =
      .ok [((2, 3), [[0, 0, 0], [0, 0, 0]])] :=
  zeroScaled_onA

#print axioms scompile
#print axioms scompile_stack
#print axioms soptimized_after
#print axioms zeroOnD
#print axioms zeroScaled_onD
#print axioms zeroScaled_onA
