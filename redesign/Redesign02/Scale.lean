import Redesign01.Scale
import Redesign02.Core

namespace Redesign02

open Chapter01 (Matrix shape transpose)
open Chapter02 (Env EvalError addMatrices)
open Redesign01 (scaleMatrix)

inductive SExpr where
  | lit (m : Matrix)
  | var (x : String)
  | trans (e : SExpr)
  | add (l r : SExpr)
  | scale (a : Int) (e : SExpr)

def seval (ρ : Env) : SExpr → Result
  | .lit m => .ok m
  | .var x => .ok (ρ x)
  | .trans e => do
    let m ← seval ρ e
    return transpose m
  | .add l r => do
    let a ← seval ρ l
    let b ← seval ρ r
    addMatrices a b
  | .scale a e => do
    let m ← seval ρ e
    return scaleMatrix a m

theorem seval_scale (ρ : Env) (a : Int) (e : SExpr) :
    seval ρ (.scale a e) = (seval ρ e).bind (fun m => .ok (scaleMatrix a m)) := rfl

inductive SEvaluates (ρ : Env) : SExpr → Result → Prop where
  | lit (m : Matrix) : SEvaluates ρ (.lit m) (.ok m)
  | var (x : String) : SEvaluates ρ (.var x) (.ok (ρ x))
  | transOk {e : SExpr} {m : Matrix} :
      SEvaluates ρ e (.ok m) → SEvaluates ρ (.trans e) (.ok (transpose m))
  | transError {e : SExpr} {d : EvalError} :
      SEvaluates ρ e (.error d) → SEvaluates ρ (.trans e) (.error d)
  | addLeftError {l : SExpr} (r : SExpr) {d : EvalError} :
      SEvaluates ρ l (.error d) → SEvaluates ρ (.add l r) (.error d)
  | addRightError {l r : SExpr} {a : Matrix} {d : EvalError} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.error d) → SEvaluates ρ (.add l r) (.error d)
  | addOk {l r : SExpr} {a b : Matrix} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.ok b) →
      (hr : a.rows = b.rows) → (hc : a.cols = b.cols) →
      SEvaluates ρ (.add l r) (.ok (sumMatrix a b hr hc))
  | addMismatch {l r : SExpr} {a b : Matrix} :
      SEvaluates ρ l (.ok a) → SEvaluates ρ r (.ok b) →
      ¬ (a.rows = b.rows ∧ a.cols = b.cols) →
      SEvaluates ρ (.add l r) (.error (.shapeMismatch (shape a) (shape b)))
  | scaleOk (a : Int) {e : SExpr} {m : Matrix} :
      SEvaluates ρ e (.ok m) → SEvaluates ρ (.scale a e) (.ok (scaleMatrix a m))
  | scaleError (a : Int) {e : SExpr} {d : EvalError} :
      SEvaluates ρ e (.error d) → SEvaluates ρ (.scale a e) (.error d)

end Redesign02
