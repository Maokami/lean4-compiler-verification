import Redesign04
import Redesign01.Core

/-!
# 제4장 Homework · 기계에 스칼라곱 더하기

정수 `a`가 든 명령 `scale a`를 기계 명령에 추가한다. 스칼라곱은 1장 과제와 같이 행과 열의 수를
그대로 두고 각 좌표의 값에 `a`를 곱한다. 여기서는 기계만 확장한다. 앞 장의 확장 식이나 평가 규칙은
사용하지 않는다. `redesign/`에서 `lake env lean ch04/sheets/Homework.lean`으로 검사한다.
-/

namespace Redesign04

open Chapter01 (Matrix)
open Chapter02 (Env)
open Redesign01 (scaleMatrix)
open Redesign03 (A D ρA)

/-!
## 과제 1 · 한 값에서 스칼라곱 계산하기

먼저 빈 스택과 `m :: rest`에서 `scale a`의 종이 규칙을 각각 쓴다. 각 규칙의 결과가 무엇인지
적는다. 확장 타입의 `base i`는 본문의 `step`으로 기존 명령을 실행한다. `Redesign04.Scale`에서
온 `stepScale`로 종이 규칙을 확인하라. 두 규칙에 배율 0을 대입하면 각각 어떤 일이 일어나는가?
왜 빈 스택에서는 영행렬을 만들 수 없으며, 스택에 값이 있을 때 영행렬의 크기는 무엇으로 정하는가?
-/

theorem scale_empty (ρ : Env) (a : Int) :
    stepScale ρ (.scale a) [] = .error (.stackUnderflow 1) := sorry

theorem scale_top (ρ : Env) (a : Int) (m : Matrix) (rest : Stack) :
    stepScale ρ (.scale a) (m :: rest) = .ok (scaleMatrix a m :: rest) := sorry

example : stepScale ρA (.scale 0) [] = .error (.stackUnderflow 1) := sorry

example : stepScale ρA (.scale 0) [A, D] = .ok [scaleMatrix 0 A, D] := sorry

/-!
## 과제 2 · 정리 4.3 다시 증명하기

`runScale`은 정의 4.2에서 한 걸음 함수만 `stepScale`로 바꾼 것이다.
정리 4.3과 같은 식을 증명하라. 귀납 단계에서 `stepScale`을 펼쳐 명령을 하나씩 다루지 않고,
어느 식의 두 결과를 다루면 되는지 밝힌다. 그 두 경우가 새 명령의 빈 스택과 비어 있지 않은
스택을 각각 어떻게 처리하는지 한 문장씩 적어라.
-/

theorem runScale_append (ρ : Env) (first second : List ScaleInstr) (stack : Stack) :
    runScale ρ (first ++ second) stack =
      (runScale ρ first stack >>= runScale ρ second) := sorry

/-!
## 과제 3 · 준비하는 명령의 위치

시작 스택이 `[]`일 때 `[load x, scale 0]`은 무엇을 남기는가? 두 명령을 바꾸면 어떻게 되는가?
순서를 바꾼 쪽은 첫 걸음의 결과와 정리의 오류 가지를 연결해 설명하라.
-/

example : runScale ρA [.base (.load "x"), .scale 0] [] = .ok [scaleMatrix 0 A] := sorry

example : runScale ρA [.scale 0, .base (.load "x")] [] = .error (.stackUnderflow 1) := sorry

end Redesign04
