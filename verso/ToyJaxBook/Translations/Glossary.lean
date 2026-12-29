-- English SHA-256: db82b0133fc6b194e0f2557f8fb53d9cccea31fb0f97c69425121d9265c568b3
-- Terminology SHA-256: aeadd70649ae7eface219c886fd65708a71d18458b5bf1b6fb4c3910bf08ec71
import VersoManual

open Verso.Genre Manual

#doc (Manual) "영한 용어집" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

각 행은 영어 정본 용어, 한국어판에서 일관되게 쓰는 한국어 대역어, 이 책에서의 뜻, 그리고 해당 개념이 처음 등장하는 절로 가는 링크를 모아 보여 준다. `Except`, `rfl`, `rw` 같은 Lean 선언·전술 이름은 두 판 모두 영어 그대로 적는다.

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 등장
*
  * proposition
  * 명제
  * 참이거나 거짓일 수 있는 진술이며, 그 증명은 해당 타입의 항이다. Lean에서 `2 + 3 = 5` 같은 등식은 타입이 `Prop`인 명제이며, 증명이 없는 `2 + 3 = 6`도 마찬가지다.
  * 0장 · [§0.4](chapter-00/index.html#ch00-propositions)
*
  * tactic
  * 전술
  * `rfl`, `exact`, `rw`처럼 `by` 뒤에서 현재 증명 목표를 바꾸는 한 단계.
  * 0장 · [§0.4](chapter-00/index.html#ch00-propositions)
*
  * rewrite
  * 재작성
  * `rw` 전술이나 최적화 규칙처럼 등식·규칙의 좌변과 일치하는 부분항을 우변으로 바꾸는 연산.
  * 1장 · [도입부](chapter-01/index.html#ch01)
*
  * matrix
  * 행렬
  * 행 개수, 열 개수, 그리고 유효한 모든 색인 순서쌍에 대한 정수 원소로 이루어진 값.
  * 1장 · [§1.1](chapter-01/index.html#matrices-and-shapes)
*
  * shape
  * 모양
  * 행렬의 행 개수와 열 개수로 이루어진 순서쌍.
  * 1장 · [§1.1](chapter-01/index.html#matrices-and-shapes)
*
  * transpose
  * 전치
  * 입력 행렬의 (j, i) 원소를 (i, j) 원소로 삼는 행렬 연산. 행과 열의 두 길이가 서로 뒤바뀐다.
  * 1장 · [도입부](chapter-01/index.html#ch01)
*
  * compiler / compile
  * 컴파일러 / 컴파일
  * 식 나무를 스택 기계 명령열로 바꾸는 함수 / 그 함수를 적용하는 일.
  * 1장 · [도입부](chapter-01/index.html#ch01)
*
  * literal
  * 리터럴
  * 행렬 값을 식 나무 안에 직접 품고 있는 잎 마디.
  * 1장 · [§1.3](chapter-01/index.html#expressions-and-environments)
*
  * optimization / optimizer
  * 최적화 / 최적화기
  * 식에서 인접한 이중 전치를 제거하는 변환 / 그 변환을 수행하는 함수.
  * 1장 · [§1.8](chapter-01/index.html#fake-transpose)
*
  * counterexample
  * 반례
  * 후보 구현과 의도한 명세가 서로 다른 결과를 내어 결함을 드러내는 구체적인 입력.
  * 1장 · [§1.8](chapter-01/index.html#fake-transpose)
*
  * environment
  * 환경
  * 입력 이름을 행렬에 대응시키는 함수. 평가기는 각 입력 이름을 이 환경에서 찾는다.
  * 1장 · [§1.3](chapter-01/index.html#expressions-and-environments)
*
  * node / leaf / root
  * 마디 / 잎 / 뿌리
  * 식 나무 안의 한 위치 / 자식이 없는 마디 / 식 나무 맨 꼭대기의 마디.
  * 1장 · [§1.3](chapter-01/index.html#expressions-and-environments)
*
  * goal
  * 목표
  * 증명의 한 지점에서 아직 증명해야 할 명제. Lean은 `⊢` 기호 뒤에 목표를 보여 준다.
  * 1장 · [§1.6](chapter-01/index.html#matrices-in-lean)
*
  * constructor
  * 생성자
  * 리터럴, 변수, 전치, 덧셈처럼 귀납 타입의 값을 만드는 한 가지 방법.
  * 1장 · [§1.7](chapter-01/index.html#values-in-lean)
*
  * pattern matching
  * 패턴 매칭
  * 각 생성자마다 경우를 하나씩 주어 함수를 정의하는 방식.
  * 1장 · [§1.7](chapter-01/index.html#values-in-lean)
*
  * proof term
  * 증명 항
  * 타입이 명제(`Prop`)인 항. Lean에 이 항을 제시하면 해당 명제가 증명된다.
  * 1장 · [§1.7](chapter-01/index.html#values-in-lean)
*
  * checker
  * 검사기
  * 학습자가 작성한 연습문제 사본을 해당 문항의 Lean 검증 항목에 맞춰 실행하는 스크립트.
  * 1장 · [연습](chapter-01/index.html#ch01-exercises)
*
  * scalar multiple
  * 스칼라곱
  * 식 e의 모든 원소에 정수 a를 곱하는 확장 식 a·e. 각 장의 과제가 이 확장을 한 단계씩 이어 간다.
  * 1장 · [과제](chapter-01/index.html#ch01-homework)
*
  * traversal
  * 순회
  * 최적화기 `walk`처럼 자식 마디부터 먼저 거쳐 식 나무의 모든 마디를 방문하는 함수.
  * 1장 · [과제](chapter-01/index.html#ch01-homework)
*
  * evaluation / evaluator
  * 평가 / 평가기
  * 주어진 환경에서 식이 내는 행렬 또는 오류를 계산하는 일 / 이를 계산하는 함수 `eval`.
  * 2장 · [도입부](chapter-02/index.html#ch02)
*
  * error
  * 오류
  * `.error` 생성자에 실려 전달되는 평가 또는 기계 실행의 실패 값.
  * 2장 · [§2.2](chapter-02/index.html#results-and-errors)
*
  * first error
  * 첫 오류
  * 평가가 최종 보고하는 오류. 모든 덧셈이 왼쪽 피연산자를 먼저 평가하므로, 그 순서에서 모양 검사가 처음 실패한 덧셈이 오류를 만들고 상위 마디는 이를 그대로 전달한다.
  * 2장 · [§2.2](chapter-02/index.html#results-and-errors)
*
  * expression tree
  * 식 나무
  * 생성자들의 나무로 저장된 식. 입력 행렬이 주어지기 전에도 저장하고 변환할 수 있다.
  * 2장 · [§2.1](chapter-02/index.html#addition-by-hand)
*
  * structural induction
  * 구조적 귀납
  * 자식 마디에 대해 이미 성립한다는 귀납가정을 써서 각 생성자마다 성질을 보여 모든 식에 대해 증명하는 방법.
  * 2장 · [§2.5](chapter-02/index.html#earlier-expressions)
*
  * induction hypothesis
  * 귀납가정
  * 귀납 증명에서 현재 생성자의 자식이나 직전 단계에 대해 이미 성립한다고 가정한 명제.
  * 2장 · [§2.5](chapter-02/index.html#earlier-expressions)
*
  * judgment
  * 판단
  * ρ ⊢ e ⇓ R처럼 “환경 ρ에서 식 e가 결과 R로 평가된다”는 형식적 주장. 규칙들이 이를 유도할 때 성립한다.
  * 3장 · [§3.1](chapter-03/index.html#evaluation-rules)
*
  * evaluation rule
  * 평가 규칙
  * 환경에서 식이 성공 행렬이나 오류 중 어떤 결과를 갖는지 정하는 정의 3.1의 추론 규칙 하나.
  * 3장 · [§3.1](chapter-03/index.html#evaluation-rules)
*
  * derivation
  * 유도
  * 뿌리에 결론 판단을 두고 하위 나무들이 각 전제를 증명하는 유한한 규칙 적용 나무.
  * 3장 · [§3.2](chapter-03/index.html#two-derivations)
*
  * inductive predicate
  * 귀납 술어
  * 규칙들로 정의되어 Lean에서 `Prop`에 값을 두는 `inductive` 타입으로 적는 술어. 그 증명 항이 곧 유도다.
  * 3장 · [§3.3](chapter-03/index.html#evaluates-predicate)
*
  * determinism / totality
  * 결정성 / 전체성
  * 각 환경에서 모든 식의 결과가 많아야 하나뿐임(결정성) / 적어도 하나는 존재함(전체성).
  * 3장 · [§3.6](chapter-03/index.html#determinism-totality)
*
  * inversion
  * 역전
  * 유도를 거꾸로 읽는 추론: 결론 판단의 모양으로부터 마지막에 적용될 수 있었던 규칙과 전제를 복원한다.
  * 3장 · [§3.6](chapter-03/index.html#determinism-totality)
*
  * semantic equivalence
  * 의미 동치
  * e₁ ≈ e₂: 모든 환경에서 두 식이 똑같은 행렬 값 또는 똑같은 첫 오류를 내는 관계.
  * 4장 · [§4.1](chapter-04/index.html#same-result)
*
  * correctness
  * 정확성
  * 컴파일된 명령열을 실행한 결과가 오류까지 포함해 소스 식 평가 결과와 일치한다는 정리.
  * 7장 · [§7.3](chapter-07/index.html#compile-stack)
*
  * rule induction
  * 규칙 귀납
  * 유도 나무에 대한 귀납법. 각 규칙마다 경우를 하나씩 두고 각 전제 유도에 대한 귀납가정을 얻는다.
  * 3장 · [§3.4](chapter-03/index.html#derivation-to-eval)
*
  * context
  * 문맥
  * 구멍 하나를 품은 식(`Ctx`)으로, 구멍에 부분식을 채우면 전체 식이 된다. Lean 증명에서는 `⊢` 위에 놓인 변수와 가정 목록을 가리키기도 한다.
  * 4장 · [§4.5](chapter-04/index.html#contexts-and-steps)
*
  * congruence
  * 합동
  * 식 안의 부분식을 의미 동치인 다른 부분식으로 갈아끼워도 전체 식이 의미 동치를 유지한다는 성질.
  * 4장 · [§4.3](chapter-04/index.html#rule-soundness)
*
  * shape mismatch
  * 모양 불일치
  * 두 피연산자의 모양이 다를 때 덧셈이 돌려주는 오류. 왼쪽 모양을 먼저 적고 오른쪽 모양을 뒤에 기록한다.
  * 4장 · [풀이 C04-PROBE](chapter-04/index.html#sol-C04-PROBE)
*
  * idempotence
  * 멱등성
  * 최적화기를 두 번 연속 적용해도 결과가 더 바뀌지 않고 고정점으로 남는 성질.
  * 5장 · [§5.3](chapter-05/index.html#no-pair)
*
  * stack
  * 스택
  * 스택 기계 명령이 읽고 쓰는 행렬 리스트. 맨 위 원소가 리스트의 첫머리에 온다.
  * 6장 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * stack machine / VM
  * 스택 기계 / VM
  * 시작 스택 위에서 명령 리스트를 차례로 실행해 최종 스택이나 첫 오류를 돌려주는 추상 기계.
  * 6장 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * instruction sequence
  * 명령열
  * 앞선 명령부터 차례대로 실행되는 스택 기계 명령들의 리스트.
  * 6장 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * initial stack
  * 시작 스택
  * 명령열 조각이 실행을 시작할 때 바닥에 놓여 있는 스택. 정확성 정리는 모든 시작 스택에 대해 성립한다.
  * 6장 · [§6.1](chapter-06/index.html#intermediate-values)
*
  * instruction
  * 명령
  * 입력 적재(`load`), 리터럴 적재(`push`), 전치(`transpose`), 덧셈(`add`)처럼 스택 기계를 한 단계 움직이는 단위 연산.
  * 6장 · [§6.2](chapter-06/index.html#instruction-step)
*
  * stack underflow
  * 스택 부족
  * 명령이 필요로 하는 개수보다 스택에 들어 있는 행렬이 적을 때 발생하는 기계 오류.
  * 6장 · [§6.2](chapter-06/index.html#instruction-step)
*
  * prefix / suffix
  * 앞부분 / 뒷부분
  * 먼저 실행되는 명령열 조각 / 앞부분이 남긴 스택 위에서 이어 실행되는 명령열 조각(후속 코드).
  * 6장 · [§6.4](chapter-06/index.html#run-append)
*
  * continuation
  * 후속 코드
  * 생성 코드 뒤에 이어서 실행되는 명령열 k. 정리 7.4와 정리 10.2는 임의의 후속 코드를 허용한다.
  * 6장 · [§6.4](chapter-06/index.html#run-append)
*
  * preparation code
  * 준비 코드
  * 생성 코드보다 먼저 실행되어 스택 위에 값들을 준비해 놓는 앞부분 명령열 p.
  * 6장 · [C06-PREPARE](chapter-06/index.html#C06-PREPARE)
*
  * code generation
  * 코드 생성
  * 식 나무를 스택 기계 명령열로 번역하는 단계(정의 7.1).
  * 7장 · [도입부](chapter-07/index.html#ch07)
*
  * shape environment
  * 모양 환경
  * 모든 이름에 모양을 대응시키는 함수 Γ. 정적 모양 검사는 입력의 모양을 여기서 읽는다.
  * 8장 · [§8.1](chapter-08/index.html#shapes-before-running)
*
  * shape inference
  * 모양 추론
  * 모양 환경으로부터 식의 모양을 계산하거나 덧셈에서 두 모양이 다를 때 `none`을 돌려주는 함수(정의 8.1).
  * 8장 · [§8.1](chapter-08/index.html#shapes-before-running)
*
  * shape judgment
  * 모양 판단
  * Γ ⊢ e : s 형태의 주장으로, 모양 환경 Γ에서 식 e가 모양 s를 가짐을 네 규칙으로 유도한다(정의 8.2).
  * 8장 · [§8.2](chapter-08/index.html#shape-rules)
*
  * safety
  * 안전성
  * 모양 검사를 통과한 식은 모양 환경에 맞는 모든 실행 환경에서 오류 없이 추론된 모양의 행렬로 평가된다는 정리(정리 8.6).
  * 8장 · [도입부](chapter-08/index.html#ch08)
*
  * completeness
  * 완전성
  * 안전성의 역: 모양 환경에 맞는 환경에서 행렬로 성공 평가되는 식은 반드시 그 행렬 모양으로 모양 검사를 통과한다는 정리(정리 8.7).
  * 8장 · [§8.5](chapter-08/index.html#completeness)
*
  * small-step machine semantics
  * 작은걸음 기계 의미론
  * 각 전이가 명령 하나만 수행하는 한 걸음 전이들로 기계 실행을 기술하는 의미론.
  * 9장 · [§9.2](chapter-09/index.html#machine-step)
*
  * machine state
  * 기계 상태
  * 남은 명령열과 스택의 쌍이거나 기록된 기계 오류인 상태(정의 9.1).
  * 9장 · [§9.2](chapter-09/index.html#machine-step)
*
  * one machine step
  * 한 걸음
  * 고정된 환경에서 대기 중인 명령이 있는 기계 상태로부터 다음 상태로 허용되는 단일 전이(정의 9.2).
  * 9장 · [§9.2](chapter-09/index.html#machine-step)
*
  * finite chain of machine steps
  * 여러 걸음
  * 같은 환경에서 0번 이상 연속으로 이어진 유한 개의 기계 한 걸음 사슬(정의 9.3).
  * 9장 · [§9.3](chapter-09/index.html#machine-star)
*
  * final machine state
  * 최종 상태
  * 남은 명령열이 비어 있거나 오류가 기록되어 더 이상 진행하지 않는 기계 상태(정의 9.4).
  * 9장 · [§9.4](chapter-09/index.html#final-states)
*
  * simulation diagram
  * 시뮬레이션 그림
  * 소스 평가 유도를 대응하는 기계 상태에 이르는 유한 여러 걸음 사슬과 맞물리게 그린 가환 도식.
  * 10장 · [§10.1](chapter-10/index.html#simulation-diagram)
*
  * source-to-machine correspondence
  * 소스 결과와 기계 상태의 대응
  * 성공 행렬을 `⟨k, m :: s⟩`에, 소스 오류를 `fail(eval(d))`에 짝짓는 관계 `Matches k s R σ`(정의 10.1).
  * 10장 · [§10.1](chapter-10/index.html#simulation-diagram)
*
  * forward simulation theorem
  * 앞으로 시뮬레이션
  * 모든 소스 평가 유도가 대응하는 기계 상태에 닿는 유한 여러 걸음 사슬을 만든다는 정리(정리 10.2).
  * 10장 · [§10.2](chapter-10/index.html#forward-simulation)
*
  * backward simulation from determinism
  * 뒤로 시뮬레이션
  * 앞으로 시뮬레이션과 기계 결정성으로부터 생성 코드의 모든 완료된 기계 사슬이 유효한 소스 유도를 반영함을 이끌어 내는 정리(정리 10.3).
  * 10장 · [§10.3](chapter-10/index.html#backward-simulation)
*
  * compiler theorem chain
  * 정리의 사슬
  * 모양 검사, 최적화, 코드 생성, 앞으로 시뮬레이션을 하나의 작은걸음 보장으로 결합한 끝판 정리(정리 10.5).
  * 10장 · [§10.4](chapter-10/index.html#theorem-chain)
:::
