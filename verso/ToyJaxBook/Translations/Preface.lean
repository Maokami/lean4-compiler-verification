-- English SHA-256: c1524471e338e1915595483c07d469225df46a29209b6292791c603b758f7347
-- Terminology SHA-256: 0e8955c3d5416e01288efe845c7d59cde80a847136b2b9b4bce4e9aa529c8e78
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "서문" =>
%%%
tag := "preface"
file := "preface"
number := false
%%%

배열 컴파일러는 행렬 원소 하나를 읽기도 전에 텐서 프로그램을 여러 차례 재작성하며, 그중 단 한 번의 잘못된 재작성만으로도 아무 경고 없이 결과 숫자가 바뀌거나 원래 보고되어야 할 모양 불일치 오류가 조용히 사라질 수 있다. 이 책은 행렬 식 언어를 위한 검증된 컴파일러 파이프라인 전체를 만들고, 모든 최적화와 코드 생성 단계가 관찰 가능한 동작을 지키는 정확성을 Lean 4 커널이 검사하는 증명 항으로 보인다.

# 왜 컴파일러 검증인가
%%%
tag := "preface-why"
%%%

배열·텐서 프로그램의 컴파일러는 구문 번역보다 훨씬 많은 일을 한다. 평가가 시작되기 전에 중간 배열의 모양을 추론하고, 이중 전치처럼 서로 상쇄되는 연산을 지우고, 부분식 순서를 바꾸며, 식 나무를 평평한 스택 기계 명령열로 낮춘다. 이 패스 하나하나가 식 나무를 받아 다른 프로그램을 조립하는 프로그램이며, 실제 컴파일러 패스에는 4가지 미묘한 결함 유형이 끊임없이 나타난다.

1. *조용한 오답 생성*: 홀수 개 전치까지 지워 버리는 패스(`badDrop`, 5장)나 좌표를 잘못 연결한 반례(`fakeTranspose`, 1장)는 기대한 행·열 모양만 맞춘 채 엉뚱한 숫자로 채워진 행렬을 조용히 돌려준다.
2. *조용한 오류 은폐*: `0 · e` 스칼라곱을 영행렬 리터럴로 접거나(`C05-SCALE`) 덧셈의 왼쪽 자식을 오른쪽에 복제하면(`dupLeft`, 4장), 모양 불일치 오류로 마땅히 실패해야 할 식이 오류 없이 통과해 버린다.
3. *관찰 가능한 평가 순서 변질*: 덧셈에서 오른쪽 피연산자 명령열을 왼쪽보다 먼저 내보내면(`rightFirst`, 7장), `competing = (x + y) + (T(x) + y)`처럼 두 부분식이 서로 다른 모양 불일치 오류를 내는 식에서 평가기와 다른 첫 오류를 보고한다.
4. *목표 기계의 비결정성*: 컴파일러 패스가 앞으로 시뮬레이션을 만족하더라도 스택 기계에 비결정적 한 걸음(`FlipStep`, 10장)이 하나 끼어들면 뒤로 시뮬레이션이 깨져 소스가 허용하지 않는 결과가 실행에서 튀어나온다.

테스트는 유한 개의 모양과 입력 행렬만 실행해 볼 수 있으므로, 특정 모양 조합에서만 틀리는 재작성 규칙은 작성자가 만든 테스트를 모두 통과한다. 반면 *검증된 컴파일러* 는 테스트 대신 기계가 점검한 정리를 함께 내놓는다. 연구자들이 무작위 C 프로그램 생성기(Csmith)로 오컴파일을 사냥했을 때, 시험 대상이던 모든 비검증 컴파일러에서 오답 코드 생성 버그가 발견되었지만 CompCert의 검증된 패스에서는 단 한 건도 나오지 않았다. 이 책은 바로 그 CompCert식 검증 아키텍처를 자체 완결된 텐서 컴파일러 위에서 Lean 4로 처음부터 끝까지 구축한다.

# 이 책에서 만드는 것
%%%
tag := "preface-builds"
%%%

이 책의 소스 언어 이름은 *Toy JAX* 다. 실행 시점의 값은 2차원 정수 행렬(`Matrix`)이고, 식 나무(`Expr`)는 네 가지 생성자로 짓는다. 리터럴 행렬 $`\langle m \rangle`, 입력 이름 $`x`, 전치 $`T(e)`, 덧셈 $`l + r`이다. 1장부터 10장까지 모든 장을 관통하는 반복 예제 식은 다음과 같다.

$$`E \;=\; T(T(x + \langle B \rangle)).`

두 가지 구체 입력 환경이 $`E`를 통해 컴파일러 정확성 계약의 양면을 모두 드러낸다. $`A`와 $`B`는 $`2\times 3` 행렬($`B`의 원소는 모두 $`1`)이고, $`D`는 $`3\times 1` 행렬이다.

* 환경 $`\rho_A`($`x \mapsto A`)에서는 두 피연산자의 모양이 $`2\times 3 = 2\times 3`으로 일치하므로 합 $`S = A + B`는 $`2\times 3` 행렬이 되고, 바깥의 두 전치는 $`\tau(\tau(S)) = S`를 그대로 돌려준다.
* 환경 $`\rho_D`($`x \mapsto D`)에서는 $`3\times 1`과 $`2\times 3`이 만나 덧셈이 실패하며 왼쪽 모양을 먼저 기록한 모양 불일치 첫 오류 $`\mathrm{mismatch}(3\times 1,\, 2\times 3)`가 보고된다.

이 책에서 만드는 모든 구성 요소 — 순회 전치 소거 최적화기 `opt`, 스택 기계 코드 생성 함수 `compile`, 정적 모양 추론 `shapeOf`와 모양 판단 `HasShape`, 작은걸음 기계 의미론 `MStep` / `MStar` — 는 이 두 결과를 한 치의 어긋남 없이 모두 지켜야 한다. Toy JAX는 임의 차원 부동소수점 텐서·브로드캐스팅·연산자 융합·가속기 메모리 계층을 다루는 실제 JAX/StableHLO/XLA보다 의도적으로 작지만, 각 모듈은 실제 파이프라인 단계와 1:1로 대응한다(`shapeOf` ↔ `jax.eval_shape`, `Expr` ↔ `jaxpr`, `opt` ↔ XLA 단순화 패스, `compile` ↔ 목표 명령 코드 생성).

# 이 책이 증명하는 것과 증명하지 않는 것
%%%
tag := "preface-proves"
%%%

1장부터 10장까지 우리는 이전 표현이 담지 못하던 질문에 답하기 위해 한 계단씩 올라가는 *의미론 및 컴파일러 사다리* 를 오른다. *표 P.1* 은 다섯 단계의 의미 표현과 각 단계를 잇는 다리 정리를 한눈에 정리한다.

:::table +header
*
  * 사다리 단계 (표 P.1)
  * 판단 / 함수
  * 이 단계가 필요한 이유
  * 핵심 연결 정리 (`Lean 4`)
*
  * 1. 전체 표시적 평가기 (1장)
  * `value ρ e : Matrix`
  * 오류 처리 없이 행렬 좌표 대합 $`\tau(\tau(m)) = m`의 본질을 먼저 분리한다.
  * 정리 1.5 (`transpose_twice`, `value_trans_trans`)
*
  * 2. 왼쪽 우선 오류 평가기 (2장)
  * `eval ρ e : Except EvalError Matrix`
  * 실행 시점 모양 검사를 도입하고 왼쪽에서 오른쪽으로 첫 오류 전파 순서를 고정한다.
  * 보조정리 2.3 (`addMatrices_ok/mismatch`), 정리 2.5 (`eval_embed`)
*
  * 3. 큰걸음 관계형 의미론 (3장)
  * $`\rho \vdash e \Downarrow R` (`Evaluates`)
  * 시뮬레이션 증명에 필수적인 규칙 귀납과 유도 역전(`cases h`)을 가능하게 한다.
  * 정리 3.2–3.3 (`evaluates_iff`), 따름정리 3.4 (`evaluates_deterministic`)
*
  * 4. 의미 동치 재작성 & 정적 모양 (4–5장, 8장)
  * $`u \approx v`, `opt`, $`\Gamma \vdash e : sh` (`HasShape`)
  * `opt`가 의미 동치와 멱등성·`NoPair` 정규형을 만족하고, 오류를 배제하는 모양 판단도 보존함을 증명한다.
  * 정리 4.5 (`Rewrites.sound`), 5.3 (`opt_equiv`), 5.5 (`opt_normal`), 8.6 (`safety`), 8.9 (`opt_hasShape`)
*
  * 5. 스택 기계 & 작은걸음 시뮬레이션 (6–7장, 9–10장)
  * `run`, `compile`, $`\sigma \to_\rho^* \tau` (`MStar`), `Matches`
  * 시작 스택 $`s`와 후속 코드 $`k`를 보존하며 명령열로 낮춘 뒤, 소스 유도와 결정적 여러 걸음 사슬을 양방향으로 잇는다.
  * 정리 6.3 (`run_append`), 7.2 (`compile_stack`), 7.4 (`optimized_after`), 9.8 (`run_ok_iff`), 10.2 (`forward`), 10.3 (`backward`), 10.5 (`pipeline`)
:::

10장 정상에서는 독립적으로 검증한 다섯 모듈 정리가 단 일곱 줄의 정리의 사슬(`pipeline`, 정리 10.5)로 맞물린다.

:::annotatedFormula
$`\mathrm{Fits}\ \Gamma\ \rho \;\land\; (\Gamma \vdash e : sh) \;\Longrightarrow\; \exists m,\; \mathrm{eval}\ \rho\ e = \mathrm{ok}(m) \;\land\; \mathrm{shape}(m) = sh \;\land\; \langle G(\mathrm{opt}(e)) \mathbin{+\!+} k,\, s\rangle \to_\rho^* \langle k,\, m :: s\rangle`

*모양 보존 및 안전성 (`opt_hasShape` → `safety`)*: 원본 식 $`e`가 통과한 정적 모양 판단이 $`\mathrm{opt}(e)`로 그대로 전달되어, 모양 환경에 맞는 모든 환경 $`\rho`에서 오류 없이 모양 $`sh`의 행렬 $`m`이 나옴을 보장한다.

*최적화 의미 동치 (`opt_equiv`)*: 최적화된 식 $`\mathrm{opt}(e)`의 결과 행렬 $`m`이 원래 소스 식 $`e`의 평가 결과와 정확히 일치함을 보증한다.

*큰걸음 유도 연결 및 앞으로 시뮬레이션 (`eval_has_derivation` → `forward`)*: 평가 등식을 큰걸음 유도로 바꾼 뒤, 컴파일된 명령열 $`G(\mathrm{opt}(e))`가 시작 스택 $`s`를 보존한 채 후속 코드 $`k` 앞의 기계 상태 $`\langle k, m :: s \rangle`에 닿음을 보인다($`k = []`이면 `MStar.final_unique`에 의해 유일한 최종 상태).
:::

이 증명이 *주장하지 않는 범위* 를 분명히 밝히는 일도 똑같이 중요하다. 시간·메모리 비용 모델을 정의하지 않았으므로 `opt e`가 `e`보다 빠르게 실행된다는 명제는 증명 대상이 아니다. 또한 IEEE-754 부동소수점 반올림 비결합성, 브로드캐스팅, 행렬 곱셈, 레지스터 할당, 실제 CPU/GPU 하드웨어는 다루지 않는다. Lean 커널(표준 명제 외연성 공리 `propext`만 사용)은 각 증명 항이 책에 적힌 정의로부터 빈틈없이 따라 나온다는 점을 보증하며, 그 정의가 우리가 신뢰하려는 컴파일러를 올바로 담고 있는지는 사람이 직접 정의를 읽으며 판단해야 한다.

# 독자, 선수 지식, 그리고 4가지 읽기 경로
%%%
tag := "preface-readers"
%%%

어떤 프로그래밍 언어로든 리스트나 나무 구조를 패턴 매칭하는 재귀 함수를 작성해 본 적이 있다면 필요한 배경지식은 모두 갖추었다. Lean 4나 컴파일러 이론을 미리 알 필요는 없다. 0장에서 이후 장이 쓰는 모든 Lean 4 문법과 전술을 처음부터 익히고, 구조적 귀납과 규칙 귀납도 2장과 3장에서 처음 등장할 때 차근차근 설명한다.

배경과 목표에 따라 아래 4가지 읽기 경로 가운데 하나를 골라 출발할 수 있다.

:::table +header
*
  * 읽기 경로
  * 권장 단원 순서
  * 핵심 초점 및 실습 주안점
*
  * *1. Lean 입문 속성 경로*
  * 0장 → 제1부 도입 → 1–5장
  * Lean 4의 타입·명제(`Prop`)·전술(`rfl`, `rw`, `simp`, `omega`, `induction`, `cases`)을 익히고 순회 식 최적화기(`opt_equiv` + `opt_normal`)를 처음부터 끝까지 검증한다.
*
  * *2. 최적화·재작성 엔지니어 경로*
  * 0장(훑어보기) → 1–5장 → 8장
  * 의미 동치($`u \approx v`), 문맥 합동(`Ctx`), 순회 분리(`walk`), 정규형 불변식(`NoPair`), 오류 은폐 반례, 정적 모양 보존(`opt_hasShape`)에 집중한다.
*
  * *3. 백엔드·시뮬레이션 엔지니어 경로*
  * 0장(훑어보기) → 3장 → 제2부(6–7장) → 제3부(9–10장)
  * 시작 스택 보존 귀납가정(`compile_stack`), 후속 코드 결합(`optimized_after`), 작은걸음 결정성(`MStar.final_unique`), CompCert식 앞으로·뒤로 시뮬레이션(`forward`, `backward`, `pipeline`)에 집중한다.
*
  * *4. 《프로그래밍 언어》(`programming-languages`) 부록 A 이후 심화 경로*
  * 표 P.1 → 2장, 4–5장, 7–10장
  * 자매 교재 [《프로그래밍 언어》](https://maokami.github.io/programming-languages/) 부록 A(IMP 컴파일러 검증)를 마친 독자를 위한 심화 경로. 항상 성공하는 산술식 컴파일을 넘어 모양 불일치 첫 오류 보존, 정규형 재작성, 정적 모양 안전성·완전성, 뒤로 시뮬레이션을 깨뜨리는 비결정성 반례(`FlipStep`, `NdStep`)를 깊게 파고든다.
:::

자매 교재 [《만들며 배우는 의존 타입》](https://maokami.github.io/lean4-dependent-types/)은 타입 검사기 구현을 통해 Lean 4를 가르치며, 8장의 정적 모양 판단과 자연스럽게 호응한다.

# 로드맵
%%%
tag := "preface-roadmap"
%%%

번호 없는 0장(Lean 4 도구 상자)이 맨 앞에 오고, 번호 붙은 열 개의 장은 세 부로 나뉜다. 각 부가 시작될 때마다 번호 없는 부 도입부 단원이 모듈 간 계약과 핵심 증명 기법을 먼저 조망한다.

* *[제1부 — 텐서 식의 의미와 검증된 최적화기](part-1/index.html)* (1장–5장)
* *[제2부 — 스택 기계와 검증된 코드 생성](part-2/index.html)* (6장–7장)
* *[제3부 — 모양 안전성, 작은걸음 기계와 시뮬레이션](part-3/index.html)* (8장–10장)

:::table +header
*
  * 장
  * 핵심 질문
  * 중심 정리 (`Lean 4`)
*
  * [0. Lean 4 도구 상자: 정의하고 증명하기](chapter-00/index.html)
  * Lean 4에서 단일 입력 계산(`#eval`)과 모든 입력 보편 증명(`theorem`)은 어떻게 맞물리는가?
  * 정리 0.4, `totalEntries_append`
*
  * [1. 행렬과 식의 값](chapter-01/index.html)
  * 컴파일러는 실행 시점 행렬을 보기 전에 인접한 두 전치를 지워도 되는가?
  * 정리 1.5, `transpose_twice` / `value_trans_trans`
*
  * [2. 오류가 있는 평가와 왼쪽 우선](chapter-02/index.html)
  * 여러 덧셈이 서로 다른 모양 불일치로 실패할 때 어떤 첫 오류가 관찰되는가?
  * 보조정리 2.3 및 정리 2.5, `addMatrices_mismatch`, `eval_embed`
*
  * [3. 큰걸음 의미론과 규칙 귀납](chapter-03/index.html)
  * 귀납 술어로 정의한 평가 규칙은 재귀 평가기와 정확히 같은 결과를 유도하는가?
  * 정리 3.2–3.3, `evaluates_iff`
*
  * [4. 의미 동치와 재작성 규칙](chapter-04/index.html)
  * 임의의 식 문맥 속 부분식 재작성이 값과 첫 오류를 모두 지키려면 무엇이 필요한가?
  * 정리 4.5, `Rewrites.sound`
*
  * [5. 최적화기의 정확성: 순회, 보존, 정규형](chapter-05/index.html)
  * 한 번의 순회로 모든 전치 쌍을 지우면서 의미 동치를 보존할 수 있는가?
  * 정리 5.3 및 5.5, `opt_equiv`, `opt_normal`
*
  * [6. 스택 기계와 순차 실행](chapter-06/index.html)
  * 평평한 명령열 두 조각을 이어 붙일 때 공유 스택과 오류는 어떻게 전달되는가?
  * 정리 6.3, `run_append`
*
  * [7. 코드 생성의 정확성](chapter-07/index.html)
  * 왜 코드 생성 정확성 정리는 임의의 시작 스택과 후속 코드를 함께 보존해야 하는가?
  * 정리 7.2 및 7.4, `compile_stack`, `optimized_after`
*
  * [8. 모양 검사와 안전성](chapter-08/index.html)
  * 입력의 모양 정보만으로 오류 없는 평가와 기계 실행의 안전성을 미리 보장할 수 있는가?
  * 정리 8.6 및 따름정리 8.10, `safety`, `compiled_safe`
*
  * [9. 작은걸음 기계 의미론](chapter-09/index.html)
  * 명령 한 걸음씩의 기계 상태 전이는 어떻게 중간 상태를 드러내고 유일한 최종 상태를 보장하는가?
  * 정리 9.8 및 따름정리 9.9, `run_ok_iff`, `MStar.final_unique`
*
  * [10. 앞·뒤 시뮬레이션과 정리의 사슬](chapter-10/index.html)
  * 기계 결정성은 어떻게 앞으로 시뮬레이션을 뒤로 시뮬레이션으로 바꾸고 정리의 사슬을 완성하는가?
  * 정리 10.2, 10.3 및 10.5, `forward`, `backward`, `pipeline`
:::

# 각 장의 6단계 구성과 읽는 법
%%%
tag := "preface-reading"
%%%

구체적인 손 계산과 귀납가정의 이유를 보기도 전에 추상적인 Lean 증명부터 마주치는 일이 없도록, 모든 장은 동일한 6단계 교육 구조로 서술된다.

1. *장 상단 길잡이와 핵심 용어 카드*: 세 항목으로 된 *장 길잡이*(_이 장에서_, _선수 지식_, _이어지는 내용_), 한 줄 Lean 모듈·실습 요약, 그리고 4열 *핵심 용어 요약 카드*(_용어 | 기호 | 뜻 | 첫 등장_)가 장의 지도를 먼저 펼친다.
2. *구체 행렬 손 계산과 이중언어 도식*: $`2\times 3`과 $`3\times 1` 구체 행렬($`A, B, D, S`) 위에서 손으로 먼저 계산한 뒤, 이중언어 접근성 SVG 도식(6·7·10장에는 단계별 스택·시뮬레이션 인터랙티브 트레이스 포함)과 번호 배지가 달린 *판단식 해부 상자* 로 기호를 하나씩 뜯어본다.
3. *증명 직전의 명시적 증명 전략*: 주요 정리에 들어가기 전에 *증명 전략* 문단이 구조적 귀납과 규칙 귀납 중 무엇을 택하는지, 그리고 *왜* 귀납가정을 강화해야 하는지(예: 임의 시작 스택 $`s`나 후속 코드 $`k`에 대한 일반화)를 먼저 짚는다.
4. *개념 쌍 대비표*: 모든 장마다 혼동하기 쉬운 핵심 개념 쌍(`#eval` vs `theorem`, 식 나무 vs 행렬 값, `eval` vs `Evaluates`, `=` vs `≈`, 앞으로 vs 뒤로 시뮬레이션 등)을 나란히 비교하는 표를 둔다.
5. *고장 난 컴파일러 반례*: 전제 하나를 빼거나 패스를 잘못 짰을 때 깨지는 반례 후보들(`fakeTranspose`, `evalRight`, `dupLeft`, `badDrop`, `topOnce`, `rightFirst`, `FlipStep`)을 Lean 정리로 직접 반박한다.
6. *칠판 종합 문제와 67개 기계 검증 Lean 워크북*: 편집기를 열기 전에 종이 위에서 핵심 논증을 조립해 보는 접이식 *칠판 연습* 에 이어, 난이도별 ★/★★/★★★ 연습·과제(1장부터 10장까지 이어지는 스칼라곱 확장 스레드 `C01-SCALE`~`C10-SCALE` 포함)를 브라우저 인라인 워크북과 검사기를 통과한 해답으로 제공한다.

# Lean 실습 환경
%%%
tag := "preface-setup"
%%%

이 책에 실린 67개 실습 문제를 실행하고 검사기로 확인하는 방법은 세 가지다.

1. *브라우저에서 바로 풀기*: 0장–10장의 모든 연습·과제 카드에는 해당 장의 정의를 미리 불러오고 초안을 브라우저에 자동 저장하며 클릭 한 번으로 Lean 4 Web을 여는 인라인 워크북 편집기가 내장되어 있다.
2. *내 컴퓨터에서 풀기*: [Lean 공식 설치 안내](https://lean-lang.org/install/)를 따라 Lean 4와 검사기 실행용 Python 3를 설치한 뒤, 첫 화면이나 장 안내에서 `practice.zip`을 내려받아 압축을 풀고 `pilot` 폴더를 한 번 빌드한다.
3. *GitHub Codespaces에서 풀기*: [Lean 소스](lean/index.html) 페이지의 버튼으로 정확한 Lean 4 도구 모음이 설치된 클라우드 작업 공간을 바로 연다.

```
cd pilot
lake build
lake env lean Chapter00/Core.lean
```

`pilot` 폴더 안에는 문항마다 증명 항 자리에 `sorry`가 놓인 시작 파일(`exercises/NN/CNN-NAME.lean`)과 선언 타입·허용 공리·계산 테스트를 확인하는 검사기 명령(`python3 check_exercise.py CNN-NAME MyFile.lean`)이 준비되어 있다.

Lean 코드는 키보드에 없는 몇 가지 수학 유니코드 기호를 사용한다. VS Code와 온라인 Lean 편집기에서 역슬래시 단축어를 입력하면 기호로 바로 변환된다.

:::table +header
*
  * 입력
  * 결과
*
  * `\to`
  * `→`
*
  * `\and`, `\or`, `\not`
  * `∧`, `∨`, `¬`
*
  * `\ex`, `\iff`, `\forall`
  * `∃`, `↔`, `∀`
*
  * `\<`, `\>`
  * `⟨`, `⟩`
*
  * `\approx`, `\vdash`
  * `≈`, `⊢`
*
  * `\1`, `\2`
  * `₁`, `₂`
:::

# 더 읽을거리
%%%
tag := "preface-further"
%%%

각 장 끝에도 주제별 참고 문헌이 있으며, 아래 네 문헌이 책 전체의 기둥 역할을 한다.

* Xavier Leroy, [_The Formal Verification of Compilers_](https://xavierleroy.org/courses/DSSS-2017/slides.pdf), DeepSpec Summer School 강의 슬라이드, 2017. 제2부의 스택 기계 코드 생성과 10장의 앞으로·뒤로 시뮬레이션 설계가 직접 따르는 청사진이다.
* Xavier Leroy, “Formal verification of a realistic compiler”, _Communications of the ACM_ 52(7), 2009, pp. 107–115. 검증된 C 컴파일러 CompCert의 다단계 시뮬레이션 아키텍처 해설.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 데스크톱판. Lean 4로 배우는 귀납 술어와 연산 의미론 강의 교재.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich, [_Theorem Proving in Lean 4_](https://lean-lang.org/theorem_proving_in_lean4/). Lean 4의 의존 타입 이론과 전술 언어 공식 기준서.
