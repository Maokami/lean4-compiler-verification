-- English SHA-256: aa050e66dc58acca184c8f5927513948b7cb3a94e990243f2de3f2230448bb58
-- Terminology SHA-256: cb0f2eae5f20a998a3fc82dff53bc4e574495f5ad9ed0d4a760bcc87c0146130
import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch08

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "작은걸음 기계 의미론" =>
%%%
tag := "ch09"
file := "chapter-09"
%%%

:::chapterGuide
*이 장에서.* 명령을 실행하기 전과 후의 기계 상태를 기록한다. 기계의 최종 결과가 하나뿐임을 증명하고 6장의 실행 함수와 비교한다.

*선수 지식.* 3장과 5–8장.

*이어지는 내용.* [10장](chapter-10/index.html)에서는 소스 유도와 작은걸음 기계 사슬 사이의 앞·뒤 시뮬레이션을 증명하고 1–9장을 하나의 종단간 컴파일러 정리로 묶는다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch09.html) · [모든 Lean 소스](lean/index.html) · 모듈 `Chapter09` · 실습·과제 5문항 (`C09-TRACE`–`C09-SCALE`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
기계 상태 :: $`σ`, `State` :: 실행 중 구성 `.run code stack`($`⟨c, s⟩`) 또는 멈춘 오류 `.fail err` :: §9.2
한 걸음 :: $`σ \to_ρ σ'`, `MStep` :: 환경 $`ρ`에서 맨 앞 명령 하나를 소비하는 7규칙 작은걸음 전이 :: §9.2
여러 걸음 :: $`σ \to_ρ^* τ`, `MStar` :: 0번 이상의 `MStep` 한 걸음을 이어 붙인 반사·추이 폐포 :: §9.3
최종 상태 :: `Final σ` :: 더 이상 한 걸음 전이가 없는 종료 구성 (`⟨[], s⟩` 또는 `fail err`) :: §9.4
유일한 최종 상태 :: `MStar.final_unique` :: 같은 시작 상태에서 끝난 두 사슬의 도착점이 같음을 보장하는 결정성 따름정리 :: §9.4
:::

컴파일러의 정확성을 증명할 때 대상 기계가 명령을 하나씩 수행하는 과정을 따라갈 수 있다. 소스의 덧셈 하나를 처리하는 동안 대상 기계는 읽기, 넣기, 더하기를 차례로 수행할 수 있다. 8장에서는 검사를 통과한 식의 생성 코드가 성공함을 보였다. 실행이 어디까지 왔는지 나타내려면 그 시점에 남은 명령과 스택이 필요하다.

*기계의 한 걸음을 관계로 쓰면 기계의 실행에 관해 무엇을 증명할 수 있는가?*

명령 하나의 관계를 정의하고, 이 관계로 유한 실행을 구성한 뒤, 끝난 실행을 실행 함수의 결과와 대조한다. 관계로 쓰면 기계에 영원히 반복하는 명령을 넣어도 개별 걸음을 표현할 수 있다.

:::figureDiagram "ch09-small-step-chain"
작은걸음 전이(`MStep` / `MStar`), `Final` 최종 상태로의 결정적 합류, 그리고 끝나지 않는 `RepeatStep` 반복의 표현.
:::

:::table +header
*
  * 비교 기준
  * 재귀 목록 실행 함수 (`run`, 6장)
  * 작은걸음 기계 의미론 (`MStep` / `MStar`, 9장)
*
  * Lean 정의
  * 전체 함수 `Env → List Instr → Stack → Except VMError Stack`
  * 귀납 술어 관계 `MStep ρ : State → State → Prop` 및 `MStar ρ`
*
  * 중간 상태 관찰
  * 재귀 호출 속에 숨어 최종 스택이나 오류만 반환
  * 매 걸음마다 `State.run code stack` 기계 상태를 직접 다룸
*
  * 비종료 명령 확장
  * 같은 상태로 되돌아가는 점프가 있으면 종료성 검사에서 거부됨
  * 인위적인 연료 한계 없이 `RepeatStep`(§9.6)을 자연스럽게 표현
*
  * 결과의 유일성
  * 함수이므로 자동으로 성립
  * `MStep.deterministic` + `final_no_step`으로부터 `MStar.final_unique` 증명
:::

:::table +header
*
  * 앞 장 결과
  * 이 장에서 쓰는 내용
  * Lean 이름
*
  * §3.4–3.5
  * 규칙 분석과 구조적 귀납으로 평가 규칙을 함수와 연결한다.
  * `Evaluates`, `evaluates_iff`
*
  * 정리 5.3
  * 최적화는 값 또는 첫 오류를 보존한다.
  * `opt_equiv`
*
  * 정의 6.1–6.2
  * 명령 하나가 스택에 작용하고, 실행은 명령 목록을 소비한다.
  * `step`, `run`
*
  * 정리 7.2
  * 생성 코드는 모든 시작 스택에서 소스 결과를 보존한다.
  * `compile_stack`
*
  * 따름정리 8.10
  * 검사를 통과한 식의 생성 코드는 추론된 모양의 행렬로 끝난다.
  * `compiled_safe`
:::

```lean -show
namespace Chapter09

open Chapter01 (Matrix transpose scaleMatrix)
open Chapter02 (Env EvalError addMatrices)
open Chapter04 (A B D ρA ρD bigE)
open Chapter05 (opt)
open Chapter06 (Instr Stack VMError step run S observeStack ScaleInstr stepScale)
open Chapter07 (compile)
```

# 왜 걸음을 따로 쓰는가
%%%
tag := "why-small-steps"
%%%

관통 예제 $`E=T(T(x+⟨B⟩))`의 최적화 코드를 실행해 보자. 정리 5.3에 따라 최적화한 식에서도 같은 관찰 결과를 기대할 수 있다. 7장의 컴파일러는 이름에 읽기 명령, 리터럴에 넣기 명령, 덧셈에 더하기 명령을 붙인다. 최적화한 식에는 전치가 없으므로 명령 목록은 $`[\mathrm{load}\ x,\mathrm{push}\ B,\mathrm{add}]`다.

6장의 행렬 $`A`와 $`B`는 2×3이고 $`D`는 3×1이다. 환경 $`ρ_A`는 $`x`를 $`A`에, 다른 모든 이름을 $`D`에 대응시킨다. 시작 스택은 $`[D]`다. 읽기는 $`A`를 맨 위에 놓고, 넣기는 $`B`를 $`A` 위에 놓는다. 더하기는 두 행렬을 합 $`S=A+B`로 바꾼다. 처음 있던 $`D`는 합 아래에 남는다.

:::table +header
*
  * 실행한 명령 수
  * 남은 코드
  * 스택(맨 위부터)
*
  * 0
  * `[load x, push B, add]`
  * `[D]`
*
  * 1
  * `[push B, add]`
  * `[A, D]`
*
  * 2
  * `[add]`
  * `[B, A, D]`
*
  * 3
  * `[]`
  * `[S, D]`
:::

정의 6.2의 함수는 $`\mathrm{ok}([S,D])`를 결과 하나로 돌려준다. 표를 보면 더하기 명령이 아직 남아 있고 두 피연산자가 이미 쌓인 상태를 찾을 수 있다. 그 상태에서 추적을 멈추고 상태의 성질을 살핀 뒤, 같은 코드와 스택에서 다시 이어갈 수 있다.

`run`의 정의는 남은 코드 길이가 반드시 줄어드는 데 의존한다. 명령이 자기 위치로 되돌아갈 수 있다면 다음 상태에 코드와 스택이 그대로 남을 수 있다. 지금의 재귀 호출은 기존 코드 목록의 꼬리를 받으므로 Lean이 허용한다. 뒤로 되돌아가는 명령이 생기면 이 종료 근거를 쓸 수 없다.

표로 피연산자 순서도 확인할 수 있다. 셋째 명령을 시작할 때 스택 맨 위에는 오른쪽 피연산자, 바로 아래에는 왼쪽 피연산자가 있다. 6장에서 모든 더하기 명령에 쓸 순서를 정했다. 연산 결과가 같아 보이는 경우에도 추적에는 이 순서를 확인할 정보가 남는다.

예를 들어 성공한 덧셈에서 두 피연산자를 바꿔도 행렬 원소는 그대로일 수 있다. 실패한 실행에서는 두 모양의 역할이 다르다. 추적에서는 피연산자가 쌓인 위치를 볼 수 있고, 오류에서는 어느 피연산자의 모양인지 확인할 수 있다. 두 관찰은 검사의 서로 다른 부분을 맡는다.

관계는 다음 상태로 갈 수 있음을 기록한다. 같은 걸음을 영원히 반복할 수 있어도 걸음 하나는 유한한 증명으로 보일 수 있다. 우선 기존 명령 네 가지의 관계를 정의한다. 같은 프로그램을 두 관점으로 비교한 뒤 명령 집합을 넓힌다.

# 상태와 일곱 규칙
%%%
tag := "machine-step"
%%%

*정의 9.1 (기계 상태).* *기계 상태*는 남은 코드와 스택의 쌍 $`⟨c,s⟩`이거나 기록된 기계 오류 $`\mathrm{fail}(d)`다. 환경은 한 실행 동안 고정된다. 코드는 아직 실행할 접미 목록이므로 맨 앞 명령이 현재 실행 위치를 가리킨다.

상태 $`⟨[],s⟩`에는 성공한 실행의 스택이 남는다. 실패 상태는 `run`이 오류와 함께 스택을 반환하지 않는 것처럼 기계 오류만 기록한다. 오류는 스택 부족과 모양 불일치를 구분하고, 불일치에는 왼쪽과 오른쪽 모양이 순서대로 남는다.

걸음의 양 끝에 쓸 상태 생성자 두 개를 먼저 선언한다.

```lean
inductive State where
  | run (code : List Instr) (stack : Stack)
  | fail (err : VMError)
```

`State.run`은 코드와 스택을 담는다. `State.fail`에 담기는 `VMError`는 정의 6.1과 같다.

*정의 9.2 (한 걸음).* 판단 $`σ\to_ρ σ'`는 환경 $`ρ`에서 기계가 상태 $`σ`에서 상태 $`σ'`로 *한 걸음* 갈 수 있음을 뜻한다. 이런 실행 설명을 *작은걸음* 의미론이라 한다. 일곱 규칙은 각각 명령 하나를 소비하거나 그 명령에서 난 오류를 기록한다.

Load는 환경에서 행렬을 찾고 Push는 주어진 리터럴을 쓴다. 두 규칙 모두 기존 스택 전체 위에 행렬 하나를 올린다.

$$`\dfrac{}{\langle \mathrm{load}\ x::c,s\rangle\to_ρ\langle c,ρ(x)::s\rangle}\;\textsf{Load}\qquad\dfrac{}{\langle \mathrm{push}\ m::c,s\rangle\to_ρ\langle c,m::s\rangle}\;\textsf{Push}`

Transpose는 맨 위 행렬을 전치로 바꾼다. 빈 스택에서는 같은 명령에 피연산자 하나가 필요하므로 오류 상태로 간다.

$$`\dfrac{}{\langle \mathrm{transpose}::c,m::s\rangle\to_ρ\langle c,τ(m)::s\rangle}\;\textsf{Trans}\qquad\dfrac{}{\langle \mathrm{transpose}::c,[]\rangle\to_ρ\mathrm{fail}(\mathrm{stackUnderflow}(1))}\;\textsf{TransUnderflow}`

다음 두 규칙에는 스택 맨 위에 행렬 두 개가 필요하다. 맨 위의 $`b`가 오른쪽 피연산자이고 그 아래 $`a`가 왼쪽 피연산자다. 두 규칙은 시작 상태의 모양이 같고, 같은 순서로 호출한 `addMatrices`의 결과를 전제로 삼는다.

$$`\dfrac{\mathrm{addMatrices}\ a\ b=\mathrm{ok}(m)}{\langle \mathrm{add}::c,b::a::s\rangle\to_ρ\langle c,m::s\rangle}\;\textsf{AddOk}`

$$`\dfrac{\mathrm{addMatrices}\ a\ b=\mathrm{error}(d)}{\langle \mathrm{add}::c,b::a::s\rangle\to_ρ\mathrm{fail}(\mathrm{eval}(d))}\;\textsf{AddError}`

AddUnderflow는 스택에 항목이 두 개 미만일 때 적용된다. 빈 스택과 항목이 하나인 스택을 함께 다룬다.

$$`\dfrac{|s|<2}{\langle \mathrm{add}::c,s\rangle\to_ρ\mathrm{fail}(\mathrm{stackUnderflow}(2))}\;\textsf{AddUnderflow}`

§9.1 표에서 끝에서 두 번째 행을 보자. 맨 앞 명령은 `add`이고 스택은 `[B, A, D]`다. $`A`와 $`B`의 모양이 같으므로 아래 전제로 AddOk를 적용하면 마지막 행을 얻는다. 이 추론이 소비하는 행렬은 두 피연산자뿐이므로 $`D`는 남는다.

$$`\dfrac{\mathrm{addMatrices}\ A\ B=\mathrm{ok}(S)}{\langle [\mathrm{add}],[B,A,D]\rangle\to_{ρ_A}\langle [],[S,D]\rangle}\;\textsf{AddOk}`

실패한 명령에도 시도한 한 걸음을 센다. 예를 들어 빈 스택에 전치가 남은 상태에서 한 걸음으로 스택 부족 오류에 닿는다. 출발점은 명령이 남은 상태이고, 도착점에는 오류만 담긴다. 이 규칙이 없으면 같은 출발점에 다음 상태가 없고 추적에는 무엇이 실패했는지 남지 않는다.

규칙 이름을 이용해 관찰한 걸음을 분류할 수도 있다. 더하기의 도착 상태에 남은 코드와 스택이 있다고 하자. AddError와 AddUnderflow의 결론은 실패 상태이므로 유도의 마지막이 될 수 없다. 판단을 역전하면 AddOk의 전제로부터 두 피연산자를 사용한 정확한 덧셈 등식을 얻는다.

각 규칙을 결론과 전제가 같은 Lean 생성자 하나로 옮긴다.

```lean
inductive MStep (ρ : Env) : State → State → Prop where
  | load (x : String) (c : List Instr) (s : Stack) :
      MStep ρ (.run (.load x :: c) s) (.run c (ρ x :: s))
  | push (m : Matrix) (c : List Instr) (s : Stack) :
      MStep ρ (.run (.push m :: c) s) (.run c (m :: s))
  | trans (c : List Instr) (m : Matrix) (s : Stack) :
      MStep ρ (.run (.transpose :: c) (m :: s)) (.run c (transpose m :: s))
  | transUnderflow (c : List Instr) :
      MStep ρ (.run (.transpose :: c) []) (.fail (.stackUnderflow 1))
  | addOk {c : List Instr} {a b m : Matrix} {s : Stack} :
      addMatrices a b = .ok m →
      MStep ρ (.run (.add :: c) (b :: a :: s)) (.run c (m :: s))
  | addError {c : List Instr} {a b : Matrix} {s : Stack} {d : EvalError} :
      addMatrices a b = .error d →
      MStep ρ (.run (.add :: c) (b :: a :: s)) (.fail (.eval d))
  | addUnderflow {c : List Instr} {s : Stack} :
      s.length < 2 → MStep ρ (.run (.add :: c) s) (.fail (.stackUnderflow 2))
```

`MStep`은 `State` 값 두 개의 관계다. 매개변수 `ρ`는 모든 생성자가 공유한다. 두 상태는 인덱스다. 예를 들어 `addOk`의 결론에는 출발 상태의 맨 앞 명령과 도착 상태의 코드와 스택이 정해져 있다.

# 여러 걸음으로 잇기
%%%
tag := "machine-star"
%%%

한 걸음은 명령 하나를 수행한 뒤 어디에 있는지 알려 준다. 최적화한 프로그램 전체가 $`⟨[],[S,D]⟩`에 닿는다고 하려면 세 걸음을 연결해야 한다. 한 걸음의 끝과 다음 걸음의 시작은 남은 코드와 스택을 모두 포함해 같아야 한다. 환경은 사슬 전체에서 고정된다.

*정의 9.3 (여러 걸음).* 판단 $`σ\to_ρ^*τ`는 $`σ`에서 유한한 *여러 걸음*을 이어 $`τ`에 닿을 수 있음을 뜻한다. Refl은 길이 0인 사슬을 준다. Step은 도착 상태에서 시작하는 사슬의 앞에 한 걸음을 붙인다.

$$`\dfrac{}{σ\to_ρ^*σ}\;\textsf{Refl}\qquad\dfrac{σ\to_ρ υ\quad υ\to_ρ^*τ}{σ\to_ρ^*τ}\;\textsf{Step}`

사슬은 두 관점으로 읽을 수 있다. 실행을 보면 유한한 구간에서 방문한 상태의 목록이다. 증명을 보면 이웃한 두 상태 사이에 올바른 걸음이 있다는 근거가 있다. 상태만 나열하면 명령 사이에 아무 스택이나 적을 수 있다. 생성자는 앞 상태에서 그 스택을 실제로 얻는다는 증명을 요구한다.

Refl은 코드가 남았는지와 관계없이 모든 상태에 적용된다. 따라서 여러 걸음 판단만으로 종료를 주장할 수 없다. 표에서 읽기와 넣기 뒤에도 사슬을 끝낼 수 있다. 도착점이 빈 코드를 가진 상태나 실패 상태라고 함께 지정하면 종료에 대한 진술을 얻는다.

이 관계는 한 걸음 관계의 *반사·추이 폐포*다. 반사성은 Refl에서 얻는다. 추이성에는 중간 상태까지의 사슬과 거기서 목적지까지 가는 사슬이 필요하다. 첫 사슬에 귀납을 적용한다. 첫 사슬이 비어 있으면 둘째 사슬이 결과다. 첫 사슬에 걸음이 있으면 그 걸음을 보존하고, 남은 걸음과 둘째 사슬에는 귀납가정을 적용한다.

사슬 생성자 두 개를 정의하고 한 사슬의 끝이 다른 사슬의 시작과 같으면 두 사슬을 이을 수 있음을 증명한다.

```lean
inductive MStar (ρ : Env) : State → State → Prop where
  | refl (σ : State) : MStar ρ σ σ
  | step {σ₁ σ₂ σ₃ : State} : MStep ρ σ₁ σ₂ → MStar ρ σ₂ σ₃ → MStar ρ σ₁ σ₃

theorem MStar.trans {ρ : Env} {σ₁ σ₂ σ₃ : State}
    (h₁ : MStar ρ σ₁ σ₂) (h₂ : MStar ρ σ₂ σ₃) : MStar ρ σ₁ σ₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)
```

폐포 전체의 매개변수 `ρ`는 `MStep`과 같다. `MStar.trans`의 귀납에서 중간 도착점은 첫 유도에 따라 달라진다. 따라서 귀납가정은 그 유도에서 주어진 도착점으로부터 시작하는 `h₂`를 인자로 받는다.

§9.1 실행에서 마지막 상태 뒤에 Refl을 놓는다. 앞에 AddOk, Push, Load를 차례로 붙인다. Lean에서는 중첩한 `MStar.step`으로 같은 사슬을 만든다. 목표에는 생성 코드를 쓰고, `change` 줄에서 계산한 명령 목록을 명시한다. 시작 스택과 마지막 스택은 그대로다.

```lean
example : MStar ρA (.run (compile (opt bigE)) [D]) (.run [] [S, D]) := by
  change MStar ρA (.run [.load "x", .push B, .add] [D]) (.run [] [S, D])
  exact .step (.load "x" [.push B, .add] [D])
    (.step (.push B [.add] [A, D]) (.step (.addOk rfl) (.refl (.run [] [S, D]))))
```

오류도 사슬의 끝이 된다. 두 번째 추적은 모든 이름에서 $`D`를 주는 $`ρ_D`와 빈 시작 스택 $`[]`를 사용한다. Load 뒤에는 $`[D]`, Push 뒤에는 $`[B,D]`가 놓인다. AddError는 왼쪽 3×1과 오른쪽 2×3을 확인해 세 번째 걸음에서 그 순서로 불일치를 기록한다.

```lean
example : MStar ρD (.run (compile (opt bigE)) []) (.fail (.eval (.shapeMismatch (3, 1) (2, 3)))) := by
  change MStar ρD (.run [.load "x", .push B, .add] []) (.fail (.eval (.shapeMismatch (3, 1) (2, 3))))
  exact .step (.load "x" [.push B, .add] [])
    (.step (.push B [.add] [D])
      (.step (.addError rfl) (.refl (.fail (.eval (.shapeMismatch (3, 1) (2, 3)))))))
```

두 예제의 마지막 `.refl`은 0걸음의 사슬을 증명한다. 오류 예제에서는 이 사슬의 끝점이 실패 상태다. 그 상태에 빈 사슬을 만들 수 있다는 말은 이미 오류에 닿았다는 뜻이다. Refl은 그 상태에서 명령을 한 번 더 실행할 수 있다는 규칙이 아니다.

표는 `MStar.trans`의 비어 있지 않은 경우를 따라간다. 둘째 생성자의 전제에 이름을 붙였을 때 Lean이 보여 주는 지역 이름을 쓴다.

:::table +header
*
  * 증명 위치
  * 사용할 사실
  * 목표
*
  * `induction h₁`의 step 경우
  * `ih : MStar ρ σ₃✝ σ₃ → MStar ρ σ₂✝ σ₃`와 `h₂ : MStar ρ σ₃✝ σ₃`
  * `⊢ MStar ρ σ₁✝ σ₃`
*
  * `h₂`에 귀납가정을 적용한 뒤
  * `tail : MStar ρ σ₂✝ σ₃`와 `hs : MStep ρ σ₁✝ σ₂✝`
  * `⊢ MStar ρ σ₁✝ σ₃`
*
  * `hs`를 앞에 붙인 뒤
  * step 생성자가 `hs`와 `tail`을 결합한다.
  * 닫힘
:::

귀납가정으로 사슬의 꼬리를 얻어도 목표는 같다. 새로 얻은 사실은 사슬 전체이므로 생성자의 두 번째 인자를 채운다. 첫 번째 인자에는 한 걸음 증명 `hs`가 필요하다.

# 결정성과 최종 상태
%%%
tag := "final-states"
%%%

추적에서 성공한 끝과 실패한 끝을 하나씩 보았다. `add` 바로 앞에서 멈춘 접두 경로도 사슬이지만 아직 명령 하나가 남는다. 다음 정의에서는 종료를 나타내는 끝점과 유한한 사슬의 다른 끝점을 구별한다.

*정의 9.4 (최종 상태).* *최종 상태*는 임의의 스택 $`s`에 대해 $`⟨[],s⟩`이거나 임의의 기계 오류 $`d`에 대해 $`\mathrm{fail}(d)`인 상태다. 코드와 스택을 가진 상태가 최종인지 여부는 코드가 정한다. 전치 명령이 남은 빈 스택은 최종 상태가 아니며, 다음 걸음에서 스택 부족을 기록한다.

*보조정리 9.5 (최종 상태에서 걸음 없음).* $`σ`가 최종이면 $`σ\to_ρτ`인 $`τ`는 없다. 규칙마다 시작 상태를 확인하면 맨 앞에 명령이 하나씩 있다. 코드가 비어 있으면 맨 앞 명령이 없고, 실패 상태에는 코드 자체가 없다.

최종 상태를 판정하는 술어를 쓰고, 술어를 만족한 상태에서 시작하는 걸음을 배제한다.

```lean
def Final : State → Prop
  | .run [] _ => True
  | .fail _ => True
  | .run (_ :: _) _ => False

theorem final_no_step {ρ : Env} {σ σ' : State} (hf : Final σ) : ¬ MStep ρ σ σ' := by
  intro h
  cases h <;> simp [Final] at hf
```

증명은 3장에서 도입한 역전 기법 `cases h`로 가정한 걸음을 분석한다. 각 가지의 출발 상태는 `Final`에서 코드가 비어 있지 않은 절에 맞으므로 가정 `hf`가 거짓이 된다.

:::annotatedFormula
$`(\sigma \to_\rho^* \sigma_1) \;\land\; (\sigma \to_\rho^* \sigma_2) \;\land\; \mathrm{Final}\ \sigma_1 \;\land\; \mathrm{Final}\ \sigma_2 \;\Longrightarrow\; \sigma_1 = \sigma_2`

*종료 뒤 전이 불가 (`final_no_step`, 보조정리 9.5)*: 한쪽 사슬은 `refl`(이미 `Final`)에서 멈추고 다른 사슬은 한 걸음 `step`을 더 나아가는 비대칭 갈래를 모순으로 닫는다.

*한 걸음 결정성 (`MStep.deterministic`, 정리 9.6)*: 비어 있지 않은 두 사슬의 첫 걸음 `σ → σ'`과 `σ → σ''`이 정확히 같은 다음 상태 `σ' = σ''`로 만나게 강제한다.
:::

*증명 전략.* 두 한 걸음 유도를 동시에 역전(`cases h₁ <;> cases h₂`)하여 `MStep.deterministic`을 증명한다. 49개 생성자 조합 가운데 맨 앞 명령이 다른 조합은 즉시 사라지고, `addOk`와 `addError`는 같은 `addMatrices a b` 결과에서 충돌하며, `addUnderflow`(`s.length < 2`)는 피연산자 두 개가 놓인 스택 `b :: a :: rest`(`2 ≤ length`)와 모순된다. 그다음 첫 사슬 `h₁`에 규칙 귀납을 쓰고 매 단계 `h₂`를 역전하면, `final_no_step`이 `refl`/`step` 혼합 쌍을 없애고 `MStep.deterministic`이 두 꼬리 사슬의 출발점을 하나로 맞춘다 (`MStar.final_unique`).

*정리 9.6 (결정성).* 한 걸음 유도 두 개가 같은 환경에서 같은 상태로 시작하면 도착점이 같다. 걸음이 주어졌을 때의 유일성을 증명한 결과다. C09-STUCK 연습에서는 최종이 아닌 상태에 걸음이 실제로 존재하는지 따로 살핀다.

공유하는 출발 상태의 맨 앞 명령을 확인한다. Load와 Push에는 각각 규칙이 하나뿐이다. Trans와 TransUnderflow는 출발 스택 모양이 달라 함께 적용될 수 없다. 두 피연산자를 가진 덧셈 규칙은 같은 식 `addMatrices a b`를 본다. 이 식은 성공값과 실패값에 동시에 같을 수 없다. 두 성공값에는 같은 행렬이 들어 있고, 두 실패값에는 같은 오류가 들어 있다.

피연산자가 두 개 있는 규칙도 AddUnderflow와 비교해야 한다. 앞 규칙의 스택 길이는 $`|s|+2`다. 뒤 규칙은 길이가 2 미만이라고 요구한다. 행렬의 원소와 모양이나 꼬리 스택의 내용에 관계없이 두 전제를 함께 만족할 수 없다.

규칙의 결론과 전제에 적힌 정보로 규칙을 비교했다. AddOk와 AddError 사이에 우선순위를 두지 않았다. 규칙 판단은 유도할 수 있는 결과를 모두 허용하므로 생성자 선언 순서를 바꿔도 겹침을 해결할 수 없다. 여기서는 시작 모양이 겹치는 두 규칙의 전제가 동시에 성립하지 않음을 증명했다.

익숙한 실행 여럿이 여전히 성공해도 규칙을 바꾸면 증명은 깨질 수 있다. AddUnderflow가 원소가 정확히 두 개인 스택에도 적용된다면 읽기와 넣기 뒤 더하기의 도착점이 둘이 될 수 있다. 같은 상태에서도 올바른 합과 스택 부족 오류가 동시에 따라온다. 길이 조건은 원소가 두 개인 모든 스택에서 이 충돌을 막는다.

두 유도를 모두 경우 분석하고 결론과 가정을 함께 단순화한다.

```lean
theorem MStep.deterministic {ρ : Env} {σ σ₁ σ₂ : State}
    (h₁ : MStep ρ σ σ₁) (h₂ : MStep ρ σ σ₂) : σ₁ = σ₂ := by
  cases h₁ <;> cases h₂ <;> simp_all [Nat.add_assoc, Nat.not_lt.mpr (Nat.le_add_left 2 _)]
```

`simp_all`은 목표와 다른 가정을 단순화하는 데 현재 가정을 사용한다. 여기서는 같은 생성자, 서로 다른 명령, `Except` 결과의 등식을 처리한다. 길이 사실은 AddUnderflow와 비교하는 나머지 경우를 배제한다. `Nat.add_assoc`로 두 번 더한 1을 묶은 뒤 `Nat.not_lt`에 관한 사실로 길이 2 미만을 배제한다.

길이 사실만 따로 떼면 §0.8의 `omega`로도 증명할 수 있다. `List.length_cons`로 항목을 하나씩 드러내면 선형 산술이 남는다. 위 정리에서는 이 부분에 자연수의 명시적인 하한을 사용했다.

```lean
example (a b : Matrix) (s : Stack) : ¬ (b :: a :: s).length < 2 := by
  simp only [List.length_cons]
  omega
```

*따름정리 9.9 (최종 상태의 유일성).* 환경 $`ρ`에서 두 유한 사슬이 같은 상태에서 시작해 각각 최종 상태에 닿으면 두 최종 상태가 같다. 정상 종료의 스택과 오류 모두에 적용된다. 특히 한 사슬은 성공하고 다른 사슬은 실패하는 경우를 배제한다.

첫 사슬에 귀납을 적용하며 둘째 사슬과 비교한다. 둘 다 비어 있으면 같은 출발점에서 끝난다. 정확히 한쪽만 비어 있으면 그 사슬의 끝점은 이미 최종 상태다. 다른 사슬의 첫 걸음이 보조정리 9.5와 모순된다.

두 사슬에 모두 첫 걸음이 있으면 정리 9.6이 두 다음 상태를 같다고 말한다. 둘째 사슬의 꼬리가 첫 사슬의 다음 상태에서 시작하도록 다시 쓴 뒤 귀납가정을 적용한다. 꼬리에서 바뀐 것은 시작점뿐이므로 원래 사슬에 대한 최종성 가정을 이어 쓸 수 있다.

빈 사슬이 나오는 경우와 두 걸음을 비교하는 경우를 Lean으로 증명한다.

```lean
theorem MStar.final_unique {ρ : Env} {σ σ₁ σ₂ : State}
    (h₁ : MStar ρ σ σ₁) (h₂ : MStar ρ σ σ₂) (f₁ : Final σ₁) (f₂ : Final σ₂) :
    σ₁ = σ₂ := by
  induction h₁ with
  | refl =>
    cases h₂ with
    | refl => rfl
    | step hs _ => exact absurd hs (final_no_step f₁)
  | step hs _ ih =>
    cases h₂ with
    | refl => exact absurd hs (final_no_step f₂)
    | step hs' rest => exact ih (MStep.deterministic hs' hs ▸ rest) f₁
```

`absurd`는 명제의 증명과 그 부정의 증명을 받아 목표를 닫는다. 여기서는 최종 출발점의 걸음과 `final_no_step`이 준 부정을 넘긴다. 마지막 가지에서 `▸`는 두 다음 상태의 등식으로 두 꼬리의 시작을 맞춘다.

# 관계와 실행 함수의 대응
%%%
tag := "machine-run"
%%%

기계 규칙에 6장과 같은 연산을 사용했다. 두 서술이 실제로 일치하는지는 정리로 보인다. AddError를 잘못 쓰면 결정성을 유지하면서도 오류 안의 피연산자 순서를 잃을 수 있다. 다음 두 정리는 명령 하나부터 시작해 임의의 코드 목록까지 정확한 대응을 확립한다.

*정리 9.7 (한 걸음과 함수).* $`⟨i::c,s⟩`에서 관계로 $`σ`에 닿을 필요충분조건은 `step ρ i s`의 결과가 $`σ`를 나타내는 것이다. 스택 $`t`로 성공하면 상태는 $`⟨c,t⟩`다. 오류 $`d`가 나면 상태는 $`\mathrm{fail}(d)`다.

증명은 §3.4–3.5의 방식을 따른다. 한 방향에서는 규칙 유도를 분석해 함수가 대응하는 절을 택함을 보인다. 다른 방향에서는 명령과 스택을 나눠 함수 결과에 맞는 생성자를 고른다. 성공하는 모든 경우에 남은 코드의 꼬리는 그대로다.

첫 방향의 AddOk 가지를 보자. 생성자가 `addMatrices a b`의 등식을 준다. 이 등식으로 다시 쓰면 `step`은 기존 스택의 꼬리 위에 합을 담아 반환한다. 역방향에서는 피연산자가 두 개 있는 경우 덧셈 결과를 나눠 AddOk 또는 AddError를 고른다. 스택의 구조를 나누는 단계에서 두 규칙에 앞서 스택 부족을 처리한다.

정의 9.2의 일곱 경우를 써서 양방향을 증명한다.

```lean
theorem mstep_iff_step {ρ : Env} {i : Instr} {c : List Instr} {s : Stack} {σ : State} :
    MStep ρ (.run (i :: c) s) σ ↔
      match step ρ i s with
      | .ok s' => σ = .run c s'
      | .error err => σ = .fail err := by
  constructor
  · intro h
    cases h with
    | load | push | trans | transUnderflow => rfl
    | addOk h | addError h =>
      simp only [step, h]
      rfl
    | addUnderflow short =>
      cases s with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b tail =>
          have enough : 2 ≤ (a :: b :: tail).length :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tail.length))
          exact absurd short (Nat.not_lt_of_ge enough)
  · intro h
    cases i with
    | load x =>
      change σ = .run c (ρ x :: s) at h
      subst σ
      exact .load x c s
    | push m =>
      change σ = .run c (m :: s) at h
      subst σ
      exact .push m c s
    | transpose =>
      cases s with
      | nil =>
        change σ = .fail (.stackUnderflow 1) at h
        subst σ
        exact .transUnderflow c
      | cons m rest =>
        change σ = .run c (transpose m :: rest) at h
        subst σ
        exact .trans c m rest
    | add =>
      cases s with
      | nil =>
        change σ = .fail (.stackUnderflow 2) at h
        subst σ
        exact .addUnderflow (Nat.zero_lt_succ 1)
      | cons b rest =>
        cases rest with
        | nil =>
          change σ = .fail (.stackUnderflow 2) at h
          subst σ
          exact .addUnderflow (Nat.lt_succ_self 1)
        | cons a tail =>
          cases ha : addMatrices a b with
          | ok m =>
            simp only [step, ha] at h
            change σ = .run c (m :: tail) at h
            subst σ
            exact .addOk ha
          | error err =>
            simp only [step, ha] at h
            change σ = .fail (.eval err) at h
            subst σ
            exact .addError ha
```

두 방향은 같은 경우들에 서로 다른 방법으로 들어간다. 첫 방향은 유도에서 피연산자와 전제를 받는다. 둘째 방향은 명령과 스택과 `addMatrices`의 등식에서 구한다. 3장에서처럼 역전으로 유도의 타입에 들어 있던 정보를 꺼낸다.

*정리 9.8 (유한 실행과 함수).* 임의의 코드 $`c`, 시작 스택 $`s`, 환경 $`ρ`에서 함수의 성공 결과는 그 스택과 빈 코드를 갖는 상태로 가는 사슬과 동치다. 함수의 오류 결과는 그 오류를 담은 실패 상태로 가는 사슬과 동치다.

$$`\begin{aligned}\mathrm{run}\ ρ\ c\ s=\mathrm{ok}(t)&\iff\langle c,s\rangle\to_ρ^*\langle [],t\rangle,\\ \mathrm{run}\ ρ\ c\ s=\mathrm{error}(d)&\iff\langle c,s\rangle\to_ρ^*\mathrm{fail}(d).\end{aligned}`

두 동치의 첫 방향은 코드 목록으로 귀납하면서 `run`의 계산을 따른다. 성공한 명령이 만든 스택에서 귀납가정을 시작할 수 있도록 시작 스택을 임의로 둔다. 빈 목록은 이미 현재 상태에 닿아 있다. 목록이 비어 있지 않으면 정리 9.7에서 명령의 결과에 대응하는 첫 걸음을 얻는다.

명령이 성공하면 그 걸음을 귀납가정이 준 사슬 앞에 붙인다. 실패하면 오류 걸음에 실패 상태에서 시작하는 빈 꼬리를 붙인다. 목록에 명령이 더 있어도 오류 뒤에는 남은 명령이 실행되지 않는다.

`run`을 경우 분석해 얻는 상태에 닿음을 보이면 두 동치의 정방향을 한꺼번에 증명할 수 있다.

```lean
private theorem run_reaches (ρ : Env) (c : List Instr) (s : Stack) :
    MStar ρ (.run c s) (match run ρ c s with
      | .ok s' => .run [] s'
      | .error err => .fail err) := by
  induction c generalizing s with
  | nil => exact .refl (.run [] s)
  | cons i rest ih =>
    cases hs : step ρ i s with
    | ok next =>
      have h : MStep ρ (.run (i :: rest) s) (.run rest next) :=
        mstep_iff_step.mpr (by rw [hs])
      rw [run, hs]
      exact .step h (ih next)
    | error err =>
      have h : MStep ρ (.run (i :: rest) s) (.fail err) :=
        mstep_iff_step.mpr (by rw [hs])
      rw [run, hs]
      exact .step h (.refl (.fail err))
```

보조정리는 `run`이 가리키는 끝에 닿는 사슬 하나를 만든다. `ok` 경우에는 계산을 새 스택을 쓰는 재귀 호출로 바꾼다. `error` 경우에는 계산 결과가 오류로 바뀌므로 Refl로 사슬을 바로 닫는다.

이 귀납에서 코드의 꼬리와 새 스택의 역할은 다르다. 코드가 구조적으로 작아져 귀납을 적용할 수 있다. 새 스택은 길어지거나 짧아지거나 맨 위 행렬이 바뀔 수 있다. 시작 스택을 고정한 채 귀납하면 읽기 뒤에 쓸 가정이 없다. 꼬리 코드는 행렬이 하나 더 있는 스택에서 실행되기 때문이다.

실패 가지에는 귀납가정이 필요 없다. 원래 코드에 긴 꼬리가 있어도 도착점은 실패 상태다. 따라서 정리 9.8은 오류 위치가 아니라 오류에 담긴 값을 대조한다. 관계에서는 오류 걸음의 출발 상태로 위치를 알 수 있고, 함수는 결과의 오류 값이 같음을 보장한다.

각 역방향에서는 주어진 사슬이 정리에 적힌 최종 상태에 닿는다. 보조정리는 같은 출발점에서 `run`의 계산 결과에 대응하는 상태로 가는 둘째 사슬을 준다. 두 끝점이 정의 9.4를 만족하므로 따름정리 9.9로 같아진다. 같은 최종 상태는 생성자와 스택 또는 오류가 같다. 서로 다른 생성자 사이의 등식은 성립할 수 없다.

두 결과에 보조정리를 적용하고 각 역방향에 최종 상태의 유일성을 쓴다.

```lean
theorem run_ok_iff {ρ : Env} {c : List Instr} {s s' : Stack} :
    run ρ c s = .ok s' ↔ MStar ρ (.run c s) (.run [] s') := by
  have reaches := run_reaches ρ c s
  constructor
  · intro h
    simpa [h] using reaches
  · intro h
    cases hr : run ρ c s with
    | ok result =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same
      rfl
    | error err =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same

theorem run_error_iff {ρ : Env} {c : List Instr} {s : Stack} {err : VMError} :
    run ρ c s = .error err ↔ MStar ρ (.run c s) (.fail err) := by
  have reaches := run_reaches ρ c s
  constructor
  · intro h
    simpa [h] using reaches
  · intro h
    cases hr : run ρ c s with
    | ok result =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same
    | error reason =>
      rw [hr] at reaches
      have same := MStar.final_unique reaches h trivial trivial
      cases same
      rfl
```

`run`이 스택을 돌려주고 주어진 사슬도 빈 코드 상태에 닿으면 `cases same`이 두 스택을 같게 만든다. `run`이 오류를 돌려주는데 주어진 사슬이 빈 코드 상태에 닿았다면 같은 전술로 불가능한 등식을 없앤다. 오류 동치에서는 두 생성자의 역할이 서로 바뀐다.

최적화한 식을 $`ρ_A`에서 실행한 최종 스택에는 행렬 두 개가 있다. 첫 행렬의 모양은 2×3이고 두 행은 $`[-1,0,1]`과 $`[2,3,4]`다. 그대로 남은 $`D`는 3×1이며 열의 원소는 차례로 2, 1, 0이다. $`ρ_D`에서는 §9.3과 같은 순서로 두 불일치 모양을 보고한다.

§9.3에서 사용한 시작 스택을 그대로 써서 두 실행을 계산한다.

```lean (name := ch09Runs)
#eval observeStack (run ρA (compile (opt bigE)) [D])
#eval observeStack (run ρD (compile (opt bigE)) [])
```

```leanOutput ch09Runs
Chapter06.Observation.ok [((2, 3), [[-1, 0, 1], [2, 3, 4]]), ((3, 1), [[2], [1], [0]])]
```

```leanOutput ch09Runs
Chapter06.Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch (3, 1) (2, 3)))
```

정리 7.2는 소스 결과에서 출발해 생성 코드의 `run` 등식을 준다. 정리 9.8은 그 등식을 사슬로 옮긴다. 따름정리 8.10의 전제도 있으면, 빈 코드 상태의 맨 위 행렬은 추론한 모양을 갖는다. 앞 장의 정리들이 끝점을 주고, 규칙으로 중간 상태를 살필 수 있다.

§8.6의 복합 식 $`e_{\star}=⟨B⟩+T(T(x+⟨B⟩))`에서 이 중간 기계 상태들을 직접 따라가 보자. 최적화한 $`\mathrm{opt}(e_{\star})=⟨B⟩+(x+⟨B⟩)`는 *명령* 5개로 번역되어, 환경 $`ρ_A`와 *시작 스택* $`[D]`에서 호출자의 *후속 코드* $`k=[\mathrm{transpose}]` 앞에 놓여 실행된다. 작은걸음 6번을 모두 펼쳐 보면 중첩된 부분식들이 살아 있는 값을 덮어쓰지 않고 하나의 평평한 *스택*을 어떻게 나누어 쓰는지 드러난다. 1걸음은 바깥 왼쪽 행렬 $`B`를 $`[D]` 위에 올려 두고, 2–4걸음은 고정된 두 행렬 프레임 $`[B,D]` 위에서 안쪽 합 $`x+⟨B⟩`를 계산하며($`[B,A,B,D]`에서 최대 깊이 4에 도달), 5걸음은 $`k` 바로 앞에서 $`[S,B,D]`를 $`[B+S,D]`로 합치고, 6걸음은 호출자의 `transpose`를 실행해 최종 상태 $`⟨[],[τ(B+S),D]⟩`에서 멈춘다.

:::table +header
*
  * 걸음과 규칙
  * 남은 코드
  * 스택 (꼭대기 먼저)
  * 활성 부분식과 프레임 불변량
*
  * 0 (시작)
  * `[push B, load x, push B, add, add, transpose]`
  * $`[D]`
  * 호출자 스택 $`s_0=[D]` 위에서 `G(⟨B⟩)` 시작
*
  * 1 (`Push`)
  * `[load x, push B, add, add, transpose]`
  * $`[B,D]`
  * `G(⟨B⟩)` 완료, 깊어진 스택 $`s_1=[B,D]` 위에서 `G(x+⟨B⟩)` 시작
*
  * 2 (`Load`)
  * `[push B, add, add, transpose]`
  * $`[A,B,D]`
  * `G(x)` 완료, $`s_2=[A,B,D]` 위에서 안쪽 `G(⟨B⟩)` 시작
*
  * 3 (`Push`)
  * `[add, add, transpose]`
  * $`[B,A,B,D]`
  * 고정된 $`[B,D]` 위에 안쪽 두 피연산자 준비 (최대 깊이 4)
*
  * 4 (`AddOk`)
  * `[add, transpose]`
  * $`[S,B,D]`
  * `G(x+⟨B⟩)` 완료 ($`S=A+B`), $`S` 아래에 $`s_1=[B,D]` 복원
*
  * 5 (`AddOk`)
  * `[transpose]`
  * $`[B+S,D]`
  * `G(opt e_star)` 완료, 후속 코드 `k` 직전에 $`s_0=[D]` 복원
*
  * 6 (`Trans`)
  * `[]`
  * $`[τ(B+S),D]`
  * 호출자 후속 코드가 `Final` 상태에서 종료 ($`3\times 1` 위의 $`3\times 2`)
:::

```lean -keep
def sumBS : Matrix := ⟨2, 3, fun i j => B.entry i j + S.entry i j⟩

example : compile (opt (.add (.lit B) bigE)) ++ [.transpose] =
    [.push B, .load "x", .push B, .add, .add, .transpose] := rfl

example : MStar ρA
    (.run (compile (opt (.add (.lit B) bigE)) ++ [.transpose]) [D])
    (.run [] [transpose sumBS, D]) := by
  change MStar ρA
    (.run [.push B, .load "x", .push B, .add, .add, .transpose] [D])
    (.run [] [transpose sumBS, D])
  exact .step (.push B [.load "x", .push B, .add, .add, .transpose] [D])
    (.step (.load "x" [.push B, .add, .add, .transpose] [B, D])
      (.step (.push B [.add, .add, .transpose] [A, B, D])
        (.step (.addOk (m := S) rfl)
          (.step (.addOk (m := sumBS) rfl)
            (.step (.trans [] sumBS [D])
              (.refl (.run [] [transpose sumBS, D])))))))
```

# 더 나아가기
%%%
tag := "ch09-going-further"
%%%

## 반복 명령
%%%
tag := "repeat-instruction"
%%%

기계에 별도 명령 Repeat를 추가하자. Repeat를 실행하면 스택을 보존한 채 같은 명령으로 돌아간다. 실제 기계의 점프는 저장된 프로그램의 위치를 가리킨다. 여기서는 자기 위치로 되돌아가는 명령 하나로 어떤 문제가 생기는지 보인다.

$$`\dfrac{}{\langle \mathrm{repeat},s\rangle\to_ρ\langle \mathrm{repeat},s\rangle}\;\textsf{Repeat}`

스택이 $`[D]`라면 규칙을 한 번 적용한 상태와 두 번 적용한 상태가 같다. 이 적용을 유한한 횟수만큼 계속할 수 있다. 유한 접두 경로의 모든 끝점에는 Repeat가 남는다. 처음 상태로 돌아왔다는 사실만으로 실행의 종료를 알 수 없다.

기존 상태와 걸음은 확장의 기본 경우로 보존하고 Repeat 걸음 두 개를 각각 증명한다.

```lean -keep
inductive RepeatState where
  | base (σ : State)
  | repeat (s : Stack)

inductive RepeatStep (ρ : Env) : RepeatState → RepeatState → Prop where
  | base {σ τ : State} : MStep ρ σ τ → RepeatStep ρ (.base σ) (.base τ)
  | again (s : Stack) : RepeatStep ρ (.repeat s) (.repeat s)

example : RepeatStep ρA (.repeat [D]) (.repeat [D]) ∧
    RepeatStep ρA (.repeat [D]) (.repeat [D]) :=
  ⟨.again [D], .again [D]⟩
```

`again`을 한 번 쓸 때마다 뒤에 걸음이 얼마나 이어지든 유도 하나가 완성된다. 증명의 쌍은 길이 2의 유한 접두 경로를 준다. 확장 기계가 `.repeat [D]`에서 최종 기본 상태에 결코 닿지 않아도 두 성분은 모두 성립한다.

## 전체 실행 함수가 돌려줄 수 있는 결과
%%%
tag := "repeat-and-termination"
%%%

현재 결과 타입은 최종 스택 또는 기계 오류를 돌려준다. Repeat에서는 두 결과 중 어느 쪽도 실행으로 뒷받침되지 않는다. 같은 상태로 자기 자신을 호출하는 정의는 Lean의 종료 검사를 통과하지 못한다. 이 전이에서 남은 목록이 작아지지 않으며, 측도를 새로 정해도 한 상태가 자기 자신보다 엄밀히 작아질 수 없다.

명시적인 한도를 받는 전체 실행 함수는 한도를 소진했을 때 실행이 미완료라고 보고할 수 있다. 보고에는 한도를 둔 평가가 어디까지 갔는지가 남는다. 세 걸음이 필요한 실행도 한도가 두 걸음이면 미완료이므로, 원래 기계가 결코 끝나지 않는다는 결론은 따라오지 않는다. 한 걸음 규칙에는 이런 한도가 없다.

임의의 한도를 주면 반복 실행의 유한 접두 경로 하나를 재현할 수 있다. 한도가 하나면 한 걸음 뒤 원래 상태를 보고하고, 한도가 둘이면 두 걸음 뒤에도 같은 상태를 보고한다. 두 보고가 같아도 한도를 둔 모든 평가가 끝난다는 결론은 나오지 않는다. Repeat 전이가 명령과 스택을 모두 보존한다는 불변식으로 두 상태의 일치를 설명할 수 있다.

원래 기계에서 쓴 길이 논증은 Repeat의 완료를 보장하지 않는다. 그래도 규칙을 역전해 반복하는 개별 걸음의 성질을 증명할 수 있다. 예를 들어 이런 방식으로 닿은 모든 상태는 같은 스택을 가진다. 최종 결과가 없어도 실행의 유한한 부분마다 이 성질이 성립한다.

유한 사슬을 쓰면 종료와 진행도 구분할 수 있다. 원래 기계에서 최종이 아닌 상태에는 걸음이 있으며 성공한 명령마다 코드가 짧아진다. 확장 기계의 Repeat에도 항상 걸음이 있지만 관계는 같은 명령을 영원히 남겨 둔다. 결국 최종 상태에 닿는다는 정리에는 별도의 근거가 필요하다.

# 요약
%%%
tag := "ch09-summary"
number := false
%%%

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 9.1
  * 상태에는 코드와 스택 또는 기계 오류가 담긴다.
  * `State`
*
  * 정의 9.2
  * 기계의 한 걸음을 나타내는 일곱 규칙.
  * `MStep`
*
  * 정의 9.3
  * 빈 사슬을 포함하는 유한 사슬과 이어 붙이기.
  * `MStar`, `MStar.trans`
*
  * 정의 9.4
  * 빈 코드와 실패는 최종 상태다.
  * `Final`
*
  * 보조정리 9.5
  * 최종 상태에서는 걸음이 없다.
  * `final_no_step`
*
  * 정리 9.6
  * 출발점 하나에 다음 상태가 많아야 하나 있다.
  * `MStep.deterministic`
*
  * 정리 9.7
  * 한 걸음은 명령 실행 함수의 결과와 일치한다.
  * `mstep_iff_step`
*
  * 정리 9.8
  * 성공과 실패에 닿는 사슬은 실행 함수와 일치한다.
  * `run_ok_iff`, `run_error_iff`
*
  * 따름정리 9.9
  * 같은 출발점에서 사슬을 이은 최종 상태는 같다.
  * `MStar.final_unique`
:::

:::table +header
*
  * Lean 구성 요소
  * 쓰임
  * 첫 도입
*
  * 두 상태를 가진 귀납 타입
  * 코드와 스택을 위한 생성자와 기계 오류를 위한 생성자를 둔다.
  * §9.2 (`inductive`는 0장)
*
  * 매개변수가 있는 반사·추이 폐포
  * 한 걸음과 꼬리에서 같은 환경을 사용한다.
  * §9.3
*
  * `simp_all`
  * 한 걸음 유도를 역전한 뒤 가정과 목표를 함께 단순화한다.
  * §9.4
*
  * `absurd`
  * 걸음의 증명과 걸음이 없다는 증명으로 경우를 닫는다.
  * C03-DET 풀이에서 사용, §9.4에서 설명
*
  * `List.length`와 `omega`
  * 피연산자가 두 개 있으면 스택 부족을 배제한다.
  * §9.4 (산술 전술은 §0.8, 스택 길이는 C06-DEPTH(§6.6.3))
:::

::::proofExercise "칠판 종합 연습 — AddUnderflow 전제를 s.length ≤ 2로 바꾸면 왜 결정성이 무너지는가"
기계 설계자가 `MStep.addUnderflow`의 전제를 `s.length < 2` 대신 `s.length ≤ 2`로 잘못 적었다고 하자. 환경 `ρ_A`와 빈 시작 스택 `[]`에서 `compile (opt bigE)`를 실행할 때 도달하는 기계 상태 `σ` 하나에서 *서로 다른 두 개의* `Final` 최종 상태로 갈라지는 반례를 보이고, 그 결과 10장의 어느 핵심 정리가 무너지는지 답하라.

1. 환경 `ρ_A`에서 빈 스택 `[]`로 `[.load "x", .push B, .add]`를 두 걸음 실행하면 스택 `[B, A]`의 길이가 `2`인 상태 `σ = .run [.add] [B, A]`에 도달한다.
2. `addMatrices A B = .ok S`이므로 `addOk` 규칙은 `σ`를 정상 최종 상태 `.run [] [S]`로 옮긴다. 동시에 `[B, A].length = 2 ≤ 2`이므로 잘못된 `addUnderflow` 규칙도 `σ`를 실패 최종 상태 `.fail (.stackUnderflow 2)`로 옮긴다!
3. `.run [] [S]`와 `.fail (.stackUnderflow 2)`는 둘 다 `Final`이므로 `MStep.deterministic`과 `MStar.final_unique`가 모두 깨지며, 이에 의존하는 10장의 뒤로 시뮬레이션(`backward`) 증명까지 함께 무너진다!
::::

# 더 읽을거리
%%%
tag := "ch09-further"
number := false
%%%

* Tobias Nipkow와 Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), Springer, 2014, 7–8장. 명령의 작은걸음 의미론과 컴파일러 정확성을 다룬다.
* Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl, Jannis Limperg, [_The Hitchhiker's Guide to Logical Verification_](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf), 2026 Desktop Edition, 9장. 명령형 언어의 작은걸음 의미론과 큰걸음 의미론을 다룬다.

# 연습
%%%
tag := "ch09-exercises"
number := false
%%%

연습에서는 §9.1의 최적화 코드, §9.4의 최종 상태 판정, 결정성 증명의 덧셈 경우를 사용한다. 표에 시작 파일과 확인 명령을 모았다.

:::table +header
*
  * 실습 ID
  * 시작 파일
  * 확인 명령
*
  * C09-TRACE
  * `exercises/09/C09-TRACE.lean`
  * `python3 check_exercise.py C09-TRACE MyC09Trace.lean`
*
  * C09-STUCK
  * `exercises/09/C09-STUCK.lean`
  * `python3 check_exercise.py C09-STUCK MyC09Stuck.lean`
*
  * C09-DET
  * `exercises/09/C09-DET.lean`
  * `python3 check_exercise.py C09-DET MyC09Det.lean`
:::

## C09-TRACE · 걸음 사슬 ★
%%%
tag := "C09-TRACE"
%%%

$`E`의 최적화 코드를 $`ρ_A`에서 빈 스택으로 실행한다. 한 걸음 판단 세 개를 종이에 적고 `MStar` 생성자로 `traceFolded`를 증명한다. 처음에 행렬 하나가 있던 §9.3의 추적과 비교한다.

```
cp -n exercises/09/C09-TRACE.lean MyC09Trace.lean
python3 check_exercise.py C09-TRACE MyC09Trace.lean
```

힌트: Load, Push, AddOk 순서로 쓰고 끝에는 빈 사슬을 놓는다.

[풀이 ↓](chapter-09/index.html#sol-C09-TRACE)

## C09-STUCK · 최종 상태가 아니면 걸을 수 있는가 ★
%%%
tag := "C09-STUCK"
%%%

`nonfinalSteps`를 증명한다. 최종 상태가 아니면 다음 상태가 존재한다. 특히 스택에 행렬이 없는데 전치가 남아 있으면 오류 걸음이 있다.

```
cp -n exercises/09/C09-STUCK.lean MyC09Stuck.lean
python3 check_exercise.py C09-STUCK MyC09Stuck.lean
```

힌트: 최종 상태가 아니라는 가정으로 실패와 빈 코드를 배제하고, 코드가 남은 경우에는 정리 9.7에서 두 결과를 사용한다.

[풀이 ↓](chapter-09/index.html#sol-C09-STUCK)

## C09-DET · 결정성의 덧셈 경우 ★★
%%%
tag := "C09-DET"
%%%

규칙에서 직접 `addNextUnique`를 증명한다. 코드의 첫 명령은 더하기이고 스택에는 두 피연산자 뒤에 임의의 꼬리가 있다. 왼쪽부터 넣은 덧셈이 성공한다는 등식이 주어졌을 때, 이 상태의 모든 걸음이 그 등식에 맞음을 보인다.

```
cp -n exercises/09/C09-DET.lean MyC09Det.lean
python3 check_exercise.py C09-DET MyC09Det.lean
```

힌트: 유도를 역전한다. 길이 하한으로 AddUnderflow를 없애고, 주어진 등식으로 AddOk와 AddError를 구별한다.

[풀이 ↓](chapter-09/index.html#sol-C09-DET)

# 과제
%%%
tag := "ch09-homework"
number := false
%%%

C09-RUN 과제에서는 정리 9.8의 성공 동치 중 한 방향을 증명한다. C09-SCALE 과제는 6장의 추가 명령으로 스칼라곱 줄기를 잇는다.

:::table +header
*
  * 실습 ID
  * 시작 파일
  * 확인 명령
*
  * C09-RUN
  * `exercises/09/C09-RUN.lean`
  * `python3 check_exercise.py C09-RUN MyC09Run.lean`
*
  * C09-SCALE
  * `exercises/09/C09-SCALE.lean`
  * `python3 check_exercise.py C09-SCALE MyC09Scale.lean`
:::

## C09-RUN · 성공한 실행을 사슬로 ★★★
%%%
tag := "C09-RUN"
%%%

남은 코드로 귀납해 `successfulRunSteps`를 증명한다. 전제는 실행 함수의 성공 결과이고 결론은 그 결과에 대응하는 빈 코드 상태에 닿는 사슬이다. 정리 9.7과 `run`의 정의로 이 함의를 보인다.

```
cp -n exercises/09/C09-RUN.lean MyC09Run.lean
python3 check_exercise.py C09-RUN MyC09Run.lean
```

힌트: 초기 스택을 임의로 둔다. 첫 명령이 성공하면 귀납가정에 넘길 스택이 바뀐다.

[풀이 ↓](chapter-09/index.html#sol-C09-RUN)

## C09-SCALE · 배율 명령의 한 걸음 ★★
%%%
tag := "C09-SCALE"
%%%

[C06-SCALE](chapter-06/index.html#C06-SCALE)의 확장 명령 타입을 사용한다. 상태에는 확장 명령이 담기고 기본 명령 규칙은 기존 한 걸음 유도를 다시 쓴다. 맨 앞 명령이 배율 명령일 때 정리 9.7에 해당하는 `scaleStepIff`를 증명한다. 배율 0을 빈 스택과 행렬 두 개가 있는 스택에서 각각 손으로 확인한다.

```
cp -n exercises/09/C09-SCALE.lean MyC09Scale.lean
python3 check_exercise.py C09-SCALE MyC09Scale.lean
```

힌트: `stepScale`의 빈 스택과 비어 있지 않은 스택 패턴을 쓴다. 배율이 0이어도 피연산자 하나가 필요하다.

[풀이 ↓](chapter-09/index.html#sol-C09-SCALE)

# 풀이
%%%
tag := "ch09-solutions"
number := false
%%%

각 코드 블록을 해당 시작 파일의 import와 open 줄 뒤에 놓는다.

## C09-TRACE
%%%
tag := "sol-C09-TRACE"
%%%

스택은 $`[]`, $`[A]`, $`[B,A]`, $`[S]` 순서로 바뀐다. 각 걸음에서 명령 하나가 사라진다. 시작 스택이 비었으므로 최종 상태에서 $`S` 아래에는 행렬이 없다.

```lean -keep
open Chapter04 (ρA bigE)
open Chapter05 (opt)
open Chapter06 (S)
open Chapter07 (compile)
open Chapter09 (MStar)

theorem traceFolded : MStar ρA (.run (compile (opt bigE)) []) (.run [] [S]) := by
  change MStar ρA (.run [.load "x", .push Chapter04.B, .add] []) (.run [] [S])
  exact .step (.load "x" [.push Chapter04.B, .add] [])
    (.step (.push Chapter04.B [.add] [Chapter04.A])
      (.step (.addOk rfl) (.refl (.run [] [S]))))
```

## C09-STUCK
%%%
tag := "sol-C09-STUCK"
%%%

최종이 아닌 상태에는 맨 앞 명령이 있다. 함수의 결과는 새 스택 또는 오류다. 두 결과 각각에서 존재 명제의 증인을 얻는다.

```lean -keep
open Chapter09 (State MStep Final)

theorem nonfinalSteps {ρ : Chapter02.Env} {σ : State} (h : ¬ Final σ) :
    ∃ σ', MStep ρ σ σ' := by
  cases σ with
  | fail err => exact absurd trivial h
  | run code s =>
    cases code with
    | nil => exact absurd trivial h
    | cons i rest =>
      cases hs : Chapter06.step ρ i s with
      | ok next => exact ⟨.run rest next, Chapter09.mstep_iff_step.mpr (by rw [hs])⟩
      | error err => exact ⟨.fail err, Chapter09.mstep_iff_step.mpr (by rw [hs])⟩
```

## C09-DET
%%%
tag := "sol-C09-DET"
%%%

같은 호출의 두 성공 결과에는 같은 행렬이 들어 있다. 오류는 성공 등식과 모순이다. 스택 부족 전제를 만족하려면 길이가 $`|s|+2`인 스택에 원소가 두 개 미만이어야 한다.

```lean -keep
open Chapter01 (Matrix)
open Chapter02 (Env addMatrices)
open Chapter06 (Instr Stack)
open Chapter09 (State MStep)

theorem addNextUnique {ρ : Env} {c : List Instr} {a b m : Matrix} {s : Stack}
    {σ : State} (hs : MStep ρ (.run (.add :: c) (b :: a :: s)) σ)
    (ha : addMatrices a b = .ok m) : σ = .run c (m :: s) := by
  cases hs with
  | addOk other => rw [ha] at other; cases other; rfl
  | addError other => rw [ha] at other; cases other
  | addUnderflow short =>
    simp only [List.length_cons] at short
    omega
```

## C09-RUN
%%%
tag := "sol-C09-RUN"
%%%

코드 목록이 비었으면 처음 스택을 돌려주므로 빈 사슬을 얻는다. 목록이 비어 있지 않을 때 오류는 성공 전제와 모순된다. 명령이 성공하면 결과 스택에 귀납가정을 적용하고, 명령 한 걸음을 앞에 붙인다.

```lean -keep
open Chapter02 (Env)
open Chapter06 (Instr Stack run)
open Chapter09 (MStar)

theorem successfulRunSteps (ρ : Env) (c : List Instr) (s t : Stack)
    (h : run ρ c s = .ok t) : MStar ρ (.run c s) (.run [] t) := by
  induction c generalizing s with
  | nil =>
    cases h
    exact .refl (.run [] t)
  | cons i rest ih =>
    rw [run] at h
    cases hs : Chapter06.step ρ i s with
    | ok next =>
      rw [hs] at h
      exact .step (Chapter09.mstep_iff_step.mpr (by rw [hs])) (ih next h)
    | error err =>
      rw [hs] at h
      cases h
```

## C09-SCALE
%%%
tag := "sol-C09-SCALE"
%%%

행렬이 두 개 있으면 배율 0은 첫 행렬만 모양이 같은 영행렬로 바꾼다. 빈 스택이면 스택 부족 1을 돌려준다. 첫 명령이 고정되어 있으므로 주어진 걸음을 경우 분석하면 배율 규칙만 남는다.

```lean -keep
open Chapter01 (Matrix scaleMatrix)
open Chapter02 (Env)
open Chapter06 (ScaleInstr Stack VMError stepScale)

inductive ScaleState where
  | run (code : List ScaleInstr) (stack : Stack)
  | fail (err : VMError)

inductive ScaleStep (ρ : Env) : ScaleState → ScaleState → Prop where
  | baseOk {i : Chapter06.Instr} {c : List ScaleInstr} {s t : Stack} :
      Chapter09.MStep ρ (.run [i] s) (.run [] t) →
      ScaleStep ρ (.run (.base i :: c) s) (.run c t)
  | baseError {i : Chapter06.Instr} {c : List ScaleInstr} {s : Stack} {err : VMError} :
      Chapter09.MStep ρ (.run [i] s) (.fail err) →
      ScaleStep ρ (.run (.base i :: c) s) (.fail err)
  | scale (a : Int) (c : List ScaleInstr) (m : Matrix) (s : Stack) :
      ScaleStep ρ (.run (.scale a :: c) (m :: s)) (.run c (scaleMatrix a m :: s))
  | scaleUnderflow (a : Int) (c : List ScaleInstr) :
      ScaleStep ρ (.run (.scale a :: c) []) (.fail (.stackUnderflow 1))

theorem scaleStepIff {ρ : Env} {a : Int} {c : List ScaleInstr} {s : Stack} {σ : ScaleState} :
    ScaleStep ρ (.run (.scale a :: c) s) σ ↔
      match stepScale ρ (.scale a) s with
      | .ok t => σ = .run c t
      | .error err => σ = .fail err := by
  constructor
  · intro h
    cases h <;> rfl
  · intro h
    cases s with
    | nil =>
      change σ = .fail (.stackUnderflow 1) at h
      subst σ
      exact .scaleUnderflow a c
    | cons m rest =>
      change σ = .run c (scaleMatrix a m :: rest) at h
      subst σ
      exact .scale a c m rest
```

```lean -show
end Chapter09
```
