-- English SHA-256: 6916f1725aecd313298f94b34b85955535b668f339022bc86211ad857fa10f34
-- Terminology SHA-256: 6d9a8c081a2f947d6a876c20ea5aaabf00515280ebd4391158666623a9716a0e
import VersoManual
import ToyJaxBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "0장 Lean 4 도구 상자: 정의하고 증명하기" =>
%%%
tag := "ch00"
file := "chapter-00"
number := false
%%%

:::chapterGuide
*이 장에서.* Lean으로 작은 정의를 쓰고, 그 성질을 진술하고, Lean이 검사하는 몇 줄로 그 성질을 증명한다.

*선수 지식.* 없다. 코드를 실행하는 방법이 서문에 있으므로 서문을 먼저 읽으면 도움이 된다.

*이어지는 내용.* 1장은 이 도구로 행렬과 식, 식의 값을 정의한다.
:::

*Lean 4* · [이 장의 Lean 파일](lean/Ch00.html) · [전체 Lean 소스](lean/index.html) · 모듈 `Chapter00` · 실습 6문항 (`C00-EVAL`–`C00-APPLY`)

:::keyTerms
용어 :: 기호 / Lean :: 뜻 :: 첫 등장
모양 :: $`(r, c)`, `Shape` :: 행 수와 열 수를 담는 자연수 순서쌍 `Nat × Nat` :: §0.2
명제 :: `P : Prop` :: 참·거짓이 갈리는 진술로, 그 값은 증명 항이다 :: §0.4
목표와 문맥 :: `h : P ⊢ Q` :: `⊢` 앞의 가정(문맥)과 `⊢` 뒤에 남은 증명 목표 :: §0.4
전술 :: `rfl`, `rw`, `simp`, `omega` :: `by` 뒤에서 목표를 변환하거나 닫는 증명 단계 :: §0.4–0.8
:::

뒤의 장들은 “전치 두 개를 지워도 식의 값은 바뀌지 않는다” 같은 주장을 한다. 이런 주장은 모든 식과 모든 입력에 대한 것이어서, 예를 몇 개 실행해 보면 뒷받침은 되어도 결론은 나지 않는다. 주장을 정확히 적을 언어와, 옳은 증명만 받아들이는 검사기가 필요하다. Lean 4는 그 둘을 함께 갖췄다.

:::figureDiagram "ch00-eval-vs-proof"
`#eval`로 구체 입력 하나를 계산하는 일과 `theorem` 및 전술로 모든 입력에 대한 보편 명제를 증명하는 일의 대비.
:::

:::table +header
*
  * 비교 기준
  * 단일 입력 계산 (`#eval`)
  * 보편 증명 (`theorem`)
*
  * 다루는 입력 범위
  * 명령에 직접 적은 구체적인 인자 하나
  * 양화된 타입의 가능한 모든 값(무한히 많은 모양과 리스트)
*
  * Lean의 확인 방식
  * 식을 값으로 계산해 결과를 출력한다
  * 전술이 해당 명제의 올바른 증명 항을 조립하는지 커널이 검사한다
*
  * 잡아내는 실패 유형
  * 고른 시험 사례에서 즉시 드러나는 구체적인 반례
  * 시험하지 않은 모양(`0×3`이나 임의의 리스트 꼬리)에 숨은 경계 버그
*
  * 컴파일러 검증에서의 역할
  * 정의의 동작 점검 및 결함 후보에 대한 반례 제시
  * 최적화와 컴파일 패스가 모든 프로그램에서 건전함을 보증
:::

*정의를 쓰고 그 성질을 Lean이 확인하게 하려면 무엇이 필요한가?*

이 장은 그 답을 도구 여덟 가지로 모아 한 절에 하나씩 소개한다. 예는 모두 행렬의 모양, 곧 쌍 (행 수, 열 수)와 모양의 리스트만 쓴다. 행렬 자체는 1장에서 나오므로 이 장은 Lean에만 집중한다.

```lean -show
namespace Chapter00
```

# 0.1. Lean 실행하기
%%%
tag := "ch00-running"
%%%

[서문](preface/index.html#preface-setup)에 Lean을 실행하는 세 가지 방법이 있다. 온라인 편집기, 실습 파일과 함께 쓰는 로컬 설치, GitHub Codespaces다. 이 장의 코드는 모두 실습 폴더의 `Chapter00/Core.lean` 파일에 있고 Lean 말고는 필요한 것이 없으므로 온라인 편집기에서도 실행된다.

Lean은 파일을 위에서 아래로 읽는다. 어떤 줄은 무언가를 정의하고, 어떤 줄은 정리를 진술하고 증명하며, 어떤 줄은 Lean에게 질문을 한다. 질문 `#eval`은 식의 값을 계산하라고 Lean에게 요청한다. 이 책에서는 Lean이 출력한 답을 코드 아래 상자에 보인다. 상자의 내용은 책을 빌드할 때 Lean이 낸 출력 그대로다.

```lean (name := firstEval)
#eval 2 * 3 + 1
```

```leanOutput firstEval
7
```

편집기에서는 커서를 `#eval` 줄에 두면 코드 옆의 정보 창(infoview)에 답이 나타난다. 오류 메시지도 같은 곳에, 그 오류를 낸 줄에 붙어 나타난다. Lean이 받아들이는 파일에는 오류가 없다. 이 장의 나머지는 Lean이 받아들이는 파일을 쓰는 법이다.

# 0.2. 값, 타입, 함수
%%%
tag := "ch00-values"
%%%

Lean의 모든 값에는 타입이 있고, Lean은 부분들의 타입이 서로 맞지 않는 식을 거부한다. `#check`는 식을 계산하지 않고 그 타입을 보여 준다. 자연수 0, 1, 2, …의 타입은 `Nat`이다. 자연수 두 개의 쌍은 타입이 `Nat × Nat`이고, “`Nat` 곱하기 `Nat`”이라고 읽는다.

```lean (name := pairCheck)
#check (2, 3)
```

```leanOutput pairCheck
(2, 3) : Nat × Nat
```

$`r`행 $`c`열 행렬의 모양은 쌍 $`(r, c)`다. 1장의 행렬 $`A`는 2행 3열이므로 모양이 $`(2, 3)`이다. 이 타입에 이름을 따로 붙인다. `abbrev`는 이미 있는 타입에 새 이름을 붙이고, Lean은 두 이름을 같은 것으로 다룬다.

```lean
abbrev Shape := Nat × Nat
```

행렬을 전치하면 행과 열이 바뀌므로 모양의 두 수도 자리를 바꾼다. 이 맞바꾸기를 함수로 정의한다. `def`는 값에 이름을 붙인다. 여기서 값은 `Shape` 타입의 인자 `s` 하나를 받는 함수이고, 결과의 타입도 `Shape`이다. 쌍의 성분은 `.1`과 `.2`로 읽으므로 `(s.2, s.1)`은 성분의 자리를 바꾼 쌍이다. 두 번째 함수는 주어진 모양의 행렬이 가진 원소의 수를 센다.

*정의 0.1 (모양, 맞바꾸기, 원소 수).* 모양은 자연수의 쌍 $`(r, c)`다. 모양 $`(r, c)`를 맞바꾸면 $`(c, r)`이 되고, 모양이 $`(r, c)`인 행렬에는 원소가 $`r·c`개 있다.

```lean
def swapShape (s : Shape) : Shape := (s.2, s.1)
```

```lean
def entries (s : Shape) : Nat := s.1 * s.2
```

함수는 인자를 그 뒤에 한 칸 띄어 써서 적용하고, 인자를 괄호로 감싸지 않는다. `swapShape (2, 3)`은 `swapShape`를 쌍 `(2, 3)`에 적용한다. 여기서 괄호는 적용이 아니라 쌍에 속한다. Lean은 정의 안의 인자를 바꿔 넣어 각 결과를 계산한다.

```lean (name := swapEval)
#eval swapShape (2, 3)
#eval entries (2, 3)
#check swapShape
```

```leanOutput swapEval
(3, 2)
```

```leanOutput swapEval
6
```

```leanOutput swapEval
Chapter00.swapShape (s : Shape) : Shape
```

세 번째 답은 `swapShape` 자신의 타입이다. 모양 `s`를 받아 모양을 돌려주는 함수라는 뜻이다. 앞에 붙은 `Chapter00.`은 이 장의 이름공간이다. 장마다 자기 이름공간에 정의를 넣으므로, 두 장이 같은 이름을 서로 다른 것에 쓸 수 있다.

# 0.3. 구조체와 귀납 타입
%%%
tag := "ch00-types"
%%%

쌍의 두 성분에는 이름이 없다. 성분마다 뜻이 다르면 구조체가 더 분명하다. 아래 구조체 `Input`은 프로그램의 입력 하나를 나타낸다. 문자열인 이름과 모양을 가진다. `deriving Repr` 줄은 새 타입의 값을 출력하는 방법을 Lean이 만들게 해서 `#eval`이 그 값을 보일 수 있게 한다.

```lean
structure Input where
  name : String
  shape : Shape
deriving Repr
```

구조체의 값은 꺾쇠괄호 안에 필드를 차례로 적어 쓴다. 이 형태를 익명 생성자라고 한다. 이름이 `"x"`이고 모양이 `(2, 3)`인 입력은 다음 값이며, 필드는 `inputX.shape`처럼 점으로 읽는다.

```lean
def inputX : Input := ⟨"x", (2, 3)⟩
```

```lean (name := inputEval)
#eval inputX
#eval inputX.shape
```

```leanOutput inputEval
{ name := "x", shape := (2, 3) }
```

```leanOutput inputEval
(2, 3)
```

구조체는 모든 필드를 한꺼번에 가진다. 귀납 타입은 반대로 여러 갈래를 내놓고, 값은 그중 정확히 하나다. 갈래 하나하나를 생성자라고 한다. 모양은 행이 열보다 적으면 가로로 길고, 많으면 세로로 길며, 그 밖에는 정사각형이다. 그래서 모양의 방향에는 생성자가 셋 있다.

```lean
inductive Orientation where
  | wide
  | tall
  | square
deriving Repr
```

함수 `orientation`은 어느 생성자에 해당하는지 정한다. `if … then … else`는 조건에 따라 두 결과 중 하나를 고르고, `if`를 한 번 더 겹치면 세 번째 경우가 생긴다. 결과의 타입이 `Orientation`임을 알고 있으므로 `.wide`는 `Orientation.wide`를 줄여 쓴 것이다.

```lean
def orientation (s : Shape) : Orientation :=
  if s.1 < s.2 then .wide
  else if s.2 < s.1 then .tall
  else .square
```

```lean (name := orientationEval)
#eval orientation (2, 3)
#eval orientation (swapShape (2, 3))
```

```leanOutput orientationEval
Chapter00.Orientation.wide
```

```leanOutput orientationEval
Chapter00.Orientation.tall
```

리스트도 귀납 타입이다. 모양의 리스트는 빈 리스트 `[]`이거나, 더 짧은 리스트 `rest` 앞에 첫 모양 `s`를 둔 `s :: rest`다. `[(2, 3), (3, 1)]`은 `(2, 3) :: (3, 1) :: []`를 줄여 쓴 것이다. 그래서 리스트에 대한 함수는 패턴 매칭으로 정의할 수 있다. 생성자마다 한 줄을 쓰고, `s :: rest`의 줄에서는 `rest`에 대해 함수를 다시 부를 수 있다. 함수 `entryCounts`는 리스트의 각 모양을 그 원소 수로 바꾼다.

```lean
def entryCounts : List Shape → List Nat
  | [] => []
  | s :: rest => entries s :: entryCounts rest
```

```lean (name := countsEval)
#eval entryCounts [(2, 3), (3, 1)]
```

```leanOutput countsEval
[6, 3]
```

재귀 호출은 `s :: rest`보다 짧은 `rest`에 대해 일어나므로 모든 호출이 끝난다. Lean은 이것을 스스로 검사하고, 호출이 끝난다는 것을 보일 수 없는 재귀 정의는 거부한다. 여기처럼 인자의 일부에 대해 부르는 것이 가장 단순한 경우이고, 따로 도움을 주지 않아도 받아들여진다.

리스트의 모든 원소에 함수를 적용하는 일은 흔해서 라이브러리가 제공한다. `l.map entries`는 `entryCounts l`이 만드는 리스트와 같다. `List.sum`은 리스트의 수를 모두 더한다. 이 두 라이브러리 함수로 모양 리스트의 전체 원소 수를 한 줄로 정의한다.

*정의 0.3 (전체 원소 수).* 모양 리스트의 전체 원소 수는 리스트에 있는 모양들의 원소 수를 모두 더한 값이다.

```lean
def totalEntries (l : List Shape) : Nat := (l.map entries).sum
```

```lean (name := totalEval)
#eval totalEntries [(2, 3), (3, 1)]
```

```leanOutput totalEval
9
```

# 0.4. 명제와 증명
%%%
tag := "ch00-propositions"
%%%

`#eval`은 값 하나를 확인한다. 정리는 모든 값에 대해 한꺼번에 말하고, Lean은 증명이 함께 있을 때만 정리를 받아들인다. 증명할 수 있는 진술을 명제라고 한다. `swapShape (2, 3) = (3, 2)`도 명제이고 `∀ s : Shape, swapShape (swapShape s) = s`도 명제다. 명제는 그 자체로 타입이고 그 증명은 그 타입의 값이다. 그러니 정리는 값이 증명인 정의다.

명령 `theorem`은 명제에 이름을 붙이고 그것을 증명한다. 명제는 쌍점 뒤에, 증명은 `:=` 뒤에 온다. 낱말 `by`는 전술을 차례로 적는 증명을 시작한다. 전술은 증명의 한 걸음이다. 전술은 남은 증명 과제를 바꾸고, 남은 것이 없으면 증명이 끝난다. 전술 `rfl`은 양변이 같은 값으로 계산되는 등식을 증명한다.

```lean
theorem swap_23 : swapShape (2, 3) = (3, 2) := by
  rfl
```

증명의 어느 지점에서 아직 증명해야 하는 것을 목표라고 한다. 커서를 `by` 뒤에 두면 정보 창이 `swap_23`의 목표를 `⊢ swapShape (2, 3) = (3, 2)`로 보인다. 기호 `⊢`는 위에 적힌 가정할 수 있는 것과 증명해야 하는 것을 가른다. 여기에는 가정이 없다. 양변이 모두 `(3, 2)`로 계산되므로 `rfl`이 목표를 닫는다.

두 번 맞바꾸면 처음 모양으로 돌아온다. 이제 진술은 모든 모양 `s`에 대한 것이고, `s`를 정리의 인자로 적는다. 증명 안에서 `s`는 정해져 있지만 알려지지 않은 모양 하나다.

*정리 0.2 (두 번 맞바꾸기).* 모든 모양 $`s`에 대해, $`s`를 두 번 맞바꾸면 $`s`가 된다.

*종이 위의 증명.* $`s=(r, c)`라고 쓰자. 한 번 맞바꾸면 $`(c, r)`이 되고, 다시 맞바꾸면 $`(r, c)`가 된다.

```lean
theorem swapShape_swapShape (s : Shape) : swapShape (swapShape s) = s := by
  cases s
  rfl
```

종이 위의 증명은 $`s`를 두 수의 쌍으로 쓰는 데서 시작한다. 전술 `cases s`가 같은 걸음을 밟는다. `s`는 쌍이므로 두 성분으로만 만들 수 있고, `cases`는 `s`를 새 이름 두 개의 쌍으로 바꾼다. 표는 이 걸음 전후의 목표를 보인다.

:::table +header
*
  * 증명의 지점
  * 가정
  * 목표
*
  * `by` 뒤
  * `s : Shape`
  * `swapShape (swapShape s) = s`
*
  * `cases s` 뒤
  * `fst snd : Nat`
  * `swapShape (swapShape (fst, snd)) = (fst, snd)`
:::

`cases s` 뒤에는 좌변이 우변인 `(fst, snd)`로 계산되고, `rfl`이 목표를 닫는다. Lean은 쌍을 자기 두 성분으로 다시 만든 쌍과 같다고 보므로 `cases s` 없이 `rfl`만 써도 받아들인다. 그래도 `cases s`를 남겨 두는 것은 1장에서 같은 걸음이 필요하기 때문이다. 1장에서 뜯어 보는 값은 행렬이다.

# 0.5. 등식으로 고쳐 쓰기
%%%
tag := "ch00-rewriting"
%%%

증명한 등식은 다른 증명에 쓸 수 있다. 전술 `rw [h]`는 좌변이 $`a`이고 우변이 $`b`인 등식 `h`를 받아, 목표에 나오는 $`a`를 모두 $`b`로 바꾼다. 고쳐 쓴 뒤에는 `rw`가 스스로 `rfl`을 시도하므로, 양변이 똑같아진 목표는 바로 닫힌다.

다음 정리는 정리 0.2를 `entries` 안에서 쓴다. `swapShape_swapShape`로 고쳐 쓰면 좌변 `entries (swapShape (swapShape s))`가 `entries s`가 되고, 목표 `entries s = entries s`는 `rw`가 시도하는 `rfl`로 닫힌다.

```lean
theorem entries_swap_twice (s : Shape) :
    entries (swapShape (swapShape s)) = entries s := by
  rw [swapShape_swapShape]
```

`rw`는 정의로도 고쳐 쓸 수 있다. `rw [entries]`는 `entries s`를 `s.1 * s.2`로 바꾼다. 라이브러리의 정리도 등식이다. `Nat.mul_comm`은 모든 자연수 $`a`, $`b`에 대해 $`a·b=b·a`라고 말한다. 정의나 `Nat.mul_comm`처럼 변수가 있는 등식은 변수를 한 번에 한 가지로만 정해 쓴다. `rw`는 목표에서 처음 일치하는 곳에서 변수를 정하고, 그 선택과 같은 곳만 바꾼다. 모양을 맞바꿔도 원소 수는 그대로다. 양변에서 `entries`를 펼치고 좌변의 두 인수를 바꿔 이것을 증명한다. 목표 `entries (swapShape s) = entries s`에서 목록의 첫 `entries`는 `entries (swapShape s)`를, 두 번째는 `entries s`를 펼친다.

```lean
theorem entries_swap (s : Shape) : entries (swapShape s) = entries s := by
  rw [entries, entries, Nat.mul_comm]
  rfl
```

증명에 두 번째 줄이 필요한 이유가 `rw`의 한계를 보여 준다. 세 번 고쳐 쓴 뒤 목표는 다음과 같다.

```
(swapShape s).snd * (swapShape s).fst = s.fst * s.snd
```

`(swapShape s).snd`는 `s.fst`로, `(swapShape s).fst`는 `s.snd`로 계산되므로 양변은 같다. 하지만 적힌 모양이 같지는 않다. `rw`가 마지막에 시도하는 `rfl`은 약칭만 펼쳤을 때 양변이 같아야 받아들이고, `swapShape` 같은 정의는 펼치지 않는다. 따로 한 줄을 차지한 전술 `rfl`은 정의를 펼치고 계산하므로 목표를 닫는다.

두 가지를 더 알아 두면 `rw`의 동작을 예측할 수 있다. 첫째, `rw`는 왼쪽에서 오른쪽으로 고쳐 쓴다. `rw [← h]`는 오른쪽에서 왼쪽으로 고쳐 쓴다. 둘째, `rw`는 등식의 좌변을 목표에서 적힌 그대로 찾아야 한다. 목표에는 `swapShape (swapShape s)`가 있는데 등식이 `entries`로 시작하면 고쳐 쓸 곳이 없고, Lean은 패턴을 찾지 못했다고 알린다.

# 0.6. 뒤로 증명하기와 앞으로 증명하기
%%%
tag := "ch00-backward-forward"
%%%

증명은 목표에서 뒤로 거슬러 갈 수도 있고 가정에서 앞으로 나아갈 수도 있다. 뒤로 갈 때는 어떤 정리가 목표를 주는지, 그 정리에 아직 무엇이 필요한지를 묻는다. 앞으로 갈 때는 가정에서 새 사실을 끌어내다가 그중 하나가 목표가 되면 멈춘다.

명제 사이의 화살표 `→`는 “이면”을 뜻한다. $`P→Q`의 증명은 $`P`의 증명을 $`Q`의 증명으로 바꾸는 함수다. 전술 `intro h`는 그런 가정을 `h`라는 이름으로 문맥에 넣고, 목표는 $`Q`가 된다. 전술 `exact e`는 목표와 정확히 같은 명제의 증명 `e`로 목표를 닫는다. 전술 `apply t`는 결론이 목표와 맞는 정리 `t`를 쓰고, `t`의 가정들을 새 목표로 남긴다.

라이브러리 정리 `Nat.mul_pos`는 양수 두 개의 곱이 양수라고 말한다. `0 < m`과 `0 < n`에서 `0 < m * n`을 낸다. 그러므로 행과 열이 하나 이상인 모양에는 원소가 하나 이상 있다. 이것을 뒤로 증명한다.

```lean
theorem entries_pos {s : Shape} : 0 < s.1 → 0 < s.2 → 0 < entries s := by
  intro h₁ h₂
  apply Nat.mul_pos
  exact h₁
  exact h₂
```

`s : Shape`를 감싼 중괄호는 `s`를 암묵 인자로 만든다. 정리를 쓰는 쪽은 `s`를 적지 않고, Lean이 다른 인자에서 `s`를 찾아낸다. 목표는 다음처럼 바뀐다.

:::table +header
*
  * 걸음 뒤
  * 가정
  * 목표
*
  * `intro h₁ h₂`
  * `h₁ : 0 < s.fst`, `h₂ : 0 < s.snd`
  * `0 < entries s`
*
  * `apply Nat.mul_pos`
  * 그대로
  * `0 < s.fst`와 `0 < s.snd`
*
  * `exact h₁`, `exact h₂`
  * 그대로
  * 없음
:::

목표 `0 < entries s`에는 곱이 보이지 않지만 `apply Nat.mul_pos`는 이 목표를 받아들인다. 목표를 `Nat.mul_pos`의 결론과 맞춰 볼 때 Lean이 `entries s`를 `s.1 * s.2`로 펼치기 때문이다. 이 정리에는 가정이 둘 있으므로 목표가 둘 남고, `exact`가 각 목표를 그것과 똑같은 가정으로 닫는다.

앞으로 가는 증명은 `have`를 쓴다. `have h : P := e` 줄은 명제 `P`를 `e`로 증명하고 `h`라는 이름으로 문맥에 더한다. 다음 증명은 방금 증명한 정리에서 `entries s`가 양수라는 사실을 먼저 끌어내고, `entries_swap`으로 목표를 그 사실로 바꾼다.

```lean
theorem entries_swap_pos {s : Shape} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    0 < entries (swapShape s) := by
  have h : 0 < entries s := entries_pos h₁ h₂
  rw [entries_swap]
  exact h
```

식 `entries_pos h₁ h₂`는 정리를 함수처럼 쓴다. `entries_pos`는 `0 < s.1`과 `0 < s.2`의 증명을 `0 < entries s`의 증명으로 바꾸며, 여기서는 두 증명을 화살표 순서대로 인자로 준다.

# 0.7. 논리 연결사
%%%
tag := "ch00-connectives"
%%%

명제는 연결사 다섯 개로 묶는다. “그리고” `∧`, “또는” `∨`, “어떤 …가 있다” `∃`, “아니다” `¬`, “필요충분” `↔`이다. 연결사마다 그것을 증명하는 방법과, 가정으로 있을 때 쓰는 방법이 있다. 표에 정리했고, 아래 예는 표의 각 행을 한 번씩 쓴다.

:::table +header
*
  * 연결사
  * 증명하려면
  * 가정 `h`를 쓰려면
*
  * `P ∧ Q`
  * `constructor` 뒤에 `P`와 `Q`를 증명
  * `obtain ⟨hp, hq⟩ := h`
*
  * `P ∨ Q`
  * `exact Or.inl hp` 또는 `exact Or.inr hq`
  * `cases h with`, 각 쪽마다 경우 하나
*
  * `∃ x, P x`
  * 증인 `w`와 함께 `exact ⟨w, hw⟩`
  * `obtain ⟨x, hx⟩ := h`
*
  * `¬ P`
  * `intro hp` 뒤에 `False`를 증명
  * `P`의 증명에 `h`를 적용
*
  * `P ↔ Q`
  * `constructor` 뒤에 `P → Q`와 `Q → P`를 증명
  * `h.mp`와 `h.mpr`
:::

모양에 대한 명제를 하나 마련하기 위해, 행과 열의 수가 같은 모양을 정사각형이라고 부르자. `IsSquare`는 값이 수가 아니라 명제인 정의다.

```lean
def IsSquare (s : Shape) : Prop := s.1 = s.2
```

`constructor`는 목표 `P ∧ Q`를 두 목표 `P`와 `Q`로 나눈다. 점 `·`은 각 목표의 증명을 표시한다. 존재 명제는 증인과 함께, 그 증인이 성질을 가진다는 증명을 내서 증명한다. 익명 생성자 `⟨(2, 3), rfl, by decide⟩`는 증인 `(2, 3)`과 연언의 두 부분의 증명을 준다. 전술 `decide`는 `2 < 3`처럼 특정한 수에 대한 진술을 계산으로 판정한다.

```lean
theorem facts_23 : swapShape (2, 3) = (3, 2) ∧ entries (2, 3) = 6 := by
  constructor
  · rfl
  · rfl
```

```lean
theorem six_entries : ∃ s : Shape, entries s = 6 ∧ s.1 < s.2 := by
  exact ⟨(2, 3), rfl, by decide⟩
```

존재 명제가 가정이면 `obtain`이 그 증인과 증인에 대한 증명에 이름을 붙인다. 다음 정리는 어떤 모양의 원소 수라면 다른 모양, 곧 맞바꾼 모양의 원소 수이기도 하다고 말한다.

```lean
theorem swapped_entries {n : Nat} (h : ∃ s : Shape, entries s = n) :
    ∃ t : Shape, entries t = n := by
  obtain ⟨s, hs⟩ := h
  exact ⟨swapShape s, by rw [entries_swap]; exact hs⟩
```

가정의 “또는”(`∨`)은 경우를 나눠 쓴다. 어느 쪽이 성립하든 두 상황 모두에서 목표를 보여야 한다. `cases h with`는 두 경우에 생성자 이름 `inl`(왼쪽이 성립)과 `inr`(오른쪽이 성립)을 붙인다. 행이나 열이 없는 모양에는 원소가 없다.

```lean
theorem entries_zero {s : Shape} (h : s.1 = 0 ∨ s.2 = 0) : entries s = 0 := by
  cases h with
  | inl h₁ => rw [entries, h₁, Nat.zero_mul]
  | inr h₂ => rw [entries, h₂, Nat.mul_zero]
```

부정 `¬ P`는 `P → False`, 곧 `P`를 가정하면 모순에 이른다는 뜻이다. 모양 `(2, 3)`이 정사각형이 아님을 보이려고 `h : IsSquare (2, 3)`을 가정하면, 이것은 `2 = 3`을 말한다. `cases h`는 이 등식이 어떻게 만들어졌을 수 있는지 살핀다. 서로 다른 두 수 사이의 등식은 아예 만들 수 없으므로 남는 경우가 없고 목표가 닫힌다.

```lean
theorem not_square_23 : ¬ IsSquare (2, 3) := by
  intro h
  cases h
```

마지막으로 `↔`는 함의 두 개로 증명한다. 모양을 맞바꾸면 `IsSquare`가 말하는 등식의 양변이 자리를 바꾸므로, 각 방향은 등식의 대칭 `h.symm`이다.

```lean
theorem isSquare_swap (s : Shape) : IsSquare (swapShape s) ↔ IsSquare s := by
  constructor
  · intro h
    exact h.symm
  · intro h
    exact h.symm
```

# 0.8. 자동화: simp, omega, decide
%%%
tag := "ch00-automation"
%%%

지금까지의 전술은 한 번에 작은 걸음 하나씩 간다. 다음 세 전술은 여러 걸음을 한꺼번에 간다. `simp`는 라이브러리 등식의 큰 모음인 simp 집합과, 대괄호 안에 적은 등식으로 목표를 거듭 고쳐 쓴다. `omega`는 자연수와 정수에 대한 선형 산술로 이루어진 목표를 증명한다. 합, 정해진 수와의 곱, `<`, `≤`, `=`와 연결사가 여기에 든다. `decide`는 유한한 계산으로 답을 정할 수 있는 진술의 참거짓을 계산한다.

두 리스트를 이어 붙인 리스트의 전체 원소 수는 두 리스트의 전체 원소 수의 합이다. 종이 위에서는 리스트에 대한 두 사실이다. $`l_1 \mathbin{++} l_2`에 함수를 적용한 결과는 $`l_1`에 적용한 결과 뒤에 $`l_2`에 적용한 결과를 이은 것이고, 이어 붙인 리스트의 합은 각 합의 합이다.

:::annotatedFormula
$`l_1,\, l_2 : \mathrm{List}\ \mathrm{Shape} \;\vdash\; \mathrm{totalEntries}\ (l_1 \mathbin{+\!+} l_2) \;=\; \mathrm{totalEntries}\ l_1 + \mathrm{totalEntries}\ l_2`

*문맥 (`l₁ l₂ : List Shape`)*: `⊢` 앞에 놓인 임의의 모양 리스트들이므로 `#eval`이나 `decide`의 유한 계산으로는 모든 쌍을 시험할 수 없다.

*좌변 (`totalEntries (l₁ ++ l₂)`)*: 펼치면 `((l₁ ++ l₂).map entries).sum`이 되며, 미지의 `l₁` 첫머리에 패턴 매칭이 걸려 `rfl`만으로는 줄어들지 않는다.

*등식 연결 (`List.map_append`, `List.sum_append`)*: 라이브러리 정리들이 `++` 너머로 `map`과 `sum`을 분배해 우변과 일치시킨다.
:::

*증명 전략.* `totalEntries`를 펼쳐서 목표를 `l₁ ++ l₂` 위의 `List.map`과 `List.sum`에 관한 등식으로 바꾼다. `++`는 왼쪽 인자 `l₁`에 대한 패턴 매칭으로 정의되어 있으므로 `l₁`이 변수일 때는 정의 계산(`rfl`)만으로 줄어들지 않는다(`[] ++ l = l`은 즉시 계산되지만 `l ++ [] = l`은 `rfl`로 닫히지 않는 것과 같은 이유다!). 전술 `simp`(또는 `simp only`)로 `List.map_append`와 `List.sum_append`를 적용하면 두 연산이 이어 붙이기에 대해 한 번에 분배되어 목표가 닫힌다.

*정리 0.4 (이어 붙인 리스트의 원소 수).* 모든 모양 리스트 $`l_1`, $`l_2`에 대해, $`l_1 \mathbin{++} l_2`의 전체 원소 수는 $`l_1`의 전체 원소 수와 $`l_2`의 전체 원소 수의 합이다.

```lean
theorem totalEntries_append (l₁ l₂ : List Shape) :
    totalEntries (l₁ ++ l₂) = totalEntries l₁ + totalEntries l₂ := by
  simp [totalEntries]
```

`simp [totalEntries]`는 정의를 펼친 뒤 simp 집합에서 두 사실을 찾는다. 같은 증명에서 두 사실의 이름을 적을 수도 있다. `simp only [...]`는 적은 등식만 쓴다. 라이브러리는 두 사실을 `List.map_append`와 `List.sum_append`라고 부른다.

```lean
example (l₁ l₂ : List Shape) :
    totalEntries (l₁ ++ l₂) = totalEntries l₁ + totalEntries l₂ := by
  simp only [totalEntries, List.map_append, List.sum_append]
```

`example`은 명제에 이름을 붙이지 않고 진술하고 증명한다. 보여 주기 위한 증명에 알맞다. 두 증명은 같은 진술을 다른 방법으로 증명한다. 첫 증명은 더 짧지만, 하는 일이 simp 집합에 달려 있고 simp 집합은 라이브러리가 바뀌면 바뀔 수 있다. 두 번째 증명은 쓰는 등식을 정확히 밝히므로 그 등식들이 있는 한 계속 통한다. 뒤의 장은 읽으라고 보이는 증명에서 `simp only`를 더 즐겨 쓴다.

`omega`는 정의를 펼친 뒤에 쓴다. `simp only [entries]`가 `entries (2, n)`을 `2 * n`으로 바꾸면 `omega`가 `2 * n = n + n`을 증명한다. 가정을 조합할 수도 있다. `s.1 ≤ 2`와 `s.2 ≤ 3`에서 `s.1 + s.2 ≤ 5`를 결론짓는다. `s.1 * s.2`처럼 알려지지 않은 두 수의 곱에 대한 사실은 선형이 아니므로 증명하지 못한다.

```lean
example (n : Nat) : entries (2, n) = n + n := by
  simp only [entries]
  omega
```

```lean
example (s : Shape) (h₁ : s.1 ≤ 2) (h₂ : s.2 ≤ 3) : s.1 + s.2 ≤ 5 := by
  omega
```

`decide`는 Lean이 진술의 판정 절차, 곧 참이나 거짓을 답하는 계산을 찾고 그 계산이 참을 답할 때 진술을 증명한다. 자연수 사이의 등식에는 판정 절차가 있으므로 `decide`는 `totalEntries [(2, 3), (3, 1)] = 9`의 양변을 계산하고 둘이 같은지 확인한다. 모든 `Bool`처럼 유한한 타입의 모든 값에 대한 진술에도 판정 절차가 있을 수 있다. 모든 모양에 대한 진술에는 모양이 무한히 많아서 Lean이 스스로 판정 절차를 찾지 못하고, `decide`는 실패한다.

```lean
example : totalEntries [(2, 3), (3, 1)] = 9 := by
  decide
```

이 세 전술이 있어도 앞의 전술은 여전히 필요하다. 자동 전술이 실패하면 그 메시지는 이유를 거의 말해 주지 않는다. 그럴 때는 `rw`, `apply`, `cases`로 한 걸음을 손으로 밟고 남은 목표를 들여다보는 것이 나아가는 길이다.

```lean -show
end Chapter00
```

# 요약
%%%
tag := "ch00-summary"
%%%

이 장의 번호 붙은 정의와 정리:

:::table +header
*
  * 번호
  * 진술
  * Lean 이름
*
  * 정의 0.1
  * 모양, 모양 맞바꾸기, 원소 수
  * `Shape`, `swapShape`, `entries`
*
  * 정리 0.2
  * 두 번 맞바꾸면 처음 모양이 된다.
  * `swapShape_swapShape`
*
  * 정의 0.3
  * 모양 리스트의 전체 원소 수
  * `totalEntries`
*
  * 정리 0.4
  * 이어 붙인 리스트의 전체 원소 수는 각 전체 원소 수의 합이다.
  * `totalEntries_append`
:::

이 장에서 새로 소개한 Lean 구성 요소를 절 순서대로 적는다.

:::table +header
*
  * 구성 요소
  * 하는 일
*
  * `def`, `#eval`, `#check`
  * 값에 이름을 붙인다. 값을 계산한다. 타입을 보인다.
*
  * `structure`, 익명 생성자 `⟨…⟩`
  * 이름 붙은 필드를 묶는다. 구조체의 값을 쓴다.
*
  * `inductive`, 패턴 매칭
  * 갈래(생성자)를 선언한다. 생성자마다 한 줄씩 함수를 정의한다.
*
  * `theorem`, `by`, `rfl`
  * 명제를 진술하고 증명한다. 양변이 같은 값으로 계산되는 등식을 닫는다.
*
  * `rw`
  * 목표에서 등식의 좌변을 우변으로 바꾼다.
*
  * `intro`, `apply`, `exact`, `have`
  * 가정한다. 목표를 정리의 가정으로 줄인다. 목표를 닫는다. 증명한 사실을 더한다.
*
  * `constructor`, `obtain`, `cases`
  * `∧`와 `↔`를 증명한다. `∧`와 `∃`를 뜯어 본다. `∨`와 다른 귀납 타입의 값을 경우로 나눈다.
*
  * `simp`, `simp only`, `omega`, `decide`
  * 많은 등식이나 적은 몇 개의 등식으로 고쳐 쓴다. 선형 산술을 증명한다. Lean이 판정할 수 있는 진술의 참거짓을 계산한다.
:::

::::proofExercise "칠판 종합 연습 — 왜 rfl 전술이 [] ++ l은 닫고 l ++ []에서는 막히는가"
미지의 모양 리스트 `l : List Shape`에 대해, 왜 `totalEntries ([] ++ l) = totalEntries l`은 전술 `rfl`만으로 닫히지만 `totalEntries (l ++ []) = totalEntries l`은 `rfl`이 거부하고 `rw [List.append_nil]`이나 `simp`를 필요로 하는지 종이 위에서 설명하라.

1. 리스트 이어 붙이기 `a ++ b`는 *첫째* 인자 `a`에 대한 패턴 매칭으로 정의되어 있으므로, `[] ++ b`는 `b`가 미지의 변수 `l`이어도 즉시 `b`로 계산된다.
2. 따라서 `totalEntries ([] ++ l)`은 정의만으로 `totalEntries l`이 되어 `rfl`이 양변을 같은 항으로 본다.
3. 반면 `l ++ []`에서는 패턴 매칭 자리에 변수 `l`이 놓여 있어, 귀납으로 증명된 라이브러리 정리 `List.append_nil : l ++ [] = l` 없이는 `[]` 갈래와 `head :: tail` 갈래 중 어느 쪽인지 계산할 수 없다. 10장의 뒤로 시뮬레이션 증명에서도 `compile e ++ []`를 `compile e`로 맞출 때 똑같은 구분을 다시 만난다!
::::

# 더 읽을거리
%%%
tag := "ch00-further"
%%%

* David Thrane Christiansen, [_Functional Programming in Lean_](https://lean-lang.org/functional_programming_in_lean/). 구조체, 귀납 타입, 패턴 매칭을 자세히 다룬다.
* Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich, [_Theorem Proving in Lean 4_](https://lean-lang.org/theorem_proving_in_lean4/), 명제와 증명, 한정 기호, 전술을 다루는 장.

# 연습
%%%
tag := "ch00-exercises"
number := false
%%%

각 문제의 Lean 부분은 시작 파일의 `sorry`를 채우는 일이다. 시작 파일을 새 이름으로 복사해 복사본을 고치고 확인 명령을 실행한다. 고치지 않은 시작 파일은 `sorry` 때문에 실패하고, 답이 맞으면 PASS로 끝나는 줄이 출력된다. 아래 두 줄은 실습 폴더로 들어가 한 번 빌드한다. 그다음 문제마다 복사 줄과 확인 줄이 따로 있다.

```
cd pilot
lake build
```

`cp -n`은 이미 있는 파일을 덮어쓰지 않는다. PowerShell에서는 복사 줄을 `Copy-Item 원본 사본`으로 바꾸고 새 파일 이름을 쓴다.

## C00-EVAL · 출력 예측하기 ★
%%%
tag := "C00-EVAL"
%%%

Lean이 계산하기 전에 세 값을 종이에서 계산한다. `swapShape (entries (2, 3), 4)`의 값, `totalEntries [(2, 3), swapShape (2, 3), (1, 1)]`의 값, `entryCounts [(3, 1), (0, 5)]`의 값이다. 이 값을 `eval₁`, `eval₂`, `eval₃`에 적고, Lean의 값이 적은 값과 같다는 세 정리 `eval₁_check`, `eval₂_check`, `eval₃_check`를 증명한다.

```
cp -n exercises/00/C00-EVAL.lean MyC00Eval.lean
python3 check_exercise.py C00-EVAL MyC00Eval.lean
```

힌트: 가장 안쪽의 적용부터 계산하고, 행이 없는 모양에는 원소가 없다는 것을 기억한다.

[풀이 ↓](chapter-00/index.html#sol-C00-EVAL)

## C00-RFL · rfl은 어느 등식을 닫는가 ★
%%%
tag := "C00-RFL"
%%%

시작 파일에는 등식 네 개가 있다. (a) `swapShape (swapShape (2, 3)) = (2, 3)`, (b) `totalEntries ([] ++ l) = totalEntries l`, (c) `totalEntries (l ++ []) = totalEntries l`, (d) `entries (swapShape s) = entries s`이다. 각 등식을 `rfl`만으로 닫을 수 있는지 종이에서 판단하고, 네 답을 차례로 리스트 `closesByRfl`에 적는다. 그다음 네 등식을 모두 증명한다. `rfl`이 통하면 `rfl`을, 통하지 않으면 이 장의 도구를 쓴다.

```
cp -n exercises/00/C00-RFL.lean MyC00Rfl.lean
python3 check_exercise.py C00-RFL MyC00Rfl.lean
```

힌트: 라이브러리는 `l₁ ++ l₂`를 `l₁`에 대한 패턴 매칭으로 정의하므로, (b)와 (c) 중 하나만 `l`을 몰라도 계산된다.

[풀이 ↓](chapter-00/index.html#sol-C00-RFL)

## C00-LOGIC · 그리고와 존재 ★★
%%%
tag := "C00-LOGIC"
%%%

명제 세 개를 증명한다. `logic₁`은 모양 `(2, 3)`에 대한 연언이고, `logic₂`는 원소가 아홉 개인 정사각형 모양이 있다는 명제이며, `logic₃`는 정사각형 모양을 맞바꿔 얻은 모양은 정사각형이라는 명제다.

```
cp -n exercises/00/C00-LOGIC.lean MyC00Logic.lean
python3 check_exercise.py C00-LOGIC MyC00Logic.lean
```

힌트: `logic₃`에서는 `obtain`으로 가정을 뜯고, `s`에 대한 등식으로 목표를 고쳐 쓴 뒤 `isSquare_swap`을 쓴다.

[풀이 ↓](chapter-00/index.html#sol-C00-LOGIC)

## C00-OMEGA · omega로 세기 ★
%%%
tag := "C00-OMEGA"
%%%

세 명제를 증명한다. `omega₁`은 열이 둘이고 행이 $`n`개인 모양의 원소가 $`n+n`개라는 것, `omega₂`는 열이 행보다 둘 이상 많은 모양은 가로로 길다는 것, `omega₃`는 모양 `(1, n)`과 `(n, 1)`의 원소가 모두 합해 $`2n`개라는 것이다.

```
cp -n exercises/00/C00-OMEGA.lean MyC00Omega.lean
python3 check_exercise.py C00-OMEGA MyC00Omega.lean
```

힌트: `omega`는 `entries`나 `totalEntries`를 펼치지 않는다. 먼저 `simp`로 펼친다.

[풀이 ↓](chapter-00/index.html#sol-C00-OMEGA)

# 과제
%%%
tag := "ch00-homework"
number := false
%%%

과제도 같은 순서를 따른다.

## C00-APPLY · 뒤로 하는 증명 두 개 ★★
%%%
tag := "C00-APPLY"
%%%

`isSquare_swap`을 쓰지 않고 `apply₁`을 증명한다. 정사각형 모양을 맞바꾸면 정사각형 모양이라는 명제다. 또 `apply₂`를 증명한다. `s`에 행과 열이 하나 이상 있으면 리스트 `[s, swapShape s]`에 원소가 하나 이상 있다는 명제다. 두 증명 모두 목표에서 출발해 뒤로 쓴다.

```
cp -n exercises/00/C00-APPLY.lean MyC00Apply.lean
python3 check_exercise.py C00-APPLY MyC00Apply.lean
```

힌트: `Eq.symm`은 $`a=b`의 증명을 $`b=a`의 증명으로 바꾸고, 라이브러리 정리 `Nat.add_pos_left`는 `0 < m`에서 `0 < m + n`을 낸다.

[풀이 ↓](chapter-00/index.html#sol-C00-APPLY)

## C00-SIMP · simp only 목록 고르기 ★★
%%%
tag := "C00-SIMP"
%%%

`simp₁`과 `simp₂`를 증명한다. `simp₁`은 모양 `(2, 3)`을 뒤에 이어 붙이면 전체 원소 수에 `entries (2, 3)`이 더해진다는 명제이고, `simp₂`는 리스트 `[s, swapShape s]`의 원소 수가 `s`의 두 배, 곧 `entries s + entries s`라는 명제다. `simp only`만 쓰고, 각 증명에 필요한 등식을 정확히 적는다.

```
cp -n exercises/00/C00-SIMP.lean MyC00Simp.lean
python3 check_exercise.py C00-SIMP MyC00Simp.lean
```

힌트: 라이브러리는 리스트에 대한 등식에 `List.map_cons`, `List.map_nil`, `List.sum_cons`, `List.sum_nil`처럼 연산과 생성자의 이름을 붙인다. 이 장의 등식도 하나 필요하다.

[풀이 ↓](chapter-00/index.html#sol-C00-SIMP)

# 풀이
%%%
tag := "ch00-solutions"
number := false
%%%

```lean -show
namespace Chapter00
```

## C00-EVAL
%%%
tag := "sol-C00-EVAL"
%%%

`entries (2, 3)`은 $`2·3=6`이므로 첫 값은 `(6, 4)`를 맞바꾼 `(4, 6)`이다. 두 번째 리스트의 모양은 `(2, 3)`, `(3, 2)`, `(1, 1)`이고 원소는 $`6+6+1=13`개다. 세 번째 리스트는 `(3, 1)`을 3으로, `(0, 5)`를 0으로 바꾼다. 세 검사는 모두 모르는 수가 없는 값 사이의 등식이므로 `rfl`이 증명한다.

```lean -keep
def eval₁ : Shape := (4, 6)

def eval₂ : Nat := 13

def eval₃ : List Nat := [3, 0]

theorem eval₁_check : swapShape (entries (2, 3), 4) = eval₁ := rfl

theorem eval₂_check : totalEntries [(2, 3), swapShape (2, 3), (1, 1)] = eval₂ := rfl

theorem eval₃_check : entryCounts [(3, 1), (0, 5)] = eval₃ := rfl
```

## C00-RFL
%%%
tag := "sol-C00-RFL"
%%%

(a)에는 모르는 수가 없으므로 양변이 모두 `(2, 3)`으로 계산된다. (b)는 계산으로 성립한다. `[] ++ l`은 `++` 정의의 첫 줄에 따라 `l`로 계산되기 때문이다. (c)는 그렇지 않다. `l ++ []`는 `l`을 알기 전에는 더 계산되지 않으므로 라이브러리 정리 `List.append_nil`이 필요하다. (d)에는 모르는 수의 곱셈 교환법칙이 필요하고, 그것이 정리 `entries_swap`이다. 그래서 답은 `[true, true, false, false]`다.

```lean -keep
def closesByRfl : List Bool := [true, true, false, false]

theorem rfl_a : swapShape (swapShape (2, 3)) = (2, 3) := by
  rfl

theorem rfl_b (l : List Shape) : totalEntries ([] ++ l) = totalEntries l := by
  rfl

theorem rfl_c (l : List Shape) : totalEntries (l ++ []) = totalEntries l := by
  rw [List.append_nil]

theorem rfl_d (s : Shape) : entries (swapShape s) = entries s := by
  rw [entries_swap]
```

## C00-LOGIC
%%%
tag := "sol-C00-LOGIC"
%%%

`logic₁`은 계산 두 개의 연언이다. `logic₂`의 증인은 `(3, 3)`이다. 원소가 아홉 개라는 것과 정사각형이라는 것이 모두 계산으로 확인된다. `logic₃`에서 `obtain`은 모양 `t`, `s`에 대한 등식 `hs`, `t`가 정사각형이라는 증명 `ht`를 준다. `s`를 고쳐 쓰면 목표는 `swapShape t`가 정사각형이라는 것이고, 이것은 `isSquare_swap t`의 거꾸로 방향이다.

```lean -keep
theorem logic₁ : entries (2, 3) = 6 ∧ swapShape (2, 3) = (3, 2) := by
  constructor
  · rfl
  · rfl

theorem logic₂ : ∃ s : Shape, entries s = 9 ∧ IsSquare s := by
  exact ⟨(3, 3), rfl, rfl⟩

theorem logic₃ {s : Shape} (h : ∃ t : Shape, s = swapShape t ∧ IsSquare t) :
    IsSquare s := by
  obtain ⟨t, hs, ht⟩ := h
  rw [hs]
  exact (isSquare_swap t).mpr ht
```

## C00-OMEGA
%%%
tag := "sol-C00-OMEGA"
%%%

`simp only [entries]` 뒤에 `omega₁`의 목표는 `n * 2 = n + n`이다. 한 인수가 정해진 수이므로 선형이다. `omega₂`는 그대로 선형이다. `omega₃`에서는 `simp`가 두 정의를 펼치고 곱 `1 * n`과 `n * 1`을 계산하며, `omega`가 남은 산술을 마무리한다.

```lean -keep
theorem omega₁ (n : Nat) : entries (n, 2) = n + n := by
  simp only [entries]
  omega

theorem omega₂ (s : Shape) (h : s.1 + 2 ≤ s.2) : s.1 < s.2 := by
  omega

theorem omega₃ (n : Nat) : totalEntries [(1, n), (n, 1)] = 2 * n := by
  simp [totalEntries, entries]
  omega
```

## C00-APPLY
%%%
tag := "sol-C00-APPLY"
%%%

`IsSquare (swapShape s)`는 `s.2 = s.1`로 펼쳐지므로, `intro` 뒤에 `apply Eq.symm`을 쓰면 목표 `s.1 = s.2`가 남고 이것이 가정이다. `apply₂`에서 `[s, swapShape s]`의 전체 원소 수는 `entries s + (entries (swapShape s) + 0)`으로 계산되며, 첫 항이 양수인 합이다. `apply Nat.add_pos_left`가 목표를 `0 < entries s`로 줄이고 `entries_pos`가 그것을 증명한다.

```lean -keep
theorem apply₁ : ∀ s : Shape, IsSquare s → IsSquare (swapShape s) := by
  intro s h
  apply Eq.symm
  exact h

theorem apply₂ {s : Shape} (h₁ : 0 < s.1) (h₂ : 0 < s.2) :
    0 < totalEntries [s, swapShape s] := by
  apply Nat.add_pos_left
  exact entries_pos h₁ h₂
```

## C00-SIMP
%%%
tag := "sol-C00-SIMP"
%%%

두 증명 모두 `totalEntries`를 펼치고, 리스트의 생성자를 하나씩 따라 `entries`를 적용한 뒤 합을 계산한다. 원소 하나짜리 리스트의 합은 `+ 0`으로 끝나고 `Nat.add_zero`가 그것을 지운다. `simp₂`에서는 등식 `entries_swap`이 `entries (swapShape s)`를 `entries s`로 바꾼다.

```lean -keep
theorem simp₁ (l : List Shape) :
    totalEntries (l ++ [(2, 3)]) = totalEntries l + entries (2, 3) := by
  simp only [totalEntries, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem simp₂ (s : Shape) :
    totalEntries [s, swapShape s] = entries s + entries s := by
  simp only [totalEntries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    entries_swap, Nat.add_zero]
```

```lean -show
end Chapter00
```
