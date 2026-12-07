# 개편판 다섯 장의 통합 규칙과 선언 등록부

총괄(batfish, `Maokami/book-create-design-phase`)이 관리한다. 장 본문과 장 모듈은 각 장 전담자가 자기 checkout(`compiler-redesign-chNN`)에서 쓰고, 통합은 이 checkout에서만 한다. Verso PR #9·#10과 원격 게시와는 분리된 로컬 작업이다.

## 1. 파일 소유

| 소유자 | 파일 |
|---|---|
| 장 전담자 | `redesign/chNN/**`(`chapter.json`, `ko.html`, `numbers.py`, `sheets/`, `answers/`), `redesign/RedesignNN.lean`, `redesign/RedesignNN/**` |
| 총괄 | `redesign/lakefile.toml`, `redesign/contracts/**`, `redesign/README.md`, 이 파일, `tools/redesign.py`, `tools/redesign_calc.py`, `tests/test_redesign.py`, `docs/curriculum-redesign.ko.md` |

장 전담자는 총괄 소유 파일을 고치지 않는다. 바꿀 일이 생기면 총괄에게 요청한다. 공용 `lakefile.toml`에는 다섯 장의 `lean_lib`이 이미 등록되어 있으므로, 각 checkout은 총괄 커밋을 한 번 병합한 뒤 `lake build RedesignNN`으로 빌드한다. 장 전용 임시 Lake 패키지(예: `redesign/ch05/lakefile.toml`)는 이 병합 뒤 지운다.

다른 장의 모듈이 필요하면 그 장 브랜치를 `git merge`로 가져온다. cherry-pick한 사본은 원본 장이 파일을 다시 고치면 통합 때 add/add 충돌이 난다. 그런 충돌은 원본 장의 판으로 푼다.

## 2. 장마다 갖출 것

`tools/redesign.py verify --chapter N`이 통과해야 통합 후보가 된다.

- `chapter.json`: `number`, `title`, `module`(`RedesignNN`), `modules`(인용 조각을 담은 모듈 이름), `audit`(모듈별 `core` 또는 `sheet` 공리 집합), `numbered`(본문 굵은 제목의 번호 붙은 항목, 순서대로), `sections`(`<h2>N.k ` 절 수), `sheets`. 선택 항목은 `label`, `banner`다. 3장 파일이 예다.
- `numbers.py`: `numbers(source)`가 본문이 말하는 수치를 Python으로 다시 계산하고, `redesign_calc.require`로 본문에 그 문자열이 있는지 확인한다.
- `ko.html`: `{{key}}`는 장 모듈의 `-- book:key` 조각, `{{decl:pilot/Chapter02/Core.lean#eval}}`는 다른 파일의 선언 전체를 인용한다. pilot이나 다른 장이 소유한 정의를 본문에 보일 때 다시 정의하지 말고 이것을 쓴다. `|stmt`는 증명을 줄인다.
- 시트: 시작 파일의 `sorry`만 채운 풀이가 경고 없이 컴파일되고, 허용된 공리만 쓴다.
- 다른 장 번호를 인용할 때 그 장이 있으면 그 장의 `numbered`에 있는 번호여야 한다. 없는 장의 인용은 verify가 목록으로 보여 준다.

## 3. 선언 등록부

`redesign/contracts/ChNN*.lean`이 아래 약속을 Lean으로 적는다. verify가 그 장이 있을 때 컴파일한다. 계약이 깨지면 그 장이 선언을 바꾼 것이므로, 총괄이 쓰는 장 전담자에게 한 번에 알린다.

| 장 | 소유 모듈과 선언 | 쓰는 곳 |
|---|---|---|
| pilot | `Chapter01`: `Matrix`, `transpose`, `transpose_twice`, `sample`, `column`, `view`. `Chapter02.Core`: `Expr`(네 생성자), `Env`, `EvalError`, `addMatrices`, `eval`, `inputs`, `observe`, `results`. 새 판에서 다시 정의하지 않는다. | 전 장 |
| 1 | `Redesign01.Core`: `Expr`(lit·var·trans), `Env`, `value`와 `value_lit`·`value_var`·`value_trans`, `value_trans_trans`, `scaleMatrix`. `Redesign01.Scale`: `transpose_scale` | 2장 `embed`, Homework 줄기 |
| 2 | `Redesign02.Core`: `Result`, `Evaluates`, `eval_lit`·`eval_var`·`eval_trans`·`eval_add`. `Companion`: `evaluates_iff`(정리 2.2), `evaluates_deterministic`, `evaluates_total`. `Earlier`: `embed`, `eval_embed`(정리 2.3). `Examples`: `A`·`B`·`D`·`S`·`ρA`·`ρD`·`sumExpr`·`bigE`·`competing`·`evalRight`. `Scale`(예정): `SExpr`, `seval` | 3장(평가 등식), 5장(`competing`), 3–5장 Homework |
| 3 | `Redesign03.Core`: `Equiv`(`≈`), `Rewrites`, `walk`, `cancelPair`, `opt`, `opt_equiv`(정리 3.6), `NoPair`, `opt_normal`(정리 3.8) | 5장 정리 5.3 |
| 4 | `Redesign04.Core`: `Instr`, `Stack`, `VMError`(`stackUnderflow`·`eval`), `step`, `run`, `run_append`(정리 4.3), `run_append_error`. pilot `Chapter05`와 다른 상수다. | 5장 |
| 5 | `Redesign05.Core`: `compile`(`Redesign04.Instr`로), `compile_stack`(정리 5.2), `compile_no_underflow`, `optimized_after`(정리 5.3, `Redesign03.opt`에 대한 진술) | 결말 |

관통 예제는 2장과 3장이 각자 같은 이름으로 정의한다(`Redesign02.A`와 `Redesign03.A` 등). 계약 `Ch02.lean`이 두 쪽이 `rfl`로 같은지 확인한다. 5장은 `Redesign03`의 이름을 연다.

### 지금 확인된 사항 (2026-12-08, 시험 통합)

`c2914f9` 위에 1장 `6ed3b4d`, 4장 `220f290`과 4·5장 작업 파일을 복사해 시험 통합했다. 결과는 다음과 같다.

- 1장(계약 `Ch01`), 3장, 4장, 5장 라이브러리가 모두 빌드된다. `Ch01`·`Ch03`·`Ch04`·`Ch05` 계약이 컴파일된다. 따라서 5장 `compile`은 `Redesign04.Instr`을 대상으로 하고, 정리 5.3은 `Redesign04.run_append`와 `Redesign03.opt_equiv`를 쓴다.
- 5장이 가져간 `Redesign04/Core.lean`은 `220f290`과 같다.
- 2장은 커밋 전 작업 파일의 `Companion.lean`이 아직 빌드되지 않아 `Ch02` 계약을 확인하지 못했다. 2장 커밋 뒤 확인한다.

### 장 전담자에게 넘긴 조치

1. **오른쪽 우선 평가의 두 변형.** 2장 `evalRight`는 평가 순서만 바꾸어 `competing`에서 $\mathrm{mismatch}(3×2,\,3×1)$을 낸다. 5장 `rightFirst`는 스택에서 읽는 피연산자 순서까지 바뀌어 $(3×1,\,3×2)$를 낸다. 5장 본문은 2장의 결과를 인용하고 무엇이 하나 더 바뀌었는지 밝힌다. 2장은 `evalRight`가 평가 순서만 바꾼 변형이라고 적는다.
2. **스칼라곱 정의의 중복.** `scaleMatrix`는 1장 소유다. 4장 Homework 시트와 3장 Homework 시트(임시 사본)는 직접 정의하지 말고 `Redesign01.Core`를 import한다. `SExpr`·`seval`은 2장 `Redesign02.Scale` 소유다. 3장 시트의 임시 사본은 2장 병합 뒤 총괄이 import로 바꾼다. 계약 `Ch02Scale.lean`이 3장 증명이 기대는 `seval` 등식을 적는다.
3. **뒤 장이 쓰는 Homework 정의.** 5장 Homework가 4장의 `scale` 명령을 쓰려면, 4장은 그 정의(풀이 제외)를 `Redesign04/Scale.lean` 같은 모듈에 두고 시트가 import한다. 앞 장 Homework의 결과는 뒤 장 시트에서 가정으로 받는다. 풀이 파일을 import하지 않는다.
4. **Lean 기능의 첫 도입.** 데이터 타입의 `inductive`, 패턴 매칭 구조적 재귀, `abbrev`(`Redesign01.Env`), `rw`는 1장에서 가르친다. 규칙을 담는 귀납 술어와 규칙 귀납은 2장에서 가르친다. 1장 원고가 `Env` 조각을 실제로 인용하는지는 1장 verify의 미사용 조각 검사가 확인한다. 2장의 `abbrev Result`는 2장에서 처음 보인다.
5. **공용 파일.** 1장은 `lakefile.toml`에 `Redesign01`을 추가했다. 이 변경은 통합 때 총괄 판으로 대체한다. 5장의 임시 패키지 `redesign/ch05/lakefile.toml`은 총괄 커밋을 병합한 뒤 지운다.

## 4. 통합 순서와 증거

순서는 1장, 2장, 4장, 5장이다(3장은 이미 있다). 각 장은 전담자 완료와 독립 리뷰 뒤에 들어온다.

1. 전담자 checkout에서 `python3 tools/redesign.py verify --chapter N`이 통과한 커밋 SHA를 받는다.
2. batfish에서 `git merge --no-ff Maokami/compiler-redesign-chNN`을 실행한다. 공용 파일 충돌은 총괄 판으로 풀고, 다른 장 파일의 충돌은 그 장의 판으로 푼다. `defaultTargets`에 그 장을 더한다.
3. 다음을 확인하고 결과를 커밋 메시지와 item에 남긴다.
   - `cd redesign && lake build`: 종료 코드 0.
   - `python3 tools/redesign.py verify`: 장마다 인용 조각 수, 재계산 수치 수, 번호, 시트 빈칸과 풀이 수, 정리의 공리, 계약 검사 수. 끝에 남는 '없는 장의 인용' 목록이 줄어들어야 하고, 5장 병합 뒤에는 비어 있어야 한다.
   - `python3 -m unittest tests.test_redesign`.
   - `python3 tools/redesign.py pack --out DIR`: `report.txt`에서 장마다 PDF 쪽수(목표 10–20쪽), 대체 문자 0, 390px 폭 넘침 없음을 확인한다. 목차와 이전·다음 장 링크로 독자 동선을 확인한다.
4. 2장 병합 직후 3장 Homework의 임시 `scaleMatrix`·`SExpr`·`seval`을 import로 바꾸고, 3장 시트 검사를 다시 통과시킨다.
5. 다섯 장이 모두 들어오면 총괄이 용어, 관통 예제의 수치, 장 사이 인용, 한국어 문체를 한 번에 대조한다. 고친 문장의 목록을 각 장 전담자에게 돌려준다.
