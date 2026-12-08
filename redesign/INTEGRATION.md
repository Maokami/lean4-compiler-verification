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
| 3 | `Redesign03.Core`: `Equiv`(`≈`), `Rewrites`, `walk`, `cancelPair`, `opt`, `opt_equiv`(정리 3.6), `NoPair`, `opt_normal`(정리 3.8). `Redesign03.Scale`: `swalk`, `scancel`, `sopt`(정의만, 통합 때 두 시트의 사본을 모음) | 5장 정리 5.3, 3·5장 Homework |
| 4 | `Redesign04.Core`: `Instr`, `Stack`, `VMError`(`stackUnderflow`·`eval`), `step`, `run`, `run_append`(정리 4.3), `run_append_error`. pilot `Chapter05`와 다른 상수다. `Redesign04.Scale`: `ScaleInstr`, `stepScale`, `runScale` | 5장, 5장 Homework |
| 5 | `Redesign05.Core`: `compile`(`Redesign04.Instr`로), `compile_stack`(정리 5.2), `compile_no_underflow`, `optimized_after`(정리 5.3, `Redesign03.opt`에 대한 진술), `rightFirst`. 예제 식 `competing`은 pilot `Chapter06.competing`을 쓰며 2장의 `Redesign02.competing`과 같다(계약 `Ch05`). | 결말 |

관통 예제는 2장과 3장이 각자 같은 이름으로 정의한다(`Redesign02.A`와 `Redesign03.A` 등). 계약 `Ch02.lean`이 두 쪽이 `rfl`로 같은지 확인한다. 5장은 `Redesign03`의 이름을 연다.

### 통합 결과 (2026-12-08)

batfish에 1장 `d55ad44`→`f030682`→`9368e7e`, 2장 `391bb16`→`da06160`, 4장 `f7f8a84`→`979f8a7`, 5장 `45723e1`→`3d4943b`를 이 순서로 `--no-ff` 병합했다. 공용 파일 충돌은 없었다. 2·4장 브랜치가 가져갔던 1장 모듈의 예전 판은 1장의 최종 판으로 정리되었다.

- 계약은 장별로 1장 8개, 2장 16개(관통 예제가 3장과 같음, `Redesign02.Scale` 포함), 3장 10개(`Redesign03.Scale` 포함), 4장 11개(`Redesign04.Scale` 포함), 5장 8개(`competing`의 세 첫 오류 포함)가 컴파일된다.
- 소스 평가와 `compile`은 `competing`에서 $(2×3,\,3×1)$, 2장 `evalRight`는 $(3×2,\,3×1)$, 5장 `rightFirst`는 $(3×1,\,3×2)$를 낸다. 5장 §5.5가 이 차이를 표로 설명한다.
- 새 checkout(`git archive`)에서 장마다 `redesign/.lake`를 비우고 `verify --chapter N`을 따로 돌려도 다섯 장 모두 통과한다. 계약과 시트가 import하는 다른 장 라이브러리는 verify가 먼저 빌드한다.

### 통합 때 총괄이 한 조치

1. 3장 Homework 시트와 풀이의 임시 `scaleMatrix`·`SExpr`·`seval`을 `Redesign01`·`Redesign02.Scale` import로 바꿨다.
2. 3·5장 Homework가 각자 두던 `swalk`·`scancel`·`sopt`를 `Redesign03.Scale` 하나로 모았다. 5장 시트의 `SExpr`·`seval` 사본도 2장 정의로 바꿨다. 두 시트의 빈칸 수(13, 8)와 풀이 검사는 그대로다.
3. 3장 §3.9를 실제 첫 사용에 맞췄다. 2장이 처음 쓰는 `∧`·`.1`·`.2`, `∃`와 존재 증거, `↔`, `cases h :`, `by_cases`, `▸`는 앞 장 목록으로 옮기고, 3장이 그것을 넓혀 쓰는 곳은 '재사용과 심화' 문단으로 적었다. 언어 기능이 아닌 `Ctx`·`plug` 행은 같은 문단으로 옮겼다.
4. `pack`이 PDF에 새겨지던 `file:///…` 절대 링크를 PDF끼리의 상대 링크로 바꾸게 했다(4장 리뷰 O7).
5. `Redesign04.Scale`과 `Redesign03.Scale`의 계약을 더했다(4장 리뷰 O8).

### 장 전담자에게 남기는 비차단 관찰

- 2장 본문은 행렬을 `[[−1,0,1],[2,3,4]]`, 오류를 `mismatch(2×3,3×1)`처럼 간격 없이 적는다. 3–5장은 표의 행 목록과 `mismatch(2×3,\,3×1)`의 가는 간격을 쓴다. 값은 다섯 장이 모두 같다. 문체 통합 때 한 가지로 맞춘다.
- 2장 §2.9 요약에 본문 코드가 쓰는 `¬`(`addMismatch`의 전제)와 `have`가 없다.
- 5장 Homework는 `runScale_append`(4장 Homework)와 `sopt_equiv`(3장 Homework 5a)를 증명과 함께 싣는다. 규칙 3대로라면 가정으로 받아야 한다. 앞 장 과제의 풀이가 시트에 드러나므로 5장 전담자가 결정한다.
- 390px 폭에서 2장 규칙 묶음 둘(본문의 다섯째·여섯째 `.rules`)의 전제 행이 상자를 넘는다. 글꼴을 내장한 최종 `pack` 판에서는 5px와 8px를 넘고 화면 오른쪽 끝까지 11px와 8px가 남는다. 글꼴을 내장하지 않은 렌더에서는 7px와 9px를 넘고 9px와 7px가 남는다. 어느 쪽도 잘리지 않고 페이지 가로 넘침도 없다(`scrollWidth` 375 = `clientWidth` 375).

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
