# 개편판 원고: 다섯 장

공개 사이트의 현행판(영어 정본 `verso/ToyJaxBook/Ch01–06.lean`의 여섯 장과 그 한국어판)과는 **다른 원고**다. 개편안(`docs/curriculum-redesign.ko.md`)에 따라 다섯 장을 한국어로 새로 썼으며, 장별 목표와 시작 경로는 `docs/curriculum.ko.md`에 있다. 장마다 `chNN/chapter.json`이 있어야 빌드·검증 대상이 된다. 파일 소유, 선언 등록부, 통합 기록은 `INTEGRATION.md`에 있다. 영어판은 아직 없다. 이 디렉터리의 파일은 `tools/practice-files.txt`에 없고 `tools/release_site.py`가 배포하지 않는다. `pilot/lakefile.toml`도 바꾸지 않았다.

| 무엇 | 위치 |
|---|---|
| 본문 원고(한국어) | `chNN/ko.html`(NN = 01–05) — `{{이름}}`은 Lean 조각, `$…$`는 수식, `[[rule …]]`은 추론 규칙 |
| Lean 모듈 | `RedesignNN/Core.lean`(정의·정리), `RedesignNN/Examples.lean`(손계산·반례·`#guard`), 장에 따라 `Companion.lean`(본문이 진술만 싣는 증명), `Scale.lean`(Homework 스칼라곱 줄기가 공유하는 정의) |
| Exercise·Homework 시트 | `chNN/sheets/Exercise.lean`, `chNN/sheets/Homework.lean` (`sorry`를 채우는 시작 파일) |
| 시트 풀이 | `chNN/answers/Exercise.lean`, `chNN/answers/Homework.lean` (시작 파일의 `sorry`만 채운 것 + 해설 주석) |
| 장 설정과 수치 검산 | `chNN/chapter.json`, `chNN/numbers.py` |
| 장 사이 계약 | `contracts/ChNN*.lean` |
| 렌더·검증 | `tools/redesign.py`, `tools/redesign_calc.py`, `tests/test_redesign.py`. `sh tools/verify.sh`가 `python3 tools/redesign.py verify`를 한 단계로 실행한다 |

Lean 패키지는 `../pilot`을 경로 의존성으로 읽는다(`Chapter01`, `Chapter02`의 `Matrix`, `transpose_twice`, `Expr`, `eval`).

## 읽기와 검산

```sh
python3 tools/redesign.py render --out "$(mktemp -d)/pages"   # index.html, chNN/ko.html, chNN/{sheets,answers}/
python3 tools/redesign.py verify                              # 아래 전부, 있는 장 모두
python3 tools/redesign.py verify --chapter 3                  # 한 장만
python3 -m unittest tests.test_redesign
```

`verify`는 장마다 (1) `redesign/`에서 그 장의 라이브러리를 `lake build`, (2) 본문의 모든 `{{조각}}`이 Lean 모듈의 실제 조각으로 풀리고 쓰이지 않는 조각이 없는지, `chapter.json`의 번호 붙은 항목이 순서대로 한 번씩 나오는지, (3) `chNN/numbers.py`가 본문의 수치를 Python으로 독립 재계산해 본문 문자열과 대조(3장은 A, B, D, S, 전치, 오류 쌍, `opt` 표, §3.7 반례), (4) 시트의 시작 파일이 `sorry` 경고만으로 컴파일되고 풀이가 시작 파일의 `sorry`를 채운 것과 같으며 경고 없이 컴파일되고 `#print axioms`가 허용 집합 안인지, (5) `contracts/ChNN*.lean`이 컴파일되는지 검사한다. 끝으로 다른 장 번호의 인용이 그 장의 번호와 맞는지 보고, 아직 없는 장의 인용을 나열한다.

## 읽기용 판 만들기

```sh
python3 -m pip install --target "$tmp/ft" fonttools brotli pypdf   # 한 번만. 글꼴 부분집합 내장과 PDF 링크 상대화
PYTHONPATH="$tmp/ft" python3 tools/redesign.py pack --out "$tmp/pack"
```

`pack`은 `html/`(한글·기호·코드 글꼴 부분집합을 내장해 한글 글꼴이 없는 헤드리스 브라우저에서도 읽힘), `pdf/`(Chrome 인쇄, A4), `report.txt`(PDF 쪽수, 추출된 한글 수, 대체 문자 수, 상대 경로로 바꾼 링크 수, 390px 폭에서 가로 넘침 여부)를 만든다. Chrome이 인쇄하며 새기는 `file:///…/html/…` 절대 링크는 같은 PDF 묶음 안의 상대 링크(`../ch04/sheets/Exercise.pdf` 등)로 바꾸므로, `pdf/` 디렉터리를 통째로 옮겨도 목차·시트 링크가 열린다. 본문과 시트 페이지는 모두 줄을 접어(pre-wrap) 가로 스크롤 없이 끝까지 보이고, 표는 좁은 화면에서 자체 스크롤한다.

## 후속 장과의 계약

- **5장이 쓰는 것.** 정리 5.3은 `Redesign03.opt_equiv : opt e ≈ e`(정리 3.6의 따름)와 `opt`의 정의(정의 3.5)를 쓴다. 구판의 `fold_value` 자리다. 5장 작성자는 이 이름을 그대로 인용한다.
- **스칼라곱 `SExpr`의 소유.** `scaleMatrix`와 `transpose_scale`은 `Redesign01`, `SExpr`와 `seval`은 `Redesign02.Scale`이 소유한다(`INTEGRATION.md` 3절). 3장 Homework 5는 이 정의를 import하고 `swalk_value`·`sopt_normal`의 `scale` 가지와 `SNoPair` 절만 소유한다. 4장 Homework는 `step`의 `scale` 규칙과 정리 4.3의 새 가지를, 5장 Homework는 `G(a·e)`와 정리 5.2·5.3의 새 가지를 소유한다.
- **Lean 기능 등록부.** 3장이 처음 쓰는 것은 본문 §3.9의 표와 `docs/curriculum-redesign.ko.md`의 등록부 3행이 같다. 2장 등록부에는 3장이 설명 없이 쓰는 `intro`와 `∀`를 더했다.
