# 개편 시범판: 3장 「최적화와 의미 동치」

공개된 `book/chapters/03`(구조적 귀납)과는 **다른 원고**다. 개편안(`docs/curriculum-redesign.ko.md`)의 시범 장이며, 한국어 판정 전까지 영어판·나머지 장·공개 PR은 만들지 않는다. 이 디렉터리의 파일은 `tools/practice-files.txt`에 없고 `tools/release_site.py`가 배포하지 않는다. `pilot/lakefile.toml`도 바꾸지 않았다.

| 무엇 | 위치 |
|---|---|
| 본문 원고(한국어) | `ch03/ko.html` — `{{이름}}`은 Lean 조각, `$…$`는 수식, `[[rule …]]`은 추론 규칙 |
| Lean 모듈 | `Redesign03/Core.lean`(정의·정리), `Redesign03/Examples.lean`(손계산·반례·`#guard`) |
| Exercise·Homework 시트 | `ch03/sheets/Exercise.lean`, `ch03/sheets/Homework.lean` (`sorry`를 채우는 시작 파일) |
| 시트 풀이 | `ch03/answers/Exercise.lean`, `ch03/answers/Homework.lean` (시작 파일의 `sorry`만 채운 것 + 해설 주석) |
| 렌더·검증 | `tools/redesign.py`, `tests/test_redesign.py` |

Lean 패키지는 `../pilot`을 경로 의존성으로 읽는다(`Chapter01`, `Chapter02`의 `Matrix`, `transpose_twice`, `Expr`, `eval`).

## 읽기와 검산

```sh
python3 tools/redesign.py render --out "$(mktemp -d)/pages"   # redesign-chapter03-ko.html과 시트 페이지
python3 tools/redesign.py verify                              # 아래 전부
python3 -m unittest tests.test_redesign
```

`verify`는 (1) `redesign/`에서 `lake build`, (2) 본문의 모든 `{{조각}}`이 Lean 모듈의 실제 조각으로 풀리고 쓰이지 않는 조각이 없는지, 번호 붙은 정의·정리가 3.1–3.8 순서로 한 번씩 나오는지, (3) 본문의 수치(A, B, D, S, 전치, 오류 쌍, `opt` 표, §3.7 반례)를 Python으로 독립 재계산해 본문 문자열과 대조, (4) 두 시트의 시작 파일이 `sorry` 경고만으로 컴파일되고 풀이가 시작 파일의 `sorry`를 채운 것과 같으며 경고 없이 컴파일되고 `#print axioms`가 허용 집합 안인지 검사한다.

## 읽기용 판 만들기

```sh
python3 -m pip install --target "$tmp/ft" fonttools brotli     # 한 번만. 글꼴 부분집합을 HTML에 내장한다
PYTHONPATH="$tmp/ft" python3 tools/redesign.py pack --out "$tmp/pack"
```

`pack`은 `html/`(한글·기호·코드 글꼴 부분집합을 내장해 한글 글꼴이 없는 헤드리스 브라우저에서도 읽힘), `pdf/`(Chrome 인쇄, A4), `report.txt`(PDF 쪽수, 추출된 한글 수, 대체 문자 수, 390px 폭에서 가로 넘침 여부)를 만든다. 본문과 시트 페이지는 모두 줄을 접어(pre-wrap) 가로 스크롤 없이 끝까지 보이고, 표는 좁은 화면에서 자체 스크롤한다.

## 후속 장과의 계약

- **5장이 쓰는 것.** 정리 5.3은 `Redesign03.opt_equiv : opt e ≈ e`(정리 3.6의 따름)와 `opt`의 정의(정의 3.5)를 쓴다. 구판의 `fold_value` 자리다. 5장 작성자는 이 이름을 그대로 인용한다.
- **스칼라곱 `SExpr`의 소유.** `SExpr`, `scaleMatrix`, `seval`의 정의는 1·2장 Homework가 소유한다(1장: 값의 등식, 2장: 성공·오류 규칙과 정리 2.2의 새 가지). 3장 Homework 5는 요약본을 파일 안에 두고 `swalk_value`·`sopt_normal`의 `scale` 가지와 `SNoPair` 절만 소유한다. 4장 Homework는 `step`의 `scale` 규칙과 정리 4.3의 새 가지를, 5장 Homework는 `G(a·e)`와 정리 5.2·5.3의 새 가지를 소유한다. 1·2장 원고가 쓰이면 3장 시트의 요약본을 그 정의에 맞춰 교체한다.
- **Lean 기능 등록부.** 3장이 처음 쓰는 것은 본문 §3.9의 표와 `docs/curriculum-redesign.ko.md`의 등록부 3행이 같다. 2장 등록부에는 3장이 설명 없이 쓰는 `intro`와 `∀`를 더했다.
