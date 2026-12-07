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
