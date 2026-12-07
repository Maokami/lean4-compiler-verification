# 교재 제작 · Contributor guide

| 수정하려는 내용 | 관리 위치 | 검증 대상 |
|---|---|---|
| 학생 본문, 점진적 힌트, 풀이 설명 | `book/chapters/`, `book/hints/`, `book/solutions/` 아래 장 번호와 `ko.html`·`en.html` | 인용 키, 코드 블록, 실습 ID, 언어별 링크 |
| 예제와 증명, 학생 실습 | `pilot/ChapterNN*`, `pilot/exercises/` | 고정 Lean 버전의 Lake 빌드 |
| 제출 판정과 모범 답안 | `pilot/checks/`와 `book/answers/` | 답안 없이 검사하는 CLI, 모범 답안과 잘못된 제출 |
| 기대 출력, 실패 사례 | `tests/fixtures/lean/`, `tests/lean/` | 값, 오류, 정리 공리 의존성, 후보 빌드 실패 시 기존 결과 보존 |
| 렌더러, 의견 양식, 배포와 유지보수 | `tools/`, `.github/workflows/` | Python·Node·Chrome 테스트, 공개 파일 허용 목록 |

Edit the bilingual manuscript fragments and Lean sources above. The builder inserts Lean declarations and checked answers into the appropriate pages. Generate HTML into fresh directories from the repository root with elan and Python 3 installed.

```sh
python3 tools/build_book.py --out preview
python3 -m unittest discover -s tests
node --test tests/test_pilot_feedback.mjs
sh tools/verify.sh
python3 tools/release_site.py build site
python3 tools/release_site.py verify site
python3 .github/check_template_drift.py --strict
```

`preview/` contains the private edition for local reading and feedback tests. Open `preview/chapter01-en.html` or `preview/chapter01-ko.html`. Use **Textbook feedback / 교재 의견** to copy a draft with the editable manuscript path. Readers with repository access can submit it using the linked correction form. Public pages offer a local draft.

`site/` contains the Pages edition and a practice ZIP made from [the practice allowlist](../tools/practice-files.txt). Both output directories are generated and ignored by Git. Use fresh output directories when rebuilding. To verify just one chapter, run e.g. `python3 tests/lean/check_chapter06_release.py`. Browser dependency versions, Chrome commands and the publishing gate are in [Verify textbook](../.github/workflows/book.yml).

## 출처와 갱신

Lean 프로젝트는 `lean4-compiler-pilot`의 `6fcb42586f558e386cbdce9aff163f9da0dea553`에서 가져왔다. 템플릿은 `textbook-template` v0.2.0의 static-pages 프로필이다. 복사 당시 설정은 `.copier-answers.yml`, 관리 파일의 해시와 모드는 `.github/template-manifest.json`에 있다. [유지보수 AI 실행과 인용 검토](maintenance.md)
