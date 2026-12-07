# 교재 제작 · Contributor guide

| 수정하려는 내용 | 관리 위치 | 검증 대상 |
|---|---|---|
| 학생 본문, 점진적 힌트, 풀이 설명 | `book/chapters/`, `book/hints/`, `book/solutions/` 아래 장 번호와 `ko.html`·`en.html` | 인용 키, 코드 블록, 실습 ID, 언어별 링크 |
| 예제와 증명, 학생 실습 | `pilot/ChapterNN*`, `pilot/exercises/` | 고정 Lean 버전의 Lake 빌드 |
| 제출 판정과 모범 답안 | `pilot/checks/`와 `book/answers/` | 답안 없이 검사하는 CLI, 모범 답안과 잘못된 제출 |
| 기대 출력, 실패 사례 | `tests/fixtures/lean/`, `tests/lean/` | 값, 오류, 정리 공리 의존성, 후보 빌드 실패 시 기존 결과 보존 |
| 렌더러, 의견 양식, 배포와 유지보수 | `tools/`, `.github/workflows/` | Python·Node·Chrome 테스트, 공개 파일 허용 목록 |

Edit the bilingual manuscript fragments and Lean sources above. The builder inserts Lean declarations and checked answers into the appropriate pages. From the repository root, run the following with elan, Python 3 and Node installed. The Python and Node interface tests render the current sources in temporary directories on each run.

```sh
python3 -m unittest discover -s tests
node --test tests/test_pilot_feedback.mjs
sh tools/verify.sh
python3 .github/check_template_drift.py --strict
```

### 미리보기와 공개 후보 · Build both editions

Each run below creates a new directory for both editions, so it also works after editing a previously built chapter.

```sh
work=$(mktemp -d)
python3 tools/build_book.py --out "$work/preview" &&
  python3 tools/release_site.py build "$work/site" &&
  python3 tools/release_site.py verify "$work/site" &&
  printf '%s\n' "$work/preview/chapter01-en.html" "$work/site/index-ko.html"
```

Open a chapter in the private preview to copy a feedback draft with the editable manuscript path. Readers with repository access can submit it using the linked correction form. Public pages offer a local draft.

이전 이슈의 `pilot/render/chapter02-ko.html`은 새 빌드에서 `$work/preview/chapter02-ko.html`로 열고 `book/chapters/02/ko.html`에서 고친다. 같은 규칙으로 `hints02-en.html`과 `solutions02-en.html`의 편집 위치는 `book/hints/02/en.html`과 `book/solutions/02/en.html`이다.

The public edition includes the ZIP assembled from [the practice allowlist](../tools/practice-files.txt). To verify one chapter, run e.g. `python3 tests/lean/check_chapter06_release.py`. Browser dependency versions, Chrome commands and the publishing gate are in [Verify textbook](../.github/workflows/book.yml).

## 출처와 갱신

Lean 프로젝트는 `lean4-compiler-pilot`의 `6fcb42586f558e386cbdce9aff163f9da0dea553`에서 가져왔다. 템플릿은 `textbook-template` v0.2.0의 static-pages 프로필이다. 복사 당시 설정은 `.copier-answers.yml`, 관리 파일의 해시와 모드는 `.github/template-manifest.json`에 있다. [유지보수 AI 실행과 인용 검토](maintenance.md)
