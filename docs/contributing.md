# 교재 제작 · Contributor guide

원고는 [Verso](../verso/README.md)로 쓴다. 영어 장 `verso/ToyJaxBook/Ch00.lean`–`Ch10.lean`과 `Preface.lean`이 정본이고, 한국어 장 `verso/ToyJaxBook/Translations/`는 그 번역이다. 한국어판은 장별로 번역 대조를 마친 장만 공개하고, 대조를 기다리는 장은 같은 위치의 영어 원문으로 안내한다. 학습자 프로젝트는 [`pilot/`](../pilot/README.md)이다. 저장소 checkout에서 elan, Python 3, Node 22.13 이상으로 작업한다. 독자 의견과 정정 이슈가 교재 개정으로 이어지는 절차는 [독자 의견에서 교재 개정까지](feedback-maintenance.ko.md), 장별 목표와 구성은 [장 구성 안내](curriculum.ko.md), 집필 규칙은 [집필 스타일 가이드](style.ko.md), 자동화는 [유지보수 자동화](maintenance.md)에 있다. To fix the book yourself, follow this guide and open a pull request.

## 어디를 고치나

| 수정하려는 내용 | 관리 위치 | 검사 |
|---|---|---|
| 영어 본문, 과제, 힌트, 풀이 | `verso/ToyJaxBook/ChNN.lean`. 장 순서와 서문은 `verso/ToyJaxBook.lean` | Verso 빌드가 모든 ```` ```lean ```` 블록을 elaborate하고 `leanOutput`·`+error`를 비교한다. 풀이는 절 `sol-CNN-X` 안의 `-keep` 블록 하나다. |
| 한국어 본문 | `verso/ToyJaxBook/Translations/ChNN.lean`, 서문은 `Translations/home.html` | `python3 verso/translation.py` (대응 검사와 지문 헤더) |
| 용어 | `verso/ToyJaxBook/Glossary.lean`, `verso/term-evidence.json` | 같은 번역 검사 |
| 학습자 프로젝트, 시작 파일, 제출 판정 | `pilot/ChapterNN*`, `pilot/exercises/NN/`, `pilot/checks/NN/` | `python3 verso/check_learner.py` (책과 같은 선언, 과제 ID, 책 풀이가 판정을 통과) |
| 장 Lean의 기대 출력, 시작 파일 판정 | `tests/fixtures/lean/chapterNN-core.txt`, `tests/lean/check_starters.py` | `tests/lean/check_pilot.py`, `tests/lean/check_submissions.py` |
| 사이트 빌드, 의견 초안, 공개 배포 | `verso/build_site.py`, `verso/static/`, `tools/release_site.py`, `tools/public_pages.py`, `.github/workflows/book.yml` | `verso/tests`, `tests/`의 단위·브라우저 테스트 |
| 책의 수치(식의 값, 오류 쌍, 스택 변화) | `tests/numbers/chNN.py`(독립 계산), `tests/chapter_numbers.py` | `python3 tests/chapter_numbers.py`. 한국어 원고를 일반 텍스트로 되돌려 대조한다 |
| 공개 실습 파일 목록 | `tools/practice-files.txt` | `verso/check_site.py`, `tools/release_site.py verify` |

영어 원고 구조, 태그 규칙(절의 의미 태그, `CNN-X`, `sol-CNN-X`), 출력 경로는 [verso/README.md](../verso/README.md)에 있다.

## 영어 원고를 고친 뒤 번역 갱신

영어 장을 고치면 그 장의 한국어판은 지문이 맞지 않아 갱신 대기가 된다. 대기 중인 장은 한국어판에서 영어 원문으로 안내하는 페이지가 된다.

```sh
python3 verso/translation.py --queue      # 갱신 대기 장
python3 verso/translation.py --chapter 3  # 3장의 지문 헤더 두 줄과 관련 용어
```

한국어 원고를 영어 변경에 맞춘 뒤 `--chapter N`이 출력한 두 줄(`-- English SHA-256`, `-- Terminology SHA-256`)로 `Translations/ChNN.lean`의 첫 두 줄을 바꾸고 `python3 verso/translation.py --check N`으로 확인한다. 서문(`Preface.lean`)은 `--preface`가 출력한 두 줄로 `Translations/Preface.lean`의 헤더를 바꾸고 인수 없는 `python3 verso/translation.py`로 확인한다. 코드 블록, `leanOutput`, 인라인 코드, 링크 목적지, 과제 ID는 영어와 같아야 한다.

## 검증

저장소 루트에서 elan, Python 3, Node 22.13 이상으로 실행한다.

```sh
sh tools/verify.sh                    # 저장소 검사 전체
sh tools/verify.sh --automation-only  # 자동화만 바꾼 경우: Lean 빌드 없이 Python·Node 검사
# CI의 Textbook verification(PR과 봇 PR 공통): 위 검사 + 공개판·실습 ZIP 빌드 + 브라우저 검사
sh tools/install_ci_tools.sh "$HOME/ci-tools" && CI_TOOLS="$HOME/ci-tools" sh tools/ci_verify.sh "$(mktemp -d)/site"
python3 .github/check_template_drift.py --strict
```

`tools/verify.sh`는 다음을 차례로 실행한다.

1. 템플릿 드리프트, `verso/tests` 단위 테스트, `verso/static/*.js` 문법, gh-aw lock 재컴파일 비교(gh-aw v1.2.2가 있을 때, CI에서는 필수), `verso/translation.py`, `tests/chapter_numbers.py`
2. `pilot/`의 `lake build`, `tests/lean/check_pilot.py`(`ChapterNN/Core.lean` 출력과 `tests/fixtures/lean/chapterNN-core.txt` 비교, `sorry`·`axiom` 금지, 정리의 공리 의존성)
3. `tests/lean/check_submissions.py`: 모든 시작 파일을 고치지 않은 채 `pilot/check_exercise.py`에 넣어 FAIL인지, 독자가 남긴 공리 초안이 판정에 영향을 주지 않는지 확인한다(`tests/lean/check_starters.py`). 책 풀이가 통과하는지는 `verso/check_learner.py`가 본다
4. `verso`의 `lake build`, `python3 verso/check_learner.py`
5. 공개판 빌드(`tools/release_site.py build`)와 `verso/check_site.py`
6. `python3 -m unittest discover -s tests`(방금 만든 공개판으로 `release_site` 검사를 포함)
7. `tests/lean/check_mutations.py`: 복사본에서 풀이·`leanOutput`·증명·번역을 일부러 깨고 각 검사가 실패하는지 확인한다. 복사본은 `verso/.lake/packages`를 링크하므로 한 번 빌드한 뒤 1분 안팎이 걸린다.

브라우저 테스트는 Chrome과 Playwright가 필요하다. CI와 같은 버전을 임시 폴더에 설치해 공개판에 실행한다.

```sh
npm install --prefix /tmp/toyjax-browser --no-save --ignore-scripts playwright@1.65.2
export NODE_PATH=/tmp/toyjax-browser/node_modules
python3 tools/release_site.py build /tmp/toyjax-public
node tests/test_release_browser.cjs /tmp/toyjax-public
node tests/test_feedback_browser.cjs /tmp/toyjax-public
```

## 미리보기

```sh
python3 tools/release_site.py build /tmp/toyjax-public && python3 tools/release_site.py verify /tmp/toyjax-public  # 공개판
python3 verso/build_site.py --out /tmp/toyjax-preview   # private: 정정 초안이 GitHub 이슈 양식을 연다
python3 -m http.server -d /tmp/toyjax-preview 8000      # http://localhost:8000/chapter-01/
```

출력 디렉터리는 매번 새로 지정한다(이미 있으면 빌드가 실패한다). `--public` 또는 `TOYJAX_PUBLIC=1`은 공개판처럼 초안을 복사만 한다. 정정 초안에는 장, 판, 문단 링크(`chapter-NN/index.html#문단ID`), 인용문, `book-source-commit`이 들어간다. 이슈의 문단 링크는 `ko/`가 있으면 `Translations/ChNN.lean`, 없으면 `ChNN.lean`에서 고친다.

## 공개 주소

공개판은 이 저장소의 GitHub Pages <https://maokami.github.io/lean4-compiler-verification/>로 제공된다. `book.yml`이 `main` push와 `main`의 수동 실행(**Run workflow**, 변수만 바꾼 뒤 같은 리비전을 다시 게시할 때)에서 공개판을 빌드·검증한 뒤 `actions/deploy-pages`로 게시하고(`PAGES_ENABLED`가 `true`일 때), 제공된 `release.json`의 해시를 확인한다. `pages-audit.yml`은 매일 제공 파일이 현재 `main`의 빌드와 같은지 다시 검사한다. 2026-12 이전 공개 주소 <https://maokami.github.io/lean4-compiler-verification-public/>(별도 공개 사본 저장소)는 리디렉션 없이 없어진다.

이전 HTML 조각 빌더 시절의 주소(`chapter01-ko.html`, `chapter01-en.html`, `hints01-en.html`, `solutions01-en.html`, `index-ko.html`, `index-en.html`, `practice-ko.html`, `practice-en.html`)는 더 이상 제공하지 않으며 리디렉션도 없다. 새 주소는 `chapter-01/index.html`, `ko/chapter-01/index.html`, `practice/index.html`, `ko/practice/index.html`이고, 힌트와 풀이는 장 페이지 안의 `#CNN-X`, `#sol-CNN-X`에 있다. 원고 위치도 `book/chapters`, `book/hints`, `book/solutions`, `book/answers`에서 `verso/ToyJaxBook/`로 옮겼다.

## 기여 조건과 라이선스

이 저장소에 원고나 코드를 기여하면 같은 조건으로 제공하는 것으로 본다(inbound=outbound). 원고 산문·번역·문서는 [CC BY 4.0](../LICENSE-CC-BY-4.0.txt), Lean·Python·JavaScript·CSS·셸·워크플로 코드는 [Apache-2.0](../LICENSE)이다. 원고 안의 Lean 코드 블록은 두 라이선스 모두로 쓸 수 있다. 다른 저작물에서 문장·코드·그림을 가져올 때는 이 조합과 맞는지 PR에 출처와 이용 조건을 적고, 맞지 않으면 링크와 요약만 쓴다. 사이트의 모든 쪽 아래에 두 라이선스 고지가 붙고, 빌드는 두 전문을 사이트 루트에 싣는다(`verso/build_site.py`). 실습 ZIP은 코드(학습자 Lean 프로젝트·시작 파일·검사)만 담으므로 Apache-2.0 `LICENSE`만 함께 싣는다(`tools/practice-files.txt`). `verso/check_site.py`가 이 구성을 검사한다.

## 출처와 갱신

Lean 프로젝트는 `lean4-compiler-pilot`의 `6fcb42586f558e386cbdce9aff163f9da0dea553`에서 가져왔다. 템플릿은 `textbook-template` v0.7.1의 verso-translated 프로필이다. 정정 양식과 PR 양식의 기여 조건 문구는 `template-overrides.json`에 승인된 예외로 기록했고, `template-drift.yml`이 PR과 `main`에서 어긋남을 검사한다. 복사 당시 설정은 `.copier-answers.yml`, 관리 파일의 해시와 모드는 `.github/template-manifest.json`에 있다. [유지보수 AI 실행과 인용 검토](maintenance.md)
