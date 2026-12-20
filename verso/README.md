# Lean 4 and Compiler Verification · Verso 원고

영어 원고는 서문 `ToyJaxBook/Preface.lean`과 `ToyJaxBook/Ch00.lean`부터 `ToyJaxBook/Ch10.lean`까지 열한 장이다(0장 Lean 4 도구 상자, 제1부 1–5장, 제2부 6–7장, 제3부 8–10장, 67개 실습, 63개 용어). 서문과 0장은 번호 없는 장(`number := false`)이고, 0장 제목의 「0.」·「0장」과 절 번호는 원고에 직접 쓴다. [루트 문서](ToyJaxBook.lean)가 장·용어집의 순서와 홈에 보일 서문 첫 두 문장을 정한다. 한국어 원고는 `ToyJaxBook/Translations/Preface.lean`과 `ToyJaxBook/Translations/ChNN.lean`, 홈의 한국어 두 문장은 `ToyJaxBook/Translations/home.html`이다. 절의 의미 태그(예: `evaluation-rules`), 과제 `CNN-X`, 풀이 `sol-CNN-X`는 `chapter-NN/index.html` 안의 위치를 가리킨다.

## 빌드

Lean과 Verso 버전은 [lean-toolchain](lean-toolchain)과 [lake-manifest.json](lake-manifest.json)에 고정했다. 저장소 루트에서 실행한다.

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd verso && lake build ToyJaxBook.Ch03 ToyJaxBook.Translations.Ch03)
python3 verso/build_site.py --out /tmp/toyjax-site
```

첫 명령은 3장 원고와 번역의 Lean 블록·기대 출력을 검사한다. 두 번째 명령은 새 디렉터리(이미 있으면 실패)에 사이트 전체를 만든다. 임시 디렉터리에서 생성하고 `check_site.py` 검사를 통과한 뒤에만 이름을 바꾸므로 실패한 빌드는 출력을 남기지 않는다.

| 옵션·환경 변수 | 뜻 |
|---|---|
| `--public` 또는 `TOYJAX_PUBLIC=1` | 공개판용. 의견 초안은 사이트 접수(변수가 있을 때)로 보내거나 이 기기에서 복사한다. 없으면 초안이 저장소의 교정 이슈 양식을 연다. |
| `--site-url URL` | 문단 링크에 쓰는 사이트 루트. 기본값은 공개 사이트 주소다. |
| `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY` | 둘 다 있으면 장 페이지가 Turnstile 확인 뒤 접수 Worker로 의견을 보낸다([계약](../docs/reader-intake.ko.md)). 하나라도 비면 끈다. 형식이 틀리면 빌드가 실패한다. |

영어판은 `lake exe textbook`(`Main.lean`)으로 렌더링한다. Lean 4.36의 `lean --run`은 MD4Lean 네이티브 심볼을 찾지 못하므로, 한국어판 드라이버는 `lake query MD4Lean:shared`의 공유 라이브러리를 `--load-dynlib`로 불러 실행한다.

## 출력

| 경로 | 내용 |
|---|---|
| `index.html`, `ko/index.html` | 영어·한국어 첫 화면(서문과 차례) |
| `chapter-NN/index.html`, `ko/chapter-NN/index.html` | 장. 번역이 현재가 아니면 한국어 쪽은 같은 위치의 영어 원문으로 안내하는 대기 페이지 |
| `chapter-NN/reader-location.json`, `ko/chapter-NN/reader-location.json` | 접수 Worker가 확인하는 리비전과 문단·절 ID 목록(본문이 있는 장만) |
| `glossary/index.html` | 영한 용어집(영어판에만) |
| `practice/index.html`, `ko/practice/index.html`, `practice.zip`, `pilot/…` | 실습 파일 목록, 결정적 ZIP, [`tools/practice-files.txt`](../tools/practice-files.txt)의 파일 |
| `ko/search-passages.json`, `ko/terms.json` | 한국어 본문 검색 자료, 용어 데이터 |
| `static/` | `reader.*`(탐색·힌트 인쇄), `feedback.*`(장 끝 「질문과 의견」: 질문·정정 초안과 접수), `korean-search.js`, `workbook*`(템플릿 v0.7.1 Lean 실습 화면) |
| `workbooks/chapter-NN/` | 과제마다 시작 파일 `CNN-X.lean`, 공식 Playground용 `CNN-X.standalone.lean`, 판별 설명 `CNN-X.en.json`·`CNN-X.ko.json` |
| `release.json` | `source_commit`, `lean_version`, 모든 파일의 SHA-256. 모든 HTML에 `<meta name="book-source-commit">`가 같은 커밋으로 들어간다. |

생성된 사이트만 다시 검사하려면 `python3 verso/check_site.py <디렉터리>`를 실행한다.

## 브라우저 실습

각 과제 절의 시작 명령 아래에 템플릿 v0.7.1의 실습 화면(`data-workbook-descriptor`)이 붙는다([workbooks.py](workbooks.py)). 「실습 시작」은 운영 Playground의 `ToyJaxBook` 프로젝트에서 `pilot/exercises/NN/CNN-X.lean`을 그대로 연다. 풀이는 교재·판·장·과제·revision별로 이 브라우저에 자동 저장되고, 저장 전에 떠나면 경고하며, 「초기 코드로 되돌리기」와 새 탭 실습이 같은 저장소를 쓴다. revision은 `pilot/lean-toolchain`, 시작 파일, 0장부터 그 장까지의 학습자 모듈(`pilot/ChapterKK.lean`, `pilot/ChapterKK/**/*.lean`)의 해시다. 따라서 시작 파일, Lean 버전, 그 장 이하의 Core 중 하나라도 바뀌면 새 초기 코드로 시작한다. 예를 들어 장별 PR이 Core 선언 이름을 바꾸면 그 장과 뒤 장에 새 revision이 나온다. 이전 풀이는 새 Core에 그대로 복원되지 않고 「저장한 풀이 및 이전 revision」에서 가져올 수 있다. 공식 Playground 링크의 프로젝트(`lean-vX.Y.Z`)는 `pilot/lean-toolchain`에서 정한다. `check_site.py`는 공개된 `pilot/`로 revision과 이 프로젝트를 다시 계산해 설명 JSON과 대조한다.

편집기 주소와 프로젝트 이름, 공식 Playground 프로젝트는 [workbooks.json](workbooks.json)에 둔다. 운영 Playground는 교재 `main`의 `pilot/` 모듈(`Chapter00`–`Chapter10`)을 제공하고, 허용 origin은 `https://maokami.github.io`뿐이다. 공식 Playground 링크는 0장부터 그 장까지의 `pilot/ChapterNN/Core.lean`을 앞에 붙인 시작 코드만 보내며 자동 저장이 없다. `python3 tests/lean/check_workbooks.py`가 이 시작 코드를 표준 Lean만으로 검사한다.

## 번역

```sh
python3 verso/translation.py --queue      # 갱신 대기, 미번역 장
python3 verso/translation.py --chapter 2  # 지문 헤더 두 줄과 관련 용어 (0장은 --chapter 0)
python3 verso/translation.py --preface    # 서문의 지문 헤더 두 줄
python3 verso/translation.py --check 2    # 한 장의 대응 검사
python3 verso/translation.py              # 현재 장 전체와 서문 지문 검사
```

한국어 원고의 첫 두 줄 `-- English SHA-256`, `-- Terminology SHA-256`이 현재 영어 원고와 [용어집](ToyJaxBook/Glossary.lean)·[용어 정책](term-evidence.json)에 맞을 때만 한국어 장을 게시한다. 헤더가 없는 원고는 갱신 대기로 다루며, 기본 실행은 헤더 누락을 오류로 보고한다. 대응 검사는 문단·목록·제목 단위 수, Verso 구조 줄(`import`·`open`·`%%%`·태그·`:::`), 코드 블록(Lean·`leanOutput`·셸)과 수식·링크 목적지, 인라인 코드, 과제 ID, 점으로 이은 버전·절 번호, 한국어 문장 존재, 용어집 금지어를 비교한다. 한국어 장은 `import ToyJaxBook.ChMM` 대신 `import ToyJaxBook.Translations.ChMM`을 쓴다. 인라인 코드는 영어 단위의 것을 모두 담아야 하고, 같은 장의 영어에 나온 코드만 더 쓸 수 있다. `` `Copy-Item source destination` ``은 `` `Copy-Item 원본 사본` ``으로 옮길 수 있다.

영어 서문 `Preface.lean`을 고치면 한국어 서문을 대조하고 `--preface`가 출력한 두 줄로 `Translations/Preface.lean`의 첫 두 줄을 바꾼다. 지문이 맞지 않는 동안 한국어판 서문은 장처럼 영어 원문으로 안내하는 대기 페이지가 된다. 홈에 보이는 두 문장(`ToyJaxBook.lean`의 `#doc`부터 첫 `{include}` 전까지)을 고치면 `python3 verso/translation.py --home-stamp`의 주석으로 `home.html` 첫 줄을 바꾼다.

용어 근거(`evidence`)는 이 교재에서 선택이다. 금지 변형은 기존 한국어 원고가 한 가지 표기만 쓰는 용어에만 둔다.

## 테스트

```sh
python3 -m unittest discover -s verso/tests
```
