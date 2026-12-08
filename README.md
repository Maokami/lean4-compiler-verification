# Lean 4와 컴파일러 검증 · Lean 4 and Compiler Verification

[한국어판](https://maokami.github.io/lean4-compiler-verification-public/ko/) · [English edition](https://maokami.github.io/lean4-compiler-verification-public/)

[1장 시작하기](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-01/index.html) · [Start Chapter 1](https://maokami.github.io/lean4-compiler-verification-public/chapter-01/index.html)

작은 텐서 언어 Toy JAX에서 두 행렬을 더할 때, 최적화와 컴파일을 거친 프로그램도 같은 값이나 같은 오류를 낼까? 공개된 교재는 여섯 장에 걸쳐 Lean 4로 식의 의미를 정의하고, 최적화 함수를 작성한 뒤, 생성한 명령을 실행해 원래 식과 결과가 같음을 증명한다.

Build a small tensor language, write an optimizer and a compiler, and prove that the compiled program preserves both values and errors. Start by running a Lean expression in Chapter 1. In the published edition each of the six chapters pairs the compiler example with an independent workshop.

## 장 구성 · Chapters

공개 사이트(위 링크)와 실습 ZIP은 현행판 여섯 장이다. 영어 원고 `verso/ToyJaxBook/ChNN.lean`이 정본이고 한국어판은 그 번역이다.

| 장 | 현행판 · Published edition |
|---|---|
| 1 | 값, 타입, 증명 · Values, Types and Proofs |
| 2 | 생성자, 함수, 오류 · Constructors, functions and errors |
| 3 | 구조적 귀납 · Structural induction |
| 4 | 의미를 보존하는 재작성 · Rewriting under a semantic invariant |
| 5 | Except로 실행 이어가기 · Sequencing with Except |
| 6 | 정확성 정리 합성 · Composing correctness theorems |

저장소의 [`redesign/`](redesign/README.md)에는 같은 질문을 두 부 다섯 장으로 다시 쓴 개편판 한국어 원고가 있다. 한 식 $T(T(x+⟨B⟩))$를 따라가며 1장 행렬 식과 값, 2장 첫 오류의 평가, 3장 최적화와 의미 동치(제1부 식의 의미), 4장 스택 기계와 명령열, 5장 코드 생성의 정확성(제2부 기계로 옮기기)을 다룬다. 개편판은 공개 사이트와 실습 ZIP에 들어가지 않으며, 저장소 checkout에서 직접 빌드하고 렌더해 읽는다. 장별 목표, 원전, 시작 명령은 [개편판 안내](docs/curriculum.ko.md)에 있다.

The repository also holds a five-chapter Korean redesign in [`redesign/`](redesign/README.md). It is not part of the public site or the practice ZIP; build and render it from a checkout as described in [docs/curriculum.ko.md](docs/curriculum.ko.md).

## 읽을 사람 · Who it is for

Lean 4로 프로그램의 성질을 직접 증명해 보고 싶은 독자를 위한 책이다. 1장은 첫 Lean 파일을 실행하는 데서 시작하므로 Lean을 처음 쓰는 독자도 따라올 수 있다. 명세와 증명을 먼저 연습하고 싶다면 [명세와 증명의 기초편](https://maokami.github.io/lean4-dependent-types/)을 함께 볼 수 있다(선택).

For readers who want to prove properties of programs in Lean 4. Chapter 1 starts by running a first Lean file, so no prior Lean experience is assumed. The [Lean 4 workbook on specifications and proofs](https://maokami.github.io/lean4-dependent-types/) is optional preparation.

## 읽는 법 · How to read

- 각 장은 개념을 소개한 바로 뒤에 그 개념을 연습하는 과제를 둔다. 힌트는 과제 아래에 접혀 있고 풀이는 장 끝에 모았다.
- 영어판이 정본이다. 한국어판은 장별로 번역을 검토해 공개하며, 번역을 기다리는 장은 영어판으로 안내한다. 전문 용어는 [영한 용어집](https://maokami.github.io/lean4-compiler-verification-public/glossary/index.html)에서 찾는다.
- 아래 실습으로 시작 파일과 검사기를 자기 컴퓨터에서 실행한다. 본문의 정의, 예, 기대 출력과 증명은 교재를 빌드할 때 Lean이 모두 검사한다.

Each chapter places exercises right after the idea they practise; hints fold under each exercise and solutions close the chapter. The English edition is canonical; Korean chapters are published after translation review. Use the [glossary](https://maokami.github.io/lean4-compiler-verification-public/glossary/index.html) for Korean terms.

## 질문과 정정 · Questions and corrections

- [질문하기 · Ask a question](https://github.com/Maokami/lean4-compiler-verification/discussions/categories/q-a): GitHub Discussions Q&A. 장 페이지 끝 「질문과 의견」의 「독자 질문과 토론」에서 그 장의 질문과 장 토론을 읽고 답할 수 있다.
- 장 페이지 끝 「질문과 의견」에서 문단을 골라 질문이나 정정 제안을 쓴다. 사이트 접수가 켜져 있으면 GitHub 계정 없이 보낼 수 있다. Choose a passage in the chapter's "Questions and feedback" panel to ask or suggest a correction, without a GitHub account when site intake is on.
- [정정 제안 · Suggest a correction](https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md): GitHub 이슈 양식. 접수된 정정은 [독자 의견에서 교재 개정까지](docs/feedback-maintenance.ko.md)의 절차로 검토한다.
- 직접 고치려면 [빌드·검증과 교정 안내](docs/contributing.md)를 따라 PR을 연다. To fix it yourself, follow the contributing guide and open a pull request.

## 실습 · Practice

1. [실습 ZIP](https://maokami.github.io/lean4-compiler-verification-public/practice.zip)을 빈 폴더에 푼다. Extract the practice ZIP, or use a repository checkout. Both contain the same Lean project under `pilot/`.
2. [Lean 설치](https://lean-lang.org/install/) 후 터미널에서 아래 명령을 실행한다. With elan installed, run the following to evaluate your first expression with the project's pinned Lean version.

   ```sh
   cd pilot
   lean Chapter01/First.lean
   ```

3. 첫 출력은 `5`다. [장별 실습 안내](pilot/README.md)에서 시작 파일을 고르고 Python 3으로 제출을 검사한다. Public readers can use the [실습 파일](https://maokami.github.io/lean4-compiler-verification-public/ko/practice/index.html) or [practice files](https://maokami.github.io/lean4-compiler-verification-public/practice/index.html) page with the commands in each chapter.

교재 주소는 `chapter-NN/index.html`(영어), `ko/chapter-NN/index.html`(한국어), `practice/index.html`이다. 이전 주소(`chapter01-ko.html`, `hints01-en.html`, `solutions01-en.html`, `index-ko.html`, `practice-ko.html` 등)는 더 이상 제공하지 않는다. 힌트와 풀이는 각 장 페이지 안에 있다.

## 교재 제작 · Contributing

원고는 [Verso](verso/README.md)로 쓴다. 영어 장은 `verso/ToyJaxBook/ChNN.lean`, 한국어 장은 `verso/ToyJaxBook/Translations/ChNN.lean`, 학습자 프로젝트는 [`pilot/`](pilot/README.md)이다. 저장소 checkout에서 elan, Python 3, Node 22.13 이상으로 실행한다.

```sh
sh tools/verify.sh                                  # 전체 검증 (CI의 Textbook verification과 같다)
sh tools/verify.sh --automation-only                # Lean 빌드 없이 Python·Node 검사만
python3 verso/build_site.py --out /tmp/toyjax-site  # 미리보기 (GitHub 정정 양식 포함)
python3 tools/release_site.py build /tmp/toyjax-public && python3 tools/release_site.py verify /tmp/toyjax-public
```

[빌드·검증과 교정 안내](docs/contributing.md) · [Verso 원고와 번역](verso/README.md) · [유지보수 자동화 / Maintenance](docs/maintenance.md)

## 라이선스 · License

본문은 [CC BY 4.0](LICENSE-CC-BY-4.0.txt), 코드는 [Apache-2.0](LICENSE)이다. 본문은 `verso/ToyJaxBook/` 원고(영어 `ChNN.lean`, 한국어 `Translations/`, `Glossary.lean`, `Licenses.lean`, `Translations/home.html`)의 산문과 `docs/`, `README.md`, `pilot/README.md` 같은 문서다. 코드는 `pilot/`의 학습자 프로젝트·시작 파일·검사, 원고 안의 Lean 코드 블록(두 라이선스 중 하나를 골라 쓸 수 있다), `verso/`의 Python·Lean 확장·`static/`, `tools/`, `tests/`, `.github/`의 워크플로와 스크립트다. 생성 사이트에 실리는 Verso의 제3자 라이브러리는 각자의 라이선스를 따르며 사이트의 [Licenses](https://maokami.github.io/lean4-compiler-verification-public/licenses/index.html) 쪽에 고지한다. 기여는 같은 조건(inbound=outbound)으로 받는다: 본문 기여는 CC BY 4.0, 코드 기여는 Apache-2.0으로 제공하는 것으로 본다. The text is licensed under CC BY 4.0 and the code under Apache-2.0; contributions are accepted under the same terms.
