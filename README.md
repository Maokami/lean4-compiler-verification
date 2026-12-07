# Lean 4와 컴파일러 검증 · Lean 4 and Compiler Verification

[한국어판](https://maokami.github.io/lean4-compiler-verification-public/ko/) · [English edition](https://maokami.github.io/lean4-compiler-verification-public/)

[1장 시작하기](https://maokami.github.io/lean4-compiler-verification-public/ko/chapter-01/index.html) · [Start Chapter 1](https://maokami.github.io/lean4-compiler-verification-public/chapter-01/index.html)

작은 텐서 언어 Toy JAX에서 두 행렬을 더할 때, 최적화와 컴파일을 거친 프로그램도 같은 값이나 같은 오류를 낼까? 여섯 장에 걸쳐 Lean 4로 식의 의미를 정의하고, 최적화 함수를 작성한 뒤, 생성한 명령을 실행해 원래 식과 결과가 같음을 증명한다.

Build a small tensor language, write an optimizer and a compiler, and prove that the compiled program preserves both values and errors. Start by running a Lean expression in Chapter 1. Each chapter pairs the compiler example with an independent workshop.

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

원고는 [Verso](verso/README.md)로 쓴다. 영어 장은 `verso/ToyJaxBook/ChNN.lean`, 한국어 장은 `verso/ToyJaxBook/Translations/ChNN.lean`, 학습자 프로젝트는 [`pilot/`](pilot/README.md)이다. private 저장소 checkout에서 elan, Python 3, Node 22.13 이상으로 실행한다.

```sh
sh tools/verify.sh                                  # 전체 검증 (CI의 Textbook verification과 같다)
sh tools/verify.sh --automation-only                # Lean 빌드 없이 Python·Node 검사만
python3 verso/build_site.py --out /tmp/toyjax-site  # 미리보기 (private 정정 양식 포함)
python3 tools/release_site.py build /tmp/toyjax-public && python3 tools/release_site.py verify /tmp/toyjax-public
```

[빌드·검증과 교정 안내](docs/contributing.md) · [Verso 원고와 번역](verso/README.md) · [유지보수 자동화 / Maintenance](docs/maintenance.md)

## 라이선스 · License

본문은 [CC BY 4.0](LICENSE-CC-BY-4.0.txt), 코드는 [Apache-2.0](LICENSE)이다. 본문은 `verso/ToyJaxBook/` 원고(영어 `ChNN.lean`, 한국어 `Translations/`, `Glossary.lean`, `Licenses.lean`, `Translations/home.html`)의 산문과 `docs/`, `README.md`, `pilot/README.md` 같은 문서다. 코드는 `pilot/`의 학습자 프로젝트·시작 파일·검사, 원고 안의 Lean 코드 블록(두 라이선스 중 하나를 골라 쓸 수 있다), `verso/`의 Python·Lean 확장·`static/`, `tools/`, `tests/`, `.github/`의 워크플로와 스크립트다. 생성 사이트에 실리는 Verso의 제3자 라이브러리는 각자의 라이선스를 따르며 사이트의 [Licenses](https://maokami.github.io/lean4-compiler-verification-public/licenses/index.html) 쪽에 고지한다. 기여는 같은 조건(inbound=outbound)으로 받는다: 본문 기여는 CC BY 4.0, 코드 기여는 Apache-2.0으로 제공하는 것으로 본다. The text is licensed under CC BY 4.0 and the code under Apache-2.0; contributions are accepted under the same terms.
