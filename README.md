# Lean 4로 만드는 Toy JAX · An expression compiler

[한국어·영어 교재와 장별 실습 / Read chapters 1–6 and try the exercises](pilot/README.md)

Lean 4.36.0에서 행렬, 텐서 식, 귀납, 이중 전치 제거, 스택 VM을 거쳐 식 컴파일러의 정확성을 증명한다. 한영 HTML은 `pilot/render/`에서 로컬로 열 수 있다.

## 판본과 검증

`textbook-template` v0.2.0 (`a74e6fea649fe1ba2fbbfb9424d6dbf2ba033945`)의 `release.py init`과 `static-pages` 프로필로 생성했다. 생성 답은 `.copier-answers.yml`, 관리 파일의 SHA-256과 모드는 `.github/template-manifest.json`에 있다. 교재 소유 빌드와 워크플로는 아래의 비공개 검증 경로를 사용한다.

`lean4-compiler-pilot`의 `6fcb42586f558e386cbdce9aff163f9da0dea553`에서 `pilot/` 경로 그대로 1–6장의 Lean 파일, 실습·풀이·검사, 한영 원고·힌트·렌더, 기대 출력을 이관했다. elan과 Python 3이 있는 checkout에서 실행한다.

```sh
python3 .github/check_template_drift.py --strict
sh pilot/verify.sh
```

전체 검증은 고정 Lean 빌드, 13개 풀이, 독자 제출의 성공·실패 사례, 정리 공리 의존성, 양 언어의 인용 순서를 검사한다. 누적 렌더가 보관된 HTML 12개와 바이트 단위로 같은지 확인하고, 변이 후보가 기존 결과를 덮어쓰거나 새 결과를 남기면 실패한다. 정상 후보만 따로 만들려면 `python3 pilot/build_book.py --out site`를 새 출력 경로에서 실행한다.
