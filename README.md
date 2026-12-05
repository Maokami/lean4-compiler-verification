# 정적 HTML 교재

`book/index.html`을 편집한 뒤 커밋한다. Git checkout에서 다음 명령으로 관리 양식과 독자용 산출물을 확인한다. 빌드 출력에는 새 경로를 사용한다.

```sh
python3 .github/check_template_drift.py --strict
python3 tools/build_book.py --out site
```

저장소 Settings → Pages에서 Source를 GitHub Actions로 설정하고, github-pages 환경에서 기본 브랜치 배포를 허용한다. PR에서는 검사와 빌드가 실행된다. 기본 브랜치에 병합하면 같은 실행에서 배포하고 독자 URL의 본문과 release.json의 커밋을 확인한다.

잘못된 원고를 게시했으면 해당 원고 변경을 git revert로 되돌리는 PR을 열고 검사 후 병합한다. 새 배포의 서빙 검사와 독자 URL을 확인한다.
