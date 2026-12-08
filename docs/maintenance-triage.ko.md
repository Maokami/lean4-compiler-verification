# Issue·PR 정리 현황

**Continuous issue and PR triage**는 [관리자용 현황 Issue #8](https://github.com/Maokami/lean4-compiler-verification/issues/8) `[Maintenance] 교재 운영 현황`의 본문 하나를 갱신합니다. 교재 수정안을 만드는 **Continuous reader feedback**이나 장을 검토하는 **Continuous chapter review**와 역할이 다릅니다. 이 기능은 설정이 기본 브랜치 `main`에 병합된 뒤에만 동작합니다.

**Refresh repository status**는 같은 Issue의 **자동 현황 · AI 없이 갱신** 댓글 하나를 유지합니다. AI 키나 잔액이 없어도 동작하며 다음을 GitHub API와 기본 브랜치로 확인합니다.

- 열린 Issue와 PR, PR 현재 head의 **Textbook verification** 결과(커밋 상태와 체크 실행을 함께 조회)
- 장별 한국어판 지문 상태(`verso/translation.py`의 `state()`, 가져올 수 없으면 헤더만 읽어 원문 지문 비교)
- 최근 Claude 장 검토 입력 키와 날짜, 최근 로컬 Qwen 검토 결과의 실행 링크
- 두 주간 검토의 이번 주 실행 여부, 마지막 예약 실행 시각, 누락 표시
- 공개 사이트가 제공하는 `release.json`의 `source_commit`과 `main` HEAD의 일치 여부
- 최근 병합 PR

Issue·댓글·PR 사건, 지정 워크플로의 완료, 6시간마다 43분 예약에서 갱신합니다. 내용이 같으면 댓글을 다시 쓰지 않습니다. #8 자체의 사건은 건너뜁니다. 예약 실행은 지연되거나 누락될 수 있습니다.

## AI 정리는 언제 실행하나요?

- 사람이 Issue를 만들거나 수정·재개·종료하거나 라벨을 바꿀 때, Issue/PR 대화 댓글을 작성·수정·삭제할 때
- 사람이 PR을 열거나 다시 열거나 닫거나 초안과 검토 가능 상태를 바꿀 때. **Queue maintenance after PR changes**가 사건의 `sender.type`이 `User`일 때만 triage를 dispatch합니다.
- 관리자가 **Run workflow**를 누를 때

봇의 Issue·댓글·PR 사건, 다른 워크플로의 완료, 예약은 AI 정리를 시작하지 않습니다. PL 교재에서 자동 사건으로 시작한 triage가 AI 비용의 78%였기 때문입니다(PL #101). 시간에 따른 변화는 위의 사실 댓글이 보여 줍니다.

연속 사건은 60초 기다려 모으고 한 번에 하나만 실행합니다. 열린 항목의 내용·댓글·리뷰·현재 커밋 검사, 최근 닫힌 PR 20개, 운영 문서 두 개(`docs/feedback-maintenance.ko.md`, 이 문서)가 그대로라면 AI를 호출하지 않습니다. 이 판단은 현황 본문의 `[검토 기록](…#maintenance-snapshot-<키>)` 링크로 합니다.

## 관리자는 어떻게 결정하나요?

현황의 링크로 원래 글을 열어 근거를 확인한 뒤 **Close/Reopen** 또는 **Merge**를 선택합니다. 현황의 체크 표시나 AI 권고만으로 작업이 실행되지는 않습니다. AI는 원래 Issue·PR을 닫거나 병합하지 않고 라벨·담당자·원고를 바꾸지 않습니다. 쓰기는 #8 본문 교체 한 번뿐입니다. 본문은 다음 실행에서 교체되므로 관리자 메모는 댓글에 남깁니다.

#8을 Close하면 AI 갱신과 사실 댓글 갱신이 멈춥니다. Reopen 후 **Continuous issue and PR triage → Run workflow**로 재개합니다.

## 검증과 비용

- AI 작업은 읽기 전용 GitHub 도구만 쓰고 PR 코드를 내려받거나 실행하지 않습니다. 셸과 파일 편집은 꺼져 있습니다.
- sonnet, 주 세션 USD 0.20, 16턴, 10분, `max-ai-credits` 20. UTC 하루 자동 실행 2회이며 사람의 Run workflow는 제외합니다. 위협 검사(Haiku)와 Actions 사용 시간은 별도입니다.
- AI 작업이 실제로 실행되면 **Verify maintenance dashboard publication**이 #8 본문에 그 실행의 검토 기록 링크가 있는지 확인합니다. 갱신이 빠지면 원래 실행이 초록색이어도 이 검사가 실패합니다.
- 자동 검사 성공은 수학적·편집상 승인이 아닙니다. 병합만으로 게시 완료를 뜻하지 않으며, 게시 여부는 사실 댓글의 공개 사이트 행으로 확인합니다.

## GitHub App(선택)

`TEXTBOOK_APP_CLIENT_ID`(variable)와 `TEXTBOOK_APP_PRIVATE_KEY`(secret)가 있으면 PR 사건의 triage 요청에 PL 교재와 함께 쓰는 App `maokami-pl-textbook`의 토큰(이 저장소 범위)을 쓰고, 발급된 App의 slug가 `scripts/automation_common.py`의 `APP_SLUG`와 같은지 확인합니다. 없으면 기본 Actions 토큰으로 요청합니다. 설정은 [교재 유지보수](maintenance.md#최초-설정-소유자-작업)에 있습니다.
