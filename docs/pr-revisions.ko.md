# AI 제안 PR에 보완을 요청하는 방법

이 기능은 설정이 기본 브랜치 `main`에 병합된 뒤 사용할 수 있습니다. 저장소 소유자(Maokami)가 열린 **독자 제안 PR**(`[Reader feedback]`, 라벨 `reader proposal`)이나 **한국어 번역 PR**(`[Korean translation]`)에 요청하면 **Continuous PR revision**이 같은 PR에 수정 커밋을 추가합니다. 새 PR을 만들거나 승인·병합하지 않습니다. 사람이 만든 PR, 외부 fork PR, 다른 봇 PR은 대상이 아닙니다.

## 가장 간단한 방법: PR 댓글

PR의 **Conversation**에 새 댓글을 씁니다. 첫 줄을 `/revise`로 시작하고 바라는 변경을 구체적으로 적습니다.

```text
/revise 2장 C02-TRACE 힌트 2에서 평가 순서를 실제 eval 정의와 같게 고쳐 주세요.
영어와 한국어를 함께 맞추고 번역 지문 헤더도 갱신해 주세요.
```

댓글 작성이 요청입니다. 라벨이나 예약을 기다릴 필요가 없습니다. 일반 질문, 봇 댓글, 댓글 편집은 AI를 실행하지 않습니다. 요청을 바꾸거나 실패 뒤 다시 시도하려면 새 `/revise ...` 댓글을 씁니다.

## 줄별로 검토하는 방법

1. **Files changed**에서 해당 줄의 `+`를 눌러 의견을 씁니다.
2. **Start a review**로 의견을 모읍니다.
3. **Review changes → Request changes → Submit review**를 누릅니다.

현재 커밋에 대한 소유자의 Request changes 리뷰만 받습니다. Comment나 Approve 리뷰는 수정 요청이 아닙니다. 리뷰 본문이 비어 있어도 줄별 의견이 있으면 읽습니다. 검토 중 PR 커밋이 바뀌면 새 커밋을 확인한 뒤 다시 요청합니다.

## 요청 후 흐름과 관리자 역할

| 단계 | 자동 처리 | 관리자가 할 일 |
|---|---|---|
| 접수 | 요청자, 열린 PR, 같은 저장소의 봇 브랜치, 지원하는 PR 종류, 현재 head 확인 | 구체적인 수정 요청 제출 |
| 수정 | 관련 원고·리뷰를 읽고 같은 PR에 커밋, 수행한 검사와 남은 문제를 댓글 하나로 설명 | 기다림 |
| 검사 | **Reader feedback checks and decisions**가 최신 head를 PR CI와 같은 `sh tools/ci_verify.sh`로 검증해 commit status **Textbook verification**을 기록 | 최신 커밋의 초록색 확인 |
| 승인 | 자동 병합 없음 | 원고를 검토하고 **Merge pull request**. 번역 초안이면 먼저 **Ready for review** |
| 게시 | 병합 후 **Verify textbook**의 deploy job이 공개 사이트(Pages)에 게시 | #8 사실 댓글의 공개 사이트 행 또는 해당 문단 확인 |
| 거부 | 원래 의견과 결정 이력 보존 | 이유를 댓글로 쓰고 PR을 Close |

수정 커밋이 추가되면 다시 검토합니다. AI는 리뷰를 승인·해제하거나 대화 스레드를 해결 처리하지 않습니다.

## 허용 범위

AI가 바꿀 수 있는 파일은 영·한 장 원고(`verso/ToyJaxBook/Ch*.lean`, `verso/ToyJaxBook/Translations/Ch*.lean`), `verso/ToyJaxBook/Glossary.lean`, `verso/term-evidence.json`, `feedback/reviews/*.json`뿐입니다. `pilot/checks/**`와 실습 시작 파일(`pilot/exercises/**/*.lean`), 학습자 모듈, 테스트, 워크플로, 의존성, 비밀값은 바꿀 수 없습니다. 이런 수정이 필요하면 AI는 그 이유를 댓글로 남기고 사람이 처리합니다.

## 막혔을 때

- **Actions → Continuous PR revision**에서 `pre_activation`은 접수와 용량 판단, `agent`는 실제 AI 작업, `safe_outputs`는 커밋 게시 결과입니다. 실행 전체가 초록색이어도 AI가 생략됐을 수 있으므로 단계와 요약을 확인합니다.
- `TEXTBOOK_AI_MODE`가 `auto`가 아니거나 `ANTHROPIC_API_KEY`가 없으면 AI 호출 전에 멈추고 이유를 작업 요약에 남깁니다.
- PR head가 바뀌었거나 push가 실패했으면 성공으로 간주하지 않습니다. 최신 커밋을 확인하고 새 댓글로 다시 요청합니다.

실행 상한은 sonnet, 25분, 40턴, 주 세션 USD 0.70, `max-ai-credits` 70(위협 검사 10 별도)입니다. 별도 위협 검사와 Actions 비용까지 합친 총비용 상한은 아닙니다. 요청마다 소유자가 명시하므로 하루 자동 상한은 없습니다.
