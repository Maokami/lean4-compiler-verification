"""Maintain one factual dashboard comment without an AI key or PR checkout.

The comment lists facts that GitHub and the default branch can prove: open
issues and pull requests with the `Textbook verification` result at their head,
the Korean translation state of each chapter, the latest chapter reviews, whether
this week's scheduled reviews ran, and whether the public site serves main.
It is rewritten only when those facts change.
"""
from datetime import datetime, timedelta, timezone
import hashlib
import html
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.error import URLError
from urllib.request import Request, urlopen

from automation_common import (BASE, CHAPTERS, DASHBOARD, DASHBOARD_TITLE, PUBLIC_RELEASE_URL, REPO, ROOT,
                               TRANSLATION, VERIFICATION_CONTEXT, api, digest, korean_time, pages, rotation_week,
                               timestamp, week_start)
from maintenance_intake import head_checks, textbook_result

MARKER = '<!-- maintenance-live-status -->'
SNAPSHOT = '<!-- maintenance-live-snapshot: {} -->'
# Weekly scheduled reviews: (workflow file, display name). Both put "· auto" in
# their run name when they follow the weekly rotation.
WEEKLY = (('maintenance.yml', 'Chapter maintenance (Qwen, 로컬 모델)'),
          ('chapter-review.lock.yml', 'Continuous chapter review (Claude)'))
AUTO_SUFFIX = ' · auto'
# The reconciler dispatches a missed weekly run after this point of the rotation week:
# Tuesday 12:00 UTC, after the last scheduled slot (Tuesday 07:53) and a delay allowance.
WEEKLY_DEADLINE = timedelta(days=2, hours=12)
# Reconciler dispatches per rotation week and the wait between them.
RECONCILE_LIMIT = 2
RECONCILE_RETRY_AFTER = timedelta(hours=24)
# Producers by workflow file. A completed run's workflow_run.name carries its
# run-name (chapter maintenance, chapter review and the reader follow-up set one),
# so only the path identifies the workflow (template v0.5.1, actions/runner#4141).
PRODUCER_PATHS = {f'.github/workflows/{name}' for name in (
    'book.yml', 'maintenance.yml', 'chapter-review.lock.yml', 'reader-feedback.lock.yml',
    'korean-translation.lock.yml', 'maintenance-triage.lock.yml', 'reader-feedback-followup.yml',
    'pages-audit.yml')}
PR_ACTIVITY = '.github/workflows/pr-activity.yml'
STATES = {'pending': '대기 중', 'queued': '대기 중', 'waiting': '대기 중', 'in_progress': '진행 중',
          'success': '성공', 'failure': '실패', 'cancelled': '취소', 'skipped': '생략', 'timed_out': '시간 초과'}


def qualifies(name, event):
    if name in ('schedule', 'workflow_dispatch'):
        return True
    if name == 'workflow_run':
        run = event.get('workflow_run', {})
        # PR activity carries pull request events, forks included. The dashboard reads
        # only the GitHub API, so the PR's own run is just a wake-up signal.
        if run.get('path') == PR_ACTIVITY and run.get('event') == 'pull_request':
            return True
        return (run.get('path') in PRODUCER_PATHS
                and (run.get('head_repository') or {}).get('full_name') == REPO)
    if name in ('issues', 'issue_comment'):
        return event.get('issue', {}).get('number') != DASHBOARD
    return False


def cell(value):
    # Reader titles are display data, never Markdown links, mentions or HTML.
    return (html.escape(str(value)).replace('\n', ' ').replace('\r', ' ').replace('|', '&#124;')
            .replace('@', '&#64;').replace('[', '&#91;').replace(']', '&#93;').replace('`', '&#96;'))


HEADER = re.compile(r'-- English SHA-256: ([0-9a-f]{64})\n-- Terminology SHA-256: ([0-9a-f]{64})\n')


def translation_states():
    """Use verso/translation.py when it imports; otherwise read the headers only."""
    try:
        sys.path.insert(0, str(ROOT / 'verso'))
        import translation
        return {chapter: translation.state(int(chapter)) for chapter in CHAPTERS}, 'translation.py'
    except Exception:  # noqa: BLE001 - any failure falls back to the header check below.
        pass
    states = {}
    for chapter in CHAPTERS:
        english = ROOT / f'verso/ToyJaxBook/Ch{chapter}.lean'
        korean = ROOT / TRANSLATION.format(chapter)
        if not korean.is_file():
            states[chapter] = 'missing'
            continue
        found = HEADER.match(korean.read_text())
        if not found or not english.is_file():
            states[chapter] = 'unknown'
        else:
            # Without translation.py the terminology fingerprint cannot be recomputed.
            same = found[1] == hashlib.sha256(english.read_text().encode()).hexdigest()
            states[chapter] = 'english-current' if same else 'stale'
    return states, 'header'


def latest_artifact(prefix):
    for artifact in api(f'repos/{REPO}/actions/artifacts?per_page=100')['artifacts']:
        if artifact['name'].startswith(prefix) and not artifact['expired'] \
                and (artifact.get('workflow_run') or {}).get('head_branch') == BASE:
            return {'name': artifact['name'], 'created_at': artifact['created_at'],
                    'run': artifact['workflow_run']['id']}
    return None


def agent_result(run_id):
    jobs = api(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    agent = next((j for j in jobs if j['name'] == 'agent'), None)
    return (agent.get('conclusion') or agent['status']) if agent else 'not-created'


WEEK_HISTORY_PAGES = 20


def week_history(workflow, start):
    """Every default-branch run of the workflow created since the rotation week began."""
    runs = []
    for page in range(1, WEEK_HISTORY_PAGES + 1):
        batch = api(f'repos/{REPO}/actions/workflows/{workflow}/runs?branch={BASE}'
                    f'&created=%3E%3D{start.date().isoformat()}&per_page=100&page={page}')['workflow_runs']
        runs += batch
        if len(batch) < 100:
            return runs
    raise ValueError(f'{workflow}: more than {WEEK_HISTORY_PAGES * 100} runs this week')


def weekly_runs(workflow, now):
    """This week's rotation runs and the most recent scheduled run of one workflow."""
    start = week_start(rotation_week(now))
    try:
        runs = week_history(workflow, start)
    except subprocess.CalledProcessError as error:
        if 'HTTP 404' not in (error.stderr or ''):
            raise
        # The workflow file is not on the default branch yet.
        return {'week_start': start.date().isoformat(), 'installed': False, 'ran': False, 'pending': False,
                'reconciled': False, 'dispatches': 0, 'runs': [], 'last_schedule': None, 'overdue': False}
    this_week = [r for r in runs if timestamp(r['created_at']) >= start
                 and (r.get('display_title') or '').endswith(AUTO_SUFFIX)]
    schedules = api(f'repos/{REPO}/actions/workflows/{workflow}/runs?branch={BASE}&event=schedule&per_page=1')
    last_schedule = next(iter(schedules['workflow_runs']), None)
    # Queued or running rotation runs are pending, not reviews. A completed run that
    # held before the model (no key, budget, failure hold) is not a review either.
    pending = any(r['status'] != 'completed' for r in this_week)
    ran = any(r['status'] == 'completed' and reviewed_run(workflow, r) for r in this_week)
    dispatches = [r for r in this_week if r['event'] == 'workflow_dispatch'
                  and (r.get('actor') or {}).get('login') == 'github-actions[bot]']
    latest = max((timestamp(r['created_at']) for r in dispatches), default=None)
    # Another request waits a day after an ineffective one, at most RECONCILE_LIMIT a week.
    reconciled = len(dispatches) >= RECONCILE_LIMIT or (latest is not None and now < latest + RECONCILE_RETRY_AFTER)
    return {'week_start': start.date().isoformat(), 'installed': True, 'ran': ran, 'pending': pending,
            'reconciled': reconciled, 'dispatches': len(dispatches),
            'runs': [{'id': r['id'], 'event': r['event'], 'status': r['status'], 'conclusion': r['conclusion']}
                     for r in this_week],
            'last_schedule': last_schedule and {'id': last_schedule['id'], 'created_at': last_schedule['created_at']},
            'overdue': not ran and not pending and now >= start + WEEKLY_DEADLINE}


def reviewed_run(workflow, run):
    """Whether a completed rotation run actually reviewed something."""
    if run['conclusion'] != 'success':
        return False
    if workflow == 'chapter-review.lock.yml':
        return agent_result(run['id']) == 'success'
    # The local Qwen lane's review job runs (or skips a retained input) after selection.
    jobs = api(f'repos/{REPO}/actions/runs/{int(run["id"])}/jobs?per_page=100')['jobs']
    return any(job['name'] == 'review' and job.get('conclusion') == 'success' for job in jobs)


def public_release(main_sha, fetch=None):
    """Compare the served release.json with main. Pages may lag a few minutes after a merge."""
    def default(url):
        request = Request(url, headers={'Cache-Control': 'no-cache', 'User-Agent': 'textbook-status'})
        with urlopen(request, timeout=15) as response:
            return json.load(response)
    try:
        served = (fetch or default)(PUBLIC_RELEASE_URL).get('source_commit')
    except (URLError, OSError, ValueError, AttributeError) as error:
        return {'state': 'unavailable', 'detail': type(error).__name__}
    return {'state': 'current' if served == main_sha else 'behind', 'served': served}


def snapshot(now, env=os.environ):
    issues = [{'number': i['number'], 'title': i['title'], 'labels': sorted(l['name'] for l in i['labels'])}
              for i in pages(f'repos/{REPO}/issues?state=open')
              if i['number'] != DASHBOARD and 'pull_request' not in i]
    prs = [{'number': p['number'], 'title': p['title'], 'draft': p['draft'], 'sha': p['head']['sha'],
            'verification': textbook_result(*head_checks(p['head']['sha']))}
           for p in pages(f'repos/{REPO}/pulls?state=open')]
    states, source = translation_states()
    review = latest_artifact('chapter-review-input-')
    if review:
        review['agent'] = agent_result(review['run'])
    main_sha = api(f'repos/{REPO}/commits/{BASE}')['sha']
    recent = api(f'repos/{REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=10')
    return {
        'issues': sorted(issues, key=lambda i: i['number']), 'prs': sorted(prs, key=lambda p: p['number']),
        'translations': states, 'translation_source': source,
        'chapter_review': review, 'local_review': latest_artifact('review-'),
        'weekly': {workflow: weekly_runs(workflow, now) for workflow, _ in WEEKLY},
        'weekly_enabled': {'maintenance.yml': env.get('TOY_JAX_WEEKLY') == 'true'},
        'main': main_sha, 'release': public_release(main_sha),
        'recent_merged': [{'number': p['number'], 'title': p['title'], 'merged_at': p['merged_at']}
                          for p in recent if p.get('merged_at')],
    }


def render(data, now):
    link = f'https://github.com/{REPO}'
    lines = [MARKER, SNAPSHOT.format(digest(data)), '## 자동 현황 · AI 없이 갱신',
             f'확인 시각 · {korean_time(now)}',
             'GitHub API와 기본 브랜치로 집계한 사실입니다. 본문의 AI 권고는 그 검토 시점의 기록이며, 이 댓글과 시점이 다를 수 있습니다.',
             f'열린 Issue **{len(data["issues"])}개** (#{DASHBOARD} 제외), 열린 PR **{len(data["prs"])}개**.',
             '| 열린 항목 | 현재 확인된 상태 |', '| --- | --- |']
    for item in data['issues']:
        labels = ' · '.join(f'`{cell(l)}`' for l in item['labels'])
        lines.append(f'| [#{item["number"]}]({link}/issues/{item["number"]}) {cell(item["title"])} | 열림{" · " + labels if labels else ""} |')
    for pr in data['prs']:
        state = '초안' if pr['draft'] else '검토 대기'
        lines.append(f'| [PR #{pr["number"]}]({link}/pull/{pr["number"]}) {cell(pr["title"])} | {state} · `{pr["sha"][:7]}` · '
                     f'[{VERIFICATION_CONTEXT} {pr["verification"]}]({link}/pull/{pr["number"]}/checks) |')
    if not data['issues'] and not data['prs']:
        lines.append('| 없음 | 열린 항목 없음 |')
    names = {'current': '원문·용어 일치', 'stale': '원문 또는 용어 변경 · 번역 갱신 대기', 'missing': '번역 없음',
             'english-current': '원문 지문 일치(용어 지문 미확인)', 'unknown': '지문 헤더 없음'}
    lines += ['', f'### 한국어판 지문 · `{data["translation_source"]}` 기준', '| 장 | 상태 |', '| --- | --- |']
    lines += [f'| {int(chapter)}장 | {names.get(state, state)} |' for chapter, state in data['translations'].items()]
    lines += ['', '### 장 검토']
    review = data['chapter_review']
    if review:
        key = review['name'].removeprefix('chapter-review-input-')
        created = korean_time(timestamp(review['created_at']))
        agent = STATES.get(review['agent'], review['agent'])
        lines.append(f'- 최근 Claude 장 검토 입력 `{key[:12]}` · {created} · [실행]({link}/actions/runs/{review["run"]}) · AI 작업 {agent}')
    else:
        lines.append('- Claude 장 검토 기록 없음')
    local = data['local_review']
    if local:
        lines.append(f'- 최근 로컬 Qwen 검토 `{cell(local["name"][:28])}…` · {korean_time(timestamp(local["created_at"]))} · '
                     f'[실행과 review.json]({link}/actions/runs/{local["run"]})')
    else:
        lines.append('- 로컬 Qwen 검토 결과 없음 (보관 기간 90일)')
    lines += ['', '### 주간 예약 실행', '예약 실행은 지연되거나 누락될 수 있습니다. 같은 주 보조 슬롯과 보정기가 회수합니다.',
              '| 워크플로 | 이번 주(일요일 시작) | 마지막 예약 실행 |', '| --- | --- | --- |']
    for workflow, title in WEEKLY:
        week = data['weekly'][workflow]
        if not week['installed']:
            state = '워크플로가 기본 브랜치에 없음'
        elif data['weekly_enabled'].get(workflow, True) is False:
            state = '예약 꺼짐 (`TOY_JAX_WEEKLY`)'
        elif week['ran']:
            state = '검토함'
        elif week.get('pending'):
            state = '대기·진행 중(아직 검토 전)'
        elif week['runs']:
            # A rotation run was created (perhaps late) but stopped before reviewing.
            state = '실행됐지만 검토 없음(모델 전 보류 등)' + (' · 보정 대상' if week['overdue'] else '')
        elif week['overdue']:
            state = '**누락**(예약 run 미생성) · 보정 dispatch ' + ('요청됨' if week['reconciled'] else '대기')
        else:
            state = '아직 없음 · 화요일 12:00 UTC까지 대기'
        last = week['last_schedule']
        when = f'[{korean_time(timestamp(last["created_at"]))}]({link}/actions/runs/{last["id"]})' if last else '없음'
        lines.append(f'| {title} | {week["week_start"]}주 · {state} | {when} |')
    release = data['release']
    lines += ['', '### 공개 사이트']
    if release['state'] == 'current':
        lines.append(f'- 공개 사이트가 main `{data["main"][:7]}`을 제공합니다.')
    elif release['state'] == 'behind':
        served = release.get('served') or '알 수 없음'
        lines.append(f'- 공개 사이트 `{str(served)[:7]}` · main `{data["main"][:7]}`과 다릅니다. 병합 직후라면 게시를 기다리고, 계속되면 [Verify textbook]({link}/actions/workflows/book.yml)의 deploy job을 확인합니다.')
    else:
        lines.append(f'- 공개 `release.json`을 읽지 못했습니다 ({cell(release.get("detail", ""))}).')
    lines += ['', '### 최근 병합', '병합만으로 게시 완료를 뜻하지 않습니다.']
    lines += [f'- [PR #{p["number"]}]({link}/pull/{p["number"]}) {cell(p["title"])} · {korean_time(timestamp(p["merged_at"]))}'
              for p in data['recent_merged']] or ['- 없음']
    lines += ['', f'[수동 검토·서비스 복구 안내]({link}/blob/{BASE}/docs/review-recovery.ko.md)',
              '이 집계는 Issue를 닫거나 PR을 병합하지 않습니다. 관리자 판단·사유는 원래 글의 댓글에 남겨 주세요.']
    return '\n\n'.join(lines[:6]) + '\n\n' + '\n'.join(lines[6:]) + '\n'


def main():
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text()) if os.environ.get('GITHUB_EVENT_PATH') else {}
    dry_run = os.environ.get('STATUS_DRY_RUN') == 'true'
    if not qualifies(os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch'), event):
        return
    board = api(f'repos/{REPO}/issues/{DASHBOARD}')
    if board['title'] != DASHBOARD_TITLE or 'pull_request' in board:
        raise ValueError('Maintenance dashboard identity does not match')
    if board['state'] != 'open':
        print('Dashboard is closed; not updating')
        return
    comments = pages(f'repos/{REPO}/issues/{DASHBOARD}/comments')
    existing = next((c for c in comments if c.get('user', {}).get('login') == 'github-actions[bot]'
                     and c.get('body', '').startswith(MARKER)), None)
    now = datetime.now(timezone.utc)
    data = snapshot(now)
    marker = SNAPSHOT.format(digest(data))
    if existing and marker in existing['body']:
        print('No state change; preserving the existing factual snapshot')
        return
    body = render(data, now)
    if dry_run:
        print(body)
        return
    if existing:
        api(f'repos/{REPO}/issues/comments/{existing["id"]}', {'body': body}, method='PATCH')
    else:
        api(f'repos/{REPO}/issues/{DASHBOARD}/comments', {'body': body})
    print('Updated factual maintenance status')


if __name__ == '__main__':
    main()
