"""Read-only queue snapshot; never execute or check out a pull request."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import time

from automation_common import (DASHBOARD, DASHBOARD_TITLE, REPO, VERIFICATION_CONTEXT, api, digest, human,
                               korean_time, pages)

MARKER = re.compile(r'#maintenance-snapshot-([a-f0-9]{64})\b')
# Read by trusted intake code and passed to the agent (gh-aw tools could not read them, PL #30).
GUIDANCE = ('docs/feedback-maintenance.ko.md', 'docs/maintenance-triage.ko.md')


def qualifies(name, event, dashboard):
    """Human issue and PR lifecycle only. PR events arrive as a dispatch from
    maintenance-dispatch.yml; automation events never wake the paid triage."""
    if name == 'workflow_dispatch':
        return True
    if event.get('sender', {}).get('type') != 'User' or not human({'user': event.get('sender', {})}):
        return False
    issue = event.get('issue', {})
    if issue.get('number') == dashboard:
        return False
    if name == 'issues':
        return event.get('action') in ('opened', 'edited', 'reopened', 'closed', 'labeled', 'unlabeled')
    if name == 'issue_comment':
        return event.get('action') in ('created', 'edited', 'deleted') and human(event.get('comment', {}))
    return False


def summarize(item):
    return {k: item.get(k) for k in ('number', 'title', 'body', 'state', 'html_url', 'closed_at', 'merged_at')} | {
        'labels': sorted(label['name'] for label in item.get('labels', []))}


def head_checks(sha):
    statuses = api(f'repos/{REPO}/commits/{sha}/status')['statuses']
    statuses = [{k: s.get(k) for k in ('context', 'state', 'target_url')} for s in statuses]
    checks, page = [], 1
    while True:
        batch = api(f'repos/{REPO}/commits/{sha}/check-runs?per_page=100&page={page}')['check_runs']
        checks.extend({k: c.get(k) for k in ('id', 'name', 'status', 'conclusion', 'html_url')} for c in batch)
        if len(batch) < 100:
            break
        page += 1
    return statuses, checks


def textbook_result(statuses, checks):
    """Combine the commit status (bot PRs) and the check run (ordinary PRs) of one context."""
    results = [s['state'] for s in statuses if s['context'] == VERIFICATION_CONTEXT]
    results += [c['conclusion'] or c['status'] for c in checks if c['name'] == VERIFICATION_CONTEXT]
    if not results:
        return '결과 없음'
    if all(state == 'success' for state in results):
        return '통과'
    if any(state in ('error', 'failure', 'timed_out', 'action_required') for state in results):
        return '실패'
    if any(state in ('pending', 'in_progress', 'queued', 'waiting', 'requested') for state in results):
        return '진행 중'
    return ' / '.join(dict.fromkeys(results))


def snapshot(dashboard):
    items = []
    for issue in pages(f'repos/{REPO}/issues?state=open'):
        if issue['number'] == dashboard or 'pull_request' in issue:
            continue
        row = summarize(issue)
        row['kind'] = 'issue'
        row['comments'] = [{k: c.get(k) for k in ('id', 'body')} for c in
                           pages(f'repos/{REPO}/issues/{issue["number"]}/comments')]
        items.append(row)
    for pr in pages(f'repos/{REPO}/pulls?state=open'):
        row = summarize(pr)
        row.update(kind='pr', sha=pr['head']['sha'], draft=pr['draft'], base=pr['base']['ref'])
        row['comments'] = [{k: c.get(k) for k in ('id', 'body')} for c in
                           pages(f'repos/{REPO}/issues/{pr["number"]}/comments')]
        row['reviews'] = [{k: r.get(k) for k in ('id', 'body', 'state', 'commit_id')} for r in
                          pages(f'repos/{REPO}/pulls/{pr["number"]}/reviews')]
        row['review_comments'] = [{k: c.get(k) for k in ('id', 'body', 'commit_id')} for c in
                                  pages(f'repos/{REPO}/pulls/{pr["number"]}/comments')]
        # Include exact-head CI changes in deduplication, without timestamps that
        # would cause an otherwise unchanged queue to spend another AI budget.
        row['statuses'], row['checks'] = head_checks(pr['head']['sha'])
        items.append(row)
    # Bounded context, explicitly described as such to the agent. Older linked
    # PRs remain available through read tools when a source calls for them.
    closed = api(f'repos/{REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=20')
    recent = [summarize(pr) | {'sha': pr['head']['sha']} for pr in closed]
    data = {'open': sorted(items, key=lambda r: r['number']), 'recent_closed_prs': recent}
    refs = []
    for row in data['open']:
        ref = {k: row[k] for k in ('kind', 'number', 'html_url')}
        if row['kind'] == 'pr':
            ref.update(head=row['sha'], draft=row['draft'],
                       textbook_verification=textbook_result(row['statuses'], row['checks']))
        refs.append(ref)
    return digest(data), refs


def main():
    dashboard = int(os.environ.get('MAINTENANCE_ISSUE') or DASHBOARD)
    event_path = os.environ.get('GITHUB_EVENT_PATH')
    event = json.loads(Path(event_path).read_text()) if event_path else {}
    name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
    run, key, refs, guidance = False, '', [], {}
    eligible = qualifies(name, event, dashboard)
    if eligible:
        if name not in ('schedule', 'workflow_dispatch'):
            time.sleep(min(120, max(0, int(os.environ.get('MAINTENANCE_DEBOUNCE_SECONDS', '0')))))
        board = api(f'repos/{REPO}/issues/{dashboard}')
        if board['title'] != DASHBOARD_TITLE or 'pull_request' in board:
            raise ValueError('Maintenance dashboard identity does not match')
        if board['state'] == 'open':
            key, refs = snapshot(dashboard)
            root = Path(__file__).resolve().parents[1]
            guidance = {name: (root / name).read_text() for name in GUIDANCE if (root / name).is_file()}
            key = digest({'queue': key, 'guidance': guidance})
            run = key not in MARKER.findall(board.get('body') or '')
    if run and os.environ.get('HAS_KEY') == 'false':
        raise RuntimeError('ANTHROPIC_API_KEY is required')
    # Without GITHUB_OUTPUT (a local dry run) the decision is only printed.
    with open(os.environ.get('GITHUB_OUTPUT') or os.devnull, 'a') as out:
        out.write(f'run={str(run).lower()}\nkey={key}\n')
        out.write('observed_at=' + korean_time(datetime.now(timezone.utc)) + '\n')
        out.write('items=' + json.dumps(refs) + '\n')
        out.write('guidance=' + json.dumps(guidance, ensure_ascii=False) + '\n')
    print(json.dumps({'run': run, 'eligible_event': eligible, 'dashboard': dashboard, 'items': refs}))


if __name__ == '__main__':
    main()
