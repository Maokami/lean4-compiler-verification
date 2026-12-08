"""Trusted-base automation: proposal notifications and checks, never executes PR code."""
import base64
from collections import defaultdict
import json
import os
import re
import subprocess
import sys
import time

from automation_common import BASE, FEEDBACK_LABEL, PUBLIC_RELEASE_URL, VERIFICATION_CONTEXT
from reader_feedback import (REPO, api, automation_author, blocked_proposals, body_sources, iter_pages, pages,
                             proposal_records, snapshot, trusted_proposal)

CONTEXT = VERIFICATION_CONTEXT
CLOSE_LABEL = 'close after publication'
# The deploy job of the "Verify textbook" workflow publishes to this environment.
PUBLIC_ENVIRONMENT = 'github-pages'
PUBLISH_WORKFLOW = 'Verify textbook'
PUBLIC_SITE = 'https://maokami.github.io/lean4-compiler-verification/'
TRANSLATION_PREFIX = '[Korean translation]'
CLOSES_MANAGED = '<!-- reader-closes:managed -->'
CLOSES_START = '<!-- reader-closes:start -->'
CLOSES_END = '<!-- reader-closes:end -->'
CLOSES_BLOCK = re.compile(
    rf'(?:\r?\n\r?\n|\A){CLOSES_MANAGED}\r?\n\r?\n{CLOSES_START}\r?\n'
    rf'(?P<links>.*?)^{CLOSES_END}(?=\r?$)', re.M | re.S,
)
CLOSES_TRACKED = re.compile(r'^<!-- reader-closes:(covered|linked) ([1-9][0-9]*(?: [1-9][0-9]*)*) -->\r?$', re.M)
CLOSES_LINE = re.compile(r'^Closes #([1-9][0-9]*)[ \t]*\r?$', re.M)
CLOSING_KEYWORD = re.compile(
    r'(?<![\w/])(?:close[sd]?|fix(?:es|ed)?|resolve[sd]?):?[ \t]+'
    rf'(?:{re.escape(REPO)})?#([1-9][0-9]*)\b', re.I,
)
# A keyword shown in an HTML comment or a Markdown code example is not a link.
NON_PROSE = re.compile(
    r'<!--.*?-->|^ {0,3}(?P<fence>`{3,}|~{3,})[^\n]*\n.*?^ {0,3}(?P=fence)[^\n]*'
    r'|(?P<ticks>`+)[^`]+(?P=ticks)', re.M | re.S,
)


def trusted_translation(pr):
    """A Korean translation draft opened by this repository's automation."""
    return (automation_author(pr)
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO
            and pr.get('base', {}).get('ref') == BASE
            and (pr.get('title') or '').startswith(TRANSLATION_PREFIX))


def closing_refs(pr, records):
    """Return eligible and changed issue numbers, or None for an out-of-scope PR."""
    if (not automation_author(pr) or not trusted_proposal(pr)
            or pr['state'] != 'open' or pr['base']['ref'] != BASE
            or (pr['head'].get('repo') or {}).get('full_name') != REPO):
        return None
    by_issue = defaultdict(list)
    for record in records:
        if record['kind'] == 'issue':
            by_issue[int(record['number'])].append(record)
    eligible, changed = [], []
    for number in sorted(by_issue):
        reviews = by_issue[number]
        if any(review['disposition'] != 'change' for review in reviews):
            continue
        current = open_feedback_issue_key(number)
        if current is None:
            continue
        if any(review['key'] == current for review in reviews):
            eligible.append(number)
        else:
            changed.append(number)
    return eligible, changed


def open_feedback_issue_key(number):
    path = f'repos/{REPO}/issues/{number}'
    try:
        issue = api(path)
        if (not issue or 'pull_request' in issue or issue.get('state') != 'open'
                or not any(label.get('name') == FEEDBACK_LABEL for label in issue.get('labels', []))):
            return None
        comments = pages(f'{path}/comments')
    except (subprocess.CalledProcessError, ValueError, RuntimeError):
        print(f'Skipping closing link for issue #{number}: issue or comments could not be read.')
        return None
    return snapshot('issue', issue, comments)['key']


def closing_notice(number, prose_linked):
    reason = f'Issue #{number}의 내용이나 댓글이 검토 뒤'
    if prose_linked:
        return (f'{reason} 바뀌었습니다. 본문의 다른 위치에 종료 키워드가 남아 있어 병합하면 이 Issue가 닫힙니다. '
                '원치 않으면 그 줄을 지우세요.')
    return (f'{reason} 바뀌어 자동 연결에서 제외했습니다. '
            '최신 내용을 확인하고 필요하면 PR 보완을 요청하세요.')


def patch_body(path, body):
    subprocess.run(['gh', 'api', path, '--method', 'PATCH', '--input', '-'],
                   input=json.dumps({'body': body}), text=True, check=True, capture_output=True)


def sync_closing_block(pr, numbers, changed):
    body = pr.get('body') or ''
    block = CLOSES_BLOCK.search(body)
    # The marker survives a maintainer removing the block or its closing lines.
    if CLOSES_MANAGED in body and (not block or not block['links'].strip()):
        return
    outside = CLOSES_BLOCK.sub('', body, count=1)
    existing = {int(number) for number in CLOSING_KEYWORD.findall(NON_PROSE.sub(' ', outside))}
    previous_content = block['links'] if block else ''
    tracked = {kind: {int(number) for number in ids.split()}
               for kind, ids in CLOSES_TRACKED.findall(previous_content)}
    visible_links = {int(number) for number in CLOSES_LINE.findall(previous_content)}
    # A tracked link missing from the body was removed by the maintainer. Keep
    # remembering it, but drop links the automation itself no longer selects.
    removed = tracked.get('linked', set()) - visible_links
    covered = tracked.get('covered', set())
    # Remember which links came from prose even if the maintainer deletes their keywords.
    covered.update(existing.intersection(numbers))
    links = set(numbers) - covered - removed
    parts = []
    for kind, ids in (('covered', covered), ('linked', links | removed)):
        if ids:
            parts.append(f'<!-- reader-closes:{kind} ' + ' '.join(map(str, sorted(ids))) + ' -->')
    if links:
        parts.append('\n'.join(f'Closes #{number}' for number in sorted(links)))
    parts.extend(closing_notice(number, number in existing) for number in changed)
    updated = outside
    if parts:
        separator = '\n\n' if outside else ''
        content = '\n\n'.join(parts)
        # Removing a link line can leave blank lines. Preserve that edit when
        # the remaining block already expresses the desired state.
        if [line for line in previous_content.splitlines() if line.strip()] == [
                line for line in content.splitlines() if line.strip()]:
            return
        updated += f'{separator}{CLOSES_MANAGED}\n\n{CLOSES_START}\n{content}\n{CLOSES_END}'
    if updated.replace('\r\n', '\n') == body.replace('\r\n', '\n'):
        return
    path = f'repos/{REPO}/pulls/{pr["number"]}'
    # Review and issue reads can take time. Leave newer PR edits alone.
    current = api(path)
    if ((current.get('body') or '') != body or current['head']['sha'] != pr['head']['sha']
            or closing_refs(current, ()) is None):
        return
    patch_body(path, updated)


def published_head():
    """The revision of the latest successful Pages deployment."""
    for deployment in iter_pages(f'repos/{REPO}/deployments?environment={PUBLIC_ENVIRONMENT}'):
        statuses = api(f'repos/{REPO}/deployments/{deployment["id"]}/statuses?per_page=1')
        if statuses and statuses[0]['state'] == 'success':
            return deployment['sha']
    return None


def served_revision(fetch=None):
    """The source commit that the public site serves now, or None.

    A deploy job that finds a newer main commit skips its deployment but still ends
    as a successful environment deployment, so readers are told only about commits
    that the served release.json contains.
    """
    from urllib.request import Request, urlopen

    def default(url):
        request = Request(url, headers={'Cache-Control': 'no-cache', 'User-Agent': 'textbook-followup'})
        with urlopen(request, timeout=15) as response:
            return json.load(response)
    try:
        commit = (fetch or default)(PUBLIC_RELEASE_URL).get('source_commit')
    except (OSError, ValueError, AttributeError):
        return None
    return commit if isinstance(commit, str) and re.fullmatch('[0-9a-f]{40}', commit) else None


def close_published_issue(pr, number, records):
    """Opt-in completion, only after the caller verified a successful deployment."""
    if not pr.get('merged_at') or not records or any(r.get('disposition') != 'change' for r in records):
        return
    issue = api(f'repos/{REPO}/issues/{number}')
    if (issue.get('state') != 'open' or 'pull_request' in issue
            or CLOSE_LABEL not in {label['name'] for label in issue.get('labels', [])}):
        return
    # A maintainer reopening an issue after this merge overrides this old decision.
    events = pages(f'repos/{REPO}/issues/{number}/events')
    if any(e.get('event') == 'reopened' and e.get('created_at', '') >= pr['merged_at'] for e in events):
        return
    comments = pages(f'repos/{REPO}/issues/{number}/comments')
    current = snapshot('issue', issue, comments)['key']
    if not any(r.get('key') == current for r in records):
        return  # A reader changed the request after the reviewed revision.
    subprocess.run(['gh', 'api', f'repos/{REPO}/issues/{number}', '--method', 'PATCH', '--input', '-'],
                   input=json.dumps({'state': 'closed', 'state_reason': 'completed'}),
                   text=True, check=True, capture_output=True)


def decision_releases_queue(pr):
    """A closed bot proposal of this repository resumes the feedback queue once.

    The decision comes from the pull request's current state, not from an event
    action: several signals for the same PR resume the queue only until a
    Continuous reader feedback run starts after the PR closed.
    """
    if not (trusted_proposal(pr) and pr.get('state') == 'closed' and pr.get('closed_at')
            and pr.get('base', {}).get('ref') == BASE
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO):
        return False
    runs = api(f'repos/{REPO}/actions/workflows/reader-feedback.lock.yml/runs'
               f'?created=%3E%3D{pr["closed_at"]}&per_page=1')
    return runs.get('total_count', 0) == 0


def resume_queue(number, *, sleep=time.sleep, attempts=18):
    """Dispatch Continuous reader feedback once for a closed bot proposal.

    Plans only read state, so the fast follow-up and the recovery of the same PR can
    both plan a resumption. This step runs in a job serialized per PR (concurrency group
    reader-feedback-resume-queue-pr-N): it checks again right before dispatching and then
    waits until the dispatched run is listed, so the next job for that PR sees it.
    """
    pr = api(f'repos/{REPO}/pulls/{number}')
    if not decision_releases_queue(pr):
        print(f'PR #{number}: the queue already resumed after it closed, or it is not a closed bot proposal.')
        return False
    api(f'repos/{REPO}/actions/workflows/reader-feedback.lock.yml/dispatches', {'ref': BASE})
    for _ in range(attempts):
        sleep(10)
        if not decision_releases_queue(pr):
            print(f'PR #{number}: resumed the reader feedback queue.')
            return True
    raise RuntimeError(f'PR #{number}: the dispatched Continuous reader feedback run is not visible yet; '
                       'check the Actions list before running this job again')


def reopened_after(pr, existing):
    """The PR was reopened after its current Textbook verification status was written."""
    if not existing:
        return False
    reopened = [e['created_at'] for e in pages(f'repos/{REPO}/issues/{pr["number"]}/events')
                if e.get('event') == 'reopened']
    return bool(reopened) and max(reopened) > existing.get('updated_at', '')


def pr_number():
    """PR_NUMBER names one pull request: pr_event's result or a recovery dispatch input."""
    value = os.environ.get('PR_NUMBER', '')
    if value and not re.fullmatch('[1-9][0-9]*', value):
        raise ValueError('PR_NUMBER must be a pull request number')
    return value


def needs_book_check(existing, *, retry=False):
    if not existing:
        return True
    if existing['state'] == 'success':
        return False
    if existing['state'] == 'pending':
        match = re.fullmatch(r'https://github\.com/' + re.escape(REPO)
                             + r'/actions/runs/([0-9]+)', existing.get('target_url') or '')
        if match:
            try:
                run = api(f'repos/{REPO}/actions/runs/{match[1]}')
            except subprocess.CalledProcessError as error:
                if '(HTTP 404)' in (error.stderr or ''):
                    return True
                raise
            if run['status'] != 'completed':
                return False
        return True  # Recover a stale pending status after interruption.
    return retry  # Reader activity must not repeatedly rebuild a failing SHA.


def sources(pr, records=None):
    if records is None:
        records = proposal_records(pr)
    result = {(r['kind'], r['number']) for r in records}
    if automation_author(pr):
        result.update(body_sources(pr.get('body')))
    return sorted(result)


TARGET = re.compile(r'(?:ko/)?chapter-0[1-5]/#(?:ch0[1-5]|C0[1-5]-[A-Z]+|sol-C0[1-5]-[A-Z]+)[-a-zA-Z0-9]*')


def notification(pr, published=False, record=None, revision=None):
    record = record or {}
    disposition = record.get('disposition')
    if pr.get('merged_at') and disposition == 'no-change':
        state = '검토 완료 · 현재 원고를 유지합니다.'
    elif pr.get('merged_at') and disposition == 'needs-discussion':
        state = '검토 완료 · 원래 글에서 추가 논의를 기다립니다.'
    elif published:
        state = '교재에 반영되었습니다. 공개 사이트 게시가 완료되었습니다.'
    elif pr.get('merged_at'):
        state = '관리자가 승인했습니다. 교재 게시를 기다립니다.'
    elif pr['state'] == 'closed':
        state = '변경안이 닫혔습니다. 결정 사유는 PR의 대화에서 확인할 수 있습니다.'
    else:
        state = '변경안이 관리자 검토를 기다리고 있습니다.'
    lines = [f'<!-- reader-proposal: {pr["number"]} -->', state, pr['html_url']]
    if published and revision:
        lines.append(f'게시 리비전 [{revision[:7]}](https://github.com/{REPO}/commit/{revision})')
        target = record.get('target') or ''
        if TARGET.fullmatch(target):
            lines.append(f'[교재 문단 보기]({PUBLIC_SITE}{target})')
        if disposition == 'change' and record.get('kind') == 'issue':
            lines.append('PR의 해결 이슈로 연결된 Issue는 병합할 때 닫힙니다. '
                         f'아직 열린 Issue에 `{CLOSE_LABEL}` 라벨이 있으면 게시 확인 후 종료 조건을 확인합니다. '
                         '추가 검토가 필요하면 닫힌 Issue를 다시 열 수 있습니다.')
    return '\n\n'.join(lines)


def notice_changed(previous, proposed):
    line = re.compile(r'^게시 리비전 \[.*$', re.M)
    if line.search(previous) and not line.search(proposed):
        return False  # A delayed merge event must not undo a publication.
    return line.sub('', previous) != line.sub('', proposed)


class CorrectionWithdrawn(Exception):
    """The published tree no longer holds this proposal's review record (a later revert)."""


def notify(pr, published=False, revision=None):
    marker = f'<!-- reader-proposal: {pr["number"]} -->'
    records = proposal_records(pr)
    if not published:
        # Reconcile links before the separate notification lookups can fail.
        refs = closing_refs(pr, records)
        if refs is not None:
            sync_closing_block(pr, *refs)
    by_source, deployed_records = {}, []
    for record in records:
        if published:
            # Read the record from the deployed commit, including later anchor repairs.
            path = f'feedback/reviews/{record["key"]}.json'
            try:
                result = api(f'repos/{REPO}/contents/{path}?ref={revision}')
            except subprocess.CalledProcessError as error:
                # Missing from the served tree: a later commit withdrew the correction.
                # Other failures (rate limits, outages) propagate so the run is retried.
                if 'HTTP 404' in (error.stderr or ''):
                    raise CorrectionWithdrawn(path) from error
                raise
            deployed = json.loads(base64.b64decode(result['content']))
            record = record | {k: deployed.get(k) for k in ('target', 'disposition')}
        by_source[record['kind'], record['number']] = record
        deployed_records.append(record)
    for kind, number in sources(pr, records):
        if kind != 'issue':
            continue
        body = notification(pr, published, by_source.get((kind, number)), revision)
        comments = pages(f'repos/{REPO}/issues/{number}/comments')
        existing = next((c for c in comments if c.get('user', {}).get('login') == 'github-actions[bot]'
                         and marker in c['body']), None)
        if existing:
            if notice_changed(existing['body'], body):
                patch_body(f'repos/{REPO}/issues/comments/{existing["id"]}', body)
        else:
            api(f'repos/{REPO}/issues/{number}/comments', {'body': body})
        if published:
            close_published_issue(pr, number, [r for r in deployed_records
                                             if r['kind'] == 'issue' and r['number'] == number])


def main():
    with open(os.environ['GITHUB_EVENT_PATH']) as event_file:
        event = json.load(event_file)
    event_name = os.environ['GITHUB_EVENT_NAME']
    if event.get('workflow_run', {}).get('name') == 'Continuous reader feedback':
        blocked = blocked_proposals()
        if blocked:
            raise RuntimeError('PR creation did not complete; resolve and close fallback issues: '
                               + ', '.join(i['html_url'] for i in blocked))
    run = event.get('workflow_run', {})
    is_publish = run.get('name') == PUBLISH_WORKFLOW
    revision = run.get('head_sha')
    inputs = event.get('inputs') or {}
    if is_publish and revision != published_head():
        print('No public deployment of this revision, or a later deployment superseded it.')
        return
    if event_name == 'workflow_dispatch' and inputs.get('published_sha'):
        revision = inputs['published_sha']
        if not re.fullmatch('[0-9a-f]{40}', revision) or revision != published_head():
            raise ValueError('Requested revision is not the current successful public deployment')
        is_publish = True
    served = None
    if is_publish:
        served = served_revision()
        if served is None:
            print('The public release.json is unavailable; no publication notice.')
            return
    number = pr_number()
    if number:
        proposals = [api(f'repos/{REPO}/pulls/{number}')]
    else:
        proposals = pages(f'repos/{REPO}/pulls?state={"closed" if is_publish else "open"}')
    selected = []
    wake_queue = False
    for pr in proposals:
        translation = trusted_translation(pr)
        if not (trusted_proposal(pr) or translation) or pr['base']['ref'] != BASE:
            continue
        if is_publish:
            if translation or not pr.get('merged_at') or (event_name == 'workflow_run' and (
                    run.get('head_branch') != BASE or run.get('event') not in ('push', 'workflow_dispatch'))):
                continue
            # Both the deployed revision and the served one must contain the merge.
            if any(api(f'repos/{REPO}/compare/{pr["merge_commit_sha"]}...{target}')['status']
                   not in ('ahead', 'identical') for target in dict.fromkeys((revision, served))):
                continue
            try:
                notify(pr, published=True, revision=served)
            except CorrectionWithdrawn as withdrawn:
                print(f'PR #{pr["number"]}: {withdrawn} is not in the published revision; no publication notice.')
            continue
        if not translation:
            notify(pr)
        wake_queue = wake_queue or (bool(number) and decision_releases_queue(pr))
        if not automation_author(pr) or pr['state'] != 'open' or (pr['head'].get('repo') or {}).get('full_name') != REPO:
            continue
        statuses = api(f'repos/{REPO}/commits/{pr["head"]["sha"]}/status')['statuses']
        existing = next((s for s in statuses if s['context'] == CONTEXT), None)
        retry = ((event_name == 'workflow_dispatch' and inputs.get('retry_failed', 'true') == 'true')
                 or (bool(number) and reopened_after(pr, existing)))
        if not needs_book_check(existing, retry=retry):
            continue
        selected.append({'number': pr['number'], 'sha': pr['head']['sha'], 'base': pr['base']['sha']})
        api(f'repos/{REPO}/statuses/{pr["head"]["sha"]}', {'state': 'pending', 'context': CONTEXT,
            'description': 'Verifying the proposed textbook revision',
            'target_url': f'https://github.com/{REPO}/actions/runs/{os.environ["GITHUB_RUN_ID"]}'})
    with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
        out.write('matrix=' + json.dumps({'include': selected}) + '\n')
        out.write('has_prs=' + str(bool(selected)).lower() + '\n')
        out.write('wake_queue=' + str(wake_queue).lower() + '\n')
        out.write('number=' + (number if wake_queue else '') + '\n')


if __name__ == '__main__':
    if sys.argv[1:] == ['--resume-queue']:
        resume_queue(pr_number() or sys.exit('PR_NUMBER is required'))
    else:
        main()
