"""Deterministic, paginated intake for the human-reviewed textbook workflow.

Reader text is data, never executable code. Only trusted automation PR records
suppress a revision; closing a proposal records a decision without deleting input.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import time

from automation_common import (AUTOMATION_LOGINS, FEEDBACK_LABEL, PROPOSAL_LABEL, REPO, api, human,
                               iter_pages, pages)

REPO_URL = f'https://github.com/{REPO}/'
# Machine-readable PR body markers. The agent copies their format from
# docs/feedback-maintenance.ko.md because gh-aw strips HTML comments from prompts
# and may strip them from its output (PL #29, #30, #97). The Markdown link form
# survives sanitization; the comment form is kept for compatibility. When both are
# lost, the review record JSON in the PR still names the key (PL #25).
MARKER = re.compile(r'<!-- reader-feedback: ([a-f0-9]{64}) -->')
SOURCE = re.compile(r'<!-- reader-source: (issue):(\d+) -->')
LINK = re.compile(r'https://github\.com/' + re.escape(REPO) + r'/issues/([1-9][0-9]*)#reader-feedback-([a-f0-9]{64})\b')


def body_keys(body):
    return MARKER.findall(body or '') + [key for _, key in LINK.findall(body or '')]


def body_sources(body):
    return SOURCE.findall(body or '') + [('issue', number) for number, _ in LINK.findall(body or '')]
LABEL = PROPOSAL_LABEL
# Bot accounts whose issues are reader submissions. The site reader-intake
# Worker (reader-intake/) creates `textbook feedback` issues through its own
# Issues-only GitHub App. The owner sets this login to `<that App's slug>[bot]`
# when the App is created (docs/reader-intake.ko.md). Its issue-opened events wake
# the review; every other bot sender, including this automation, is ignored.
# The shared site intake App of the PL textbook (docs/reader-intake.ko.md).
READER_INTAKE_LOGINS = frozenset({'maokami-pl-reader-intake[bot]'})
# gh-aw 1.2.2 writes this text into the issue it opens when PR creation fails.
FALLBACK_MARKER = '<!-- gh-aw-workflow-id: reader-feedback -->'


def automation_author(item):
    return (item.get('user') or {}).get('login') in AUTOMATION_LOGINS


def reader_intake_sender(sender):
    return sender.get('login') in READER_INTAKE_LOGINS


# Operators test the site intake with titles that start with this tag
# (docs/reader-intake.ko.md). Such issues never start a paid review.
SYNTHETIC_TITLE = re.compile(r'^(?:\[Chapter \d\d\] )?\[Synthetic\]')


def synthetic(issue):
    return bool(SYNTHETIC_TITLE.match(issue.get('title') or ''))


# A reader question sent from the site's "Ask a question" button. The intake Worker
# files it as an Issue with the feedback label and a "Kind: question" line; it asks for
# an answer from a maintainer, not for a correction, so it never starts a paid review.
QUESTION_KIND = re.compile(r'^Kind: question$', re.M)


def reader_question(issue):
    return (issue.get('user', {}).get('login') in READER_INTAKE_LOGINS
            and bool(QUESTION_KIND.search(issue.get('body') or '')))


def automatic_exclusion(issue):
    return synthetic(issue) or reader_question(issue)


def event_qualifies(name, event):
    """Select wake-ups, not instructions. Human text is fetched later as data."""
    if name in ('schedule', 'workflow_dispatch'):
        return True
    sender = event.get('sender', {})
    action = event.get('action')
    intake = (name == 'issues' and action == 'opened' and reader_intake_sender(sender)
              and (event.get('issue') or {}).get('user', {}).get('login') == sender.get('login'))
    if not intake and (sender.get('type') != 'User' or not human({'user': sender})):
        return False
    if name not in ('issues', 'issue_comment'):
        return False
    issue = event.get('issue', {})
    if ('pull_request' in issue or issue.get('state') != 'open' or automatic_exclusion(issue)
            or not any(label.get('name') == FEEDBACK_LABEL for label in issue.get('labels', []))):
        return False
    if name == 'issues':
        if action == 'labeled':
            return event.get('label', {}).get('name') == FEEDBACK_LABEL
        return action in ('opened', 'reopened') or (action == 'edited' and bool({'title', 'body'} & event.get('changes', {}).keys()))
    return action in ('created', 'edited', 'deleted') and human(event.get('comment', {}))


def snapshot(kind, item, comments):
    # Do not hash updated_at: automation labels, status changes and notifications
    # must not cause the exact same reader text to be reviewed repeatedly. The
    # issue body counts whoever opened it (a reader or the intake App); comments
    # count only when a person wrote them.
    posts = [{'id': p['id'], 'body': p.get('body') or ''} for p in comments if human(p)]
    data = {'kind': kind, 'number': item['number'], 'title': item['title'],
            'body': item.get('body') or '', 'comments': sorted(posts, key=lambda p: str(p['id']))}
    key = hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
    return {'key': key, 'kind': kind, 'number': item['number'],
            'url': item['html_url'], 'title': item['title']}


def trusted_proposal(pr):
    labeled = any(label['name'] == LABEL for label in pr.get('labels', []))
    if not labeled:
        return False
    if automation_author(pr):
        return True
    # External contributions become authoritative after a maintainer merges them.
    return bool(pr.get('merged_at') or (
        pr.get('author_association') in ('OWNER', 'MEMBER', 'COLLABORATOR')
        and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO))


def blocked_proposals():
    # gh-aw 1.2.2 creates a review issue on PR permission failure even when
    # fallback-as-issue is false. Do not spend money recreating that proposal.
    label = LABEL.replace(' ', '%20')
    return [issue for issue in pages(f'repos/{REPO}/issues?state=open&labels={label}')
            if 'pull_request' not in issue and trusted_proposal(issue)
            and FALLBACK_MARKER in (issue.get('body') or '')]


def proposal_records(pr):
    """Read bounded JSON blobs as data; never check out or execute PR content."""
    if not trusted_proposal(pr):
        return []
    records: list[dict] = []
    for changed in pages(f'repos/{REPO}/pulls/{pr["number"]}/files'):
        match = re.fullmatch(r'feedback/reviews/([a-f0-9]{64})\.json', changed['filename'])
        if not match or changed['status'] == 'removed':
            continue
        if len(records) >= 8:
            raise ValueError('Too many review records')
        blob = api(f'repos/{REPO}/git/blobs/{changed["sha"]}')
        if blob.get('encoding') != 'base64' or blob['size'] > 262144:
            raise ValueError('Invalid review record encoding or size')
        record = json.loads(base64.b64decode(blob['content']))
        if not isinstance(record, dict) or record.get('key') != match[1]:
            raise ValueError('Review record key does not match its path')
        source_url = record.get('source_url', '')
        source = re.fullmatch(r'https://github\.com/' + re.escape(REPO) + r'/issues/([1-9][0-9]*)', source_url)
        if not source:
            raise ValueError('Review source must be an issue in this repository')
        records.append({'key': match[1], 'kind': 'issue', 'number': source[1], 'url': source_url,
                        'disposition': record.get('disposition'), 'target': record.get('target')})
    return records


def pending(candidates, proposals):
    directory = Path(__file__).resolve().parents[1] / 'feedback/reviews'
    seen = {path.stem for path in directory.glob('*.json') if re.fullmatch('[a-f0-9]{64}', path.stem)}
    for pr in proposals:
        if trusted_proposal(pr):
            if automation_author(pr):
                keys = body_keys(pr.get('body'))
                if keys:
                    seen.update(keys)
                    continue
            # The agent may omit the body markers. The review record still names its key (PL #25).
            seen.update(record['key'] for record in proposal_records(pr))
    return [item for item in candidates if item['key'] not in seen]


def collect():
    label = FEEDBACK_LABEL.replace(' ', '%20')
    candidates = []
    for issue in pages(f'repos/{REPO}/issues?state=open&labels={label}'):
        if 'pull_request' not in issue and not automatic_exclusion(issue):
            candidates.append(snapshot('issue', issue, pages(f'repos/{REPO}/issues/{issue["number"]}/comments')))
    proposals = pages(f'repos/{REPO}/pulls?state=all&sort=created&direction=desc')
    return pending(candidates, proposals)


def main():
    event_name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
    event_path = os.environ.get('GITHUB_EVENT_PATH')
    event = json.loads(Path(event_path).read_text()) if event_path else {}
    eligible = event_qualifies(event_name, event)
    smoke = os.environ.get('SMOKE_TEST') == 'true'
    # One outstanding proposal keeps review load bounded; input is picked up later.
    proposals = pages(f'repos/{REPO}/pulls?state=open') if eligible else []
    outstanding = any(trusted_proposal(pr) for pr in proposals)
    blocked = [] if not eligible or smoke or outstanding else blocked_proposals()
    items = []
    if eligible and not smoke and not outstanding and not blocked:
        if event_name not in ('schedule', 'workflow_dispatch'):
            # Workflow-level concurrency serializes intake through publication.
            # One active run + the latest pending run coalesce bursts; never
            # cancel an active agent or safe-output write because of a comment.
            time.sleep(min(120, max(0, int(os.environ.get('FEEDBACK_DEBOUNCE_SECONDS', '0')))))
        items = collect()[:3]
    run = eligible and (smoke or bool(items))
    if run and os.environ.get('HAS_KEY') == 'false':
        raise RuntimeError('ANTHROPIC_API_KEY is required when feedback is ready')
    values = {'run': str(run).lower(), 'items': json.dumps(items, ensure_ascii=False), 'smoke': str(smoke).lower()}
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
            for key, value in values.items():
                out.write(f'{key}={value}\n')
    print(json.dumps({'run': run, 'selected': items, 'outstanding_proposal': outstanding,
                      'event': event_name, 'eligible_event': eligible,
                      'blocked_proposal_issues': [i['html_url'] for i in blocked]}, ensure_ascii=False))
    if blocked:
        print('::warning::PR creation is blocked. Resolve and close the linked fallback issue before resuming normal AI reviews.')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--queue', action='store_true', help='Print pending feedback and revision keys using GitHub reads only')
    if parser.parse_args().queue:
        print(json.dumps(collect(), indent=2, ensure_ascii=False))
    else:
        main()
