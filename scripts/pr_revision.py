"""Admit explicit owner requests to revise an existing same-repository AI PR."""
import json
import os
from pathlib import Path
import re

from automation_common import AUTOMATION_LOGINS, BASE, PROPOSAL_LABEL, REPO, api, pages

COMMAND = re.compile(r'^/revise(?:\s+)(\S[\s\S]*)$')


def automation_author(item):
    return (item.get('user') or {}).get('login') in AUTOMATION_LOGINS


def owner(user):
    return user.get('type') == 'User' and user.get('login', '').lower() == REPO.split('/')[0].lower()


def supported(pr):
    if (pr.get('state') != 'open' or pr.get('merged_at')
            or not automation_author(pr)
            or pr.get('base', {}).get('ref') != BASE
            or pr.get('head', {}).get('ref') in (None, '', BASE)
            or (pr.get('head', {}).get('repo') or {}).get('full_name') != REPO):
        return False
    # Creation workflows constrain the author/title/labels, not the branch name:
    # gh-aw accepts agent-chosen names or defaults to <workflow-id>-<random-hex>.
    title = pr.get('title', '')
    reader = (title.startswith('[Reader feedback] ')
              and any(x['name'] == PROPOSAL_LABEL for x in pr.get('labels', [])))
    translation = title.startswith('[Korean translation] ')
    return reader or translation


def request(name, event):
    if not owner(event.get('sender', {})):
        return None
    if name == 'issue_comment' and event.get('action') == 'created':
        issue, comment = event.get('issue', {}), event.get('comment', {})
        if not issue.get('pull_request') or not owner(comment.get('user', {})):
            return None
        if not COMMAND.fullmatch((comment.get('body') or '').strip()):
            return None
        return issue['number'], 'comment', comment['id']
    if name == 'pull_request_review' and event.get('action') == 'submitted':
        review = event.get('review', {})
        if owner(review.get('user', {})) and review.get('state', '').lower() == 'changes_requested':
            return event['pull_request']['number'], 'review', review['id']
    return None


def collect(name, event):
    selected = request(name, event)
    if not selected:
        return None
    number, kind, ident = selected
    root = f'repos/{REPO}'
    pr = api(f'{root}/pulls/{number}')
    if not supported(pr):
        return None
    if kind == 'comment':
        post = api(f'{root}/issues/comments/{ident}')
        match = COMMAND.fullmatch((post.get('body') or '').strip())
        if not owner(post.get('user', {})) or not match or post.get('issue_url') != f'https://api.github.com/{root}/issues/{number}':
            return None
        body, inline = match.group(1), []
    else:
        post = api(f'{root}/pulls/{number}/reviews/{ident}')
        if (not owner(post.get('user', {})) or post.get('state') != 'CHANGES_REQUESTED'
                or post.get('commit_id') != pr['head']['sha']):
            return None
        body = post.get('body') or ''
        inline = [{'path': p['path'], 'line': p.get('line'), 'body': p.get('body') or '',
                   'url': p['html_url']} for p in pages(f'{root}/pulls/{number}/reviews/{ident}/comments')
                  if owner(p.get('user', {}))]
        if not body.strip() and not inline:
            return None
    return {'number': number, 'head': pr['head']['sha'], 'branch': pr['head']['ref'],
            'kind': kind, 'url': post['html_url'], 'body': body, 'inline': inline}


def main():
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    item = collect(os.environ['GITHUB_EVENT_NAME'], event)
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as out:
        print('eligible=' + str(item is not None).lower(), file=out)
        print('request=' + json.dumps(item, ensure_ascii=True), file=out)
    with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
        if item:
            print(f'PR #{item["number"]}: owner revision request accepted at `{item["head"]}`. '
                  'AI capacity and publication checks still apply.', file=out)
        else:
            print('No eligible owner /revise command or current-head Request changes review. '
                  'Only open same-repository reader-feedback and Korean-translation bot PRs are supported.', file=out)


if __name__ == '__main__':
    main()
