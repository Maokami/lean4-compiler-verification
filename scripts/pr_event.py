"""Identify the pull request behind a PR activity run from GitHub records only.

PR activity is a pull_request workflow, and a fork can edit it in its own pull
request. Nothing that run produced is read here. The run, the pull request and
its issue events come from the GitHub API and must agree before a privileged
job acts on the result.
"""
import json
import os
import subprocess
from datetime import datetime, timedelta
from urllib.parse import quote

BASE = 'main'
PRODUCER = '.github/workflows/pr-activity.yml'
STATE_EVENTS = {'closed', 'reopened', 'ready_for_review', 'convert_to_draft'}
WINDOW = timedelta(minutes=3)


def api(path, paginate=False):
    command = ['gh', 'api', path] + (['--paginate', '--slurp'] if paginate else [])
    data = json.loads(subprocess.check_output(command, text=True))
    return [item for page in data for item in page] if paginate else data


def when(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def producer_run(repo, run):
    path = run.get('path') or ''
    return ((path == PRODUCER or path.startswith(PRODUCER + '@'))
            and run.get('event') == 'pull_request'
            and (run.get('repository') or {}).get('full_name') == repo
            and run.get('conclusion') == 'success')


def candidates(repo, run):
    """PR numbers that GitHub links to the run, its head commit or its head branch."""
    numbers = {pr['number'] for pr in run.get('pull_requests') or []}
    try:
        numbers |= {pr['number'] for pr in api(f'repos/{repo}/commits/{run["head_sha"]}/pulls')}
    except subprocess.CalledProcessError:
        pass  # This endpoint may not know a commit that only exists in a fork.
    owner = ((run.get('head_repository') or {}).get('owner') or {}).get('login')
    if owner and run.get('head_branch'):
        head = quote(f'{owner}:{run["head_branch"]}', safe='')
        numbers |= {pr['number'] for pr in api(
            f'repos/{repo}/pulls?state=all&base={quote(BASE, safe="")}&head={head}&per_page=100',
            paginate=True)}
    return sorted(numbers)


def resolve(repo, run_id):
    """Return (run, pull request) or (None, reason)."""
    run = api(f'repos/{repo}/actions/runs/{run_id}')
    if not producer_run(repo, run):
        return None, 'not a successful PR activity run of this repository'
    head_repo = (run.get('head_repository') or {}).get('id')
    if head_repo is None:
        return None, 'the head repository of the run is unavailable'
    matches = []
    for number in candidates(repo, run):
        pr = api(f'repos/{repo}/pulls/{number}')
        if (pr['base']['ref'] == BASE
                and (pr['base'].get('repo') or {}).get('full_name') == repo
                and (pr['head'].get('repo') or {}).get('id') == head_repo
                and run['head_sha'] in (pr['head']['sha'], pr.get('merge_commit_sha'))):
            matches.append(pr)
    if len(matches) != 1:
        return None, f'{len(matches)} pull requests match run {run_id}'
    return (run, matches[0]), ''


def state_change(repo, run, pr):
    """Whether the PR opened, closed, reopened or changed draft state near the run."""
    start = when(run['created_at'])
    times = [pr['created_at']] + ([pr['closed_at']] if pr.get('closed_at') else [])
    times += [event['created_at'] for event in
              api(f'repos/{repo}/issues/{pr["number"]}/events?per_page=100', paginate=True)
              if event.get('event') in STATE_EVENTS]
    return any(start - WINDOW <= when(t) <= start + timedelta(seconds=30) for t in times)


def outputs(repo, run_id):
    if not run_id.isdecimal():
        raise ValueError('RUN_ID must be a workflow run id')
    resolved, reason = resolve(repo, run_id)
    if not resolved:
        print(f'::notice::{reason}. The scheduled reconcile covers missed follow-ups.')
        return {'valid': 'false', 'number': '', 'same_repo': 'false', 'state_change': 'false'}
    run, pr = resolved
    return {
        'valid': 'true',
        'number': str(pr['number']),
        'same_repo': str((pr['head'].get('repo') or {}).get('full_name') == repo).lower(),
        'state_change': str(state_change(repo, run, pr)).lower(),
    }


def main():
    result = outputs(os.environ['GITHUB_REPOSITORY'], os.environ['RUN_ID'])
    with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
        for key, value in result.items():
            out.write(f'{key}={value}\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
