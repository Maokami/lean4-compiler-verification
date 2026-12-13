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
LIFECYCLE_CONSUMER = 'maintenance-dispatch.yml'
STATE_EVENTS = {'closed', 'reopened', 'ready_for_review', 'convert_to_draft'}
WINDOW = timedelta(minutes=3)
SKEW = timedelta(seconds=5)


def api(path, paginate=False, collection=None):
    command = ['gh', 'api', path] + (['--paginate', '--slurp'] if paginate else [])
    data = json.loads(subprocess.check_output(command, text=True))
    if not paginate:
        return data
    return [item for page in data for item in (page[collection] if collection else page)]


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
    """Return (run, pull request) or (None, reason).

    A candidate must match the run's base, head repository, head branch and
    head or merge commit. Another branch that only shares the commit is not
    the pull request that produced the run.
    """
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
                and pr['head'].get('ref') == run.get('head_branch')
                and run['head_sha'] in (pr['head']['sha'], pr.get('merge_commit_sha'))):
            matches.append(pr)
    if len(matches) != 1:
        return None, f'{len(matches)} pull requests match run {run_id}'
    return (run, matches[0]), ''


def runs_after(repo, run, moment):
    """PR activity runs of this run's head repository and branch created at or after
    moment (less a small clock skew), oldest first."""
    since = (moment - SKEW).strftime('%Y-%m-%dT%H:%M:%SZ')
    listed = api(f'repos/{repo}/actions/workflows/{PRODUCER.rsplit("/", 1)[1]}/runs?event=pull_request'
                 f'&branch={quote(run["head_branch"], safe="")}&created=%3E%3D{since}&per_page=100')
    head = (run.get('head_repository') or {}).get('id')
    same = [r for r in listed.get('workflow_runs', [])
            if (r.get('head_repository') or {}).get('id') == head and when(r['created_at']) >= moment - SKEW]
    return sorted(same, key=lambda r: (when(r['created_at']), r['id']))


def superseded(candidate, later, pr, *, by=None):
    """Check current resolvability, or whether a later head existed at `by`."""
    if by is None:
        # Producer completion says nothing about whether its consumer had a
        # chance to resolve the PR before the head moved.
        return candidate['head_sha'] not in (pr['head']['sha'], pr.get('merge_commit_sha'))
    return any(r['head_sha'] not in (candidate['head_sha'], pr.get('merge_commit_sha'))
               and when(r['created_at']) <= by for r in later)


def lifecycle_dispatched(repo, candidate, pushed_at):
    """Check for a successful dispatch from a consumer created by the push time."""
    workflow_ref = os.environ.get('GITHUB_WORKFLOW_REF', '')
    workflow = workflow_ref.partition('@')[0].rsplit('/', 1)[-1]
    if workflow != LIFECYCLE_CONSUMER or candidate.get('conclusion') != 'success':
        return False
    title = f'PR activity run {candidate["id"]}'
    created = quote(f'{candidate["created_at"]}..{pushed_at}', safe='')
    consumers = api(f'repos/{repo}/actions/workflows/{workflow}/runs?event=workflow_run'
                    f'&created={created}&per_page=100', paginate=True, collection='workflow_runs')
    for consumer in consumers:
        if consumer['display_title'] != title:
            continue
        jobs = api(f'repos/{repo}/actions/runs/{consumer["id"]}/jobs?filter=all&per_page=100',
                   paginate=True, collection='jobs')
        # pr_event can claim ownership before the push and dispatch can finish after it.
        if any(job['name'] == 'dispatch' and job['conclusion'] == 'success' and job.get('completed_at')
               for job in jobs):
            return True
    return False


def deferred(index, runs, pr):
    """This completed run deferred to an earlier run that was still running and not yet
    superseded when this run finished, so its consumer returned state_change=false.
    """
    candidate = runs[index]
    if candidate.get('status') != 'completed':
        return False
    done = when(candidate['updated_at'])
    for earlier_index in range(index):
        earlier = runs[earlier_index]
        still_running = earlier.get('status') != 'completed' or when(earlier['updated_at']) > done
        if still_running and not superseded(earlier, runs[earlier_index + 1:], pr, by=done):
            return True
    return False


def owner(runs, run, pr):
    """The run that carries a lifecycle event: the first run after it that could process it.

    A failed run, a run superseded by a push, or a run that finished while an earlier
    unsuperseded run was still in progress (and therefore deferred) hands the event to
    the next eligible run of the current head. An earlier unsuperseded run that is still running
    keeps the event undecided until it completes or a push supersedes it.
    A successful consumer dispatch keeps its existing ownership even if it finished after the push.
    """
    for index, candidate in enumerate(runs):
        if superseded(candidate, runs[index + 1:], pr):
            if candidate['id'] != run['id']:
                pushed_at = next((later['created_at'] for later in runs[index + 1:]
                                  if later['head_sha'] not in (candidate['head_sha'], pr.get('merge_commit_sha'))),
                                 run['created_at'])
                if lifecycle_dispatched(run['repository']['full_name'], candidate, pushed_at):
                    return candidate
            continue
        if candidate['id'] == run['id']:
            return candidate
        if candidate.get('status') != 'completed':
            return None
        if candidate.get('conclusion') == 'success' and not deferred(index, runs, pr):
            return candidate
    return None


def state_change(repo, run, pr):
    """Whether this run carries an open, close, reopen or draft change of the PR.

    The run itself does not say which activity started it, and a pull request can
    rewrite pr-activity.yml, so the activity is read from GitHub records instead: each
    lifecycle event near the run belongs to one PR activity run of the PR's head (see
    owner()). A label run shortly after an opening is therefore not a state change, a
    push right after an opening can carry that opening on the new head.
    """
    start = when(run['created_at'])
    times = [pr['created_at']] + ([pr['closed_at']] if pr.get('closed_at') else [])
    times += [event['created_at'] for event in
              api(f'repos/{repo}/issues/{pr["number"]}/events?per_page=100', paginate=True)
              if event.get('event') in STATE_EVENTS]
    for moment in sorted({when(t) for t in times}):
        if start - WINDOW <= moment <= start + timedelta(seconds=30):
            first = owner(runs_after(repo, run, moment), run, pr)
            if first is not None and first['id'] == run['id']:
                return True
    return False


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
