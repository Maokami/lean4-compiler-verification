"""Choose automated or manual review before starting a metered agent."""
import os
import time
import json
import re
import subprocess
from datetime import datetime, timedelta, timezone
from pathlib import Path

from automation_common import BASE, CHAPTER_REVIEW_LABEL, DASHBOARD, FEEDBACK_LABEL, REPO, api

GUIDE = f'https://github.com/{REPO}/blob/{BASE}/docs/review-recovery.ko.md'
FAILURE_HOLD_WINDOW = timedelta(hours=24)
# Automatic (non-human) runs that reached the model, per UTC day. Human
# dispatches and human re-runs are explicit decisions and are not counted.
DAILY_AUTOMATIC_RUN_LIMITS = {
    'chapter-review': 2,
    'reader-feedback': 3,
    'korean-translation': 3,
    'maintenance-triage': 4,
}
WORKFLOWS = ('chapter-review', 'reader-feedback', 'korean-translation', 'maintenance-triage', 'pr-revision')
DAILY_HISTORY_REQUEST_LIMIT = 32
DAILY_HISTORY_LOOKBACK = timedelta(days=1)
CLAUDE_EXECUTION_STEP = 'Execute Claude Code CLI'
HISTORY_UNAVAILABLE = ('Actions run history is unavailable. '
                       'Check GitHub status, API rate limits and actions:read access.')
def actions_timestamp(value: str) -> datetime:
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def infra_start_failure(run_id, *, read=None):
    read = api if read is None else read
    jobs = read(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    failures = [(j['name'], s['name']) for j in jobs if j['conclusion'] == 'failure'
                for s in j.get('steps', []) if s['conclusion'] == 'failure']
    startup = {('agent', 'Download container images'), ('agent', 'Set up job')}
    return (any(failure in startup for failure in failures)
            and all(f in startup or f == ('conclusion', 'Handle agent failure') for f in failures)
            and all(j['name'] in ('agent', 'conclusion') for j in jobs if j['conclusion'] == 'failure'))


def recent_failure_hold(workflow: str, head_sha: str, now: datetime, *, read=None) -> tuple[dict, datetime] | None:
    """Return the failed run and hold expiry for this revision, or None."""
    read = api if read is None else read
    # A skipped/noop success must not mask a failed model run.
    since = now - FAILURE_HOLD_WINDOW
    page = 1
    while True:
        runs = read(f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=50&page={page}')['workflow_runs']
        for run in runs:
            created = actions_timestamp(run['created_at'])
            if created < since:
                return None
            if (run['conclusion'] == 'failure' and run['head_sha'] == head_sha
                    and not infra_start_failure(run['id'], read=read)):
                return run, created + FAILURE_HOLD_WINDOW
        if len(runs) < 50:
            return None
        page += 1


def human_dispatch(event: str | None, actor: str) -> bool:
    return event == 'workflow_dispatch' and human_actor(actor)


def human_actor(actor: str) -> bool:
    return bool(actor) and not actor.endswith('[bot]')


def automatic_agent_attempts(run, midnight, read):
    """Yield attempts that reached Claude today, including failed model steps."""
    run_path = f'repos/{REPO}/actions/runs/{int(run["id"])}'
    last_attempt = int(run['run_attempt'])
    # Whole-workflow concurrency keeps an in-progress attempt from racing this gate.
    # Earlier attempts of a re-run may still contain today's model step.
    completed_attempts = last_attempt if run['status'] == 'completed' else last_attempt - 1
    for attempt in range(1, completed_attempts + 1):
        attempt_path = f'{run_path}/attempts/{attempt}'
        if attempt == 1:
            if human_dispatch(run['event'], run['actor']['login']):
                continue
        else:
            record = read(attempt_path)
            actor = record['triggering_actor']['login']
            if human_actor(actor):
                continue
        jobs = read(f'{attempt_path}/jobs?per_page=100')['jobs']
        if any(step['name'] == CLAUDE_EXECUTION_STEP
               and step['conclusion'] != 'skipped'
               and step['started_at']
               and actions_timestamp(step['started_at']) >= midnight
               for job in jobs if job['name'] == 'agent' for step in job['steps']):
            yield attempt


def runs_with_possible_agent(runs, read):
    # Every candidate is checked through its jobs (actions:read). A check-suite
    # shortcut would need checks:read, which the intake jobs do not hold.
    yield from runs

def bounded_daily_history():
    return bounded_history(DAILY_HISTORY_REQUEST_LIMIT)


def bounded_history(limit):
    remaining = limit

    def read(path, payload=None):
        nonlocal remaining
        if remaining == 0:
            raise ValueError('Daily history request limit reached')
        remaining -= 1
        return api(path) if payload is None else api(path, payload)

    return read


def daily_limit_reached(workflow, midnight, limit, read):
    # Include yesterday's queued runs and the reconciler's cross-midnight
    # retries (it only requests retries of runs created within six hours).
    oldest = midnight - DAILY_HISTORY_LOOKBACK
    count = 0
    page = 1
    seen_runs = set()
    while True:
        # The unfiltered list avoids the search index delay for recent runs.
        path = f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=100&page={page}'
        runs = read(path)['workflow_runs']
        candidates = []
        reached_oldest = False
        for run in runs:
            if actions_timestamp(run['created_at']) < oldest:
                reached_oldest = True
                break
            if actions_timestamp(run['updated_at']) < midnight:
                continue
            # New queued runs may shift an already-read run onto the next page.
            if run['id'] in seen_runs:
                continue
            seen_runs.add(run['id'])
            candidates.append(run)
        for run in runs_with_possible_agent(candidates, read):
            for _ in automatic_agent_attempts(run, midnight, read):
                count += 1
                if count >= limit:
                    return True
        if reached_oldest or len(runs) < 100:
            return False
        page += 1


# Repository-wide daily AI credit budget (owner: 300 AIC). gh-aw's own guard counts
# each workflow separately and skips manual dispatches, so the repository keeps one
# ledger of claims instead. A run that has work (after its intake) records a claim
# artifact for its attempt, waits for concurrent claims to become visible, then is
# admitted only if every earlier claim in the past 24 hours that is still open or
# reached the model, plus its own, fits the limit. Claims are ordered by creation,
# so among concurrent requests the earliest one that fits always proceeds. An
# attempt that ended without starting the model releases its claim.
DEFAULT_DAILY_CREDIT_LIMIT = 300
CLAIM_PREFIX = 'ai-budget-claim-'
CLAIM_FILE = 'ai-budget-claim.json'
CLAIM_SETTLE_SECONDS = 20
CLAIM = re.compile(CLAIM_PREFIX + r'(?P<run>\d+)-(?P<attempt>\d+)-(?P<workflow>[a-z-]+)-(?P<credits>\d+)$')
CREDIT_HISTORY_REQUEST_LIMIT = 80
WORKFLOW_SOURCE = Path(__file__).resolve().parents[1] / '.github' / 'workflows'


def credit_caps():
    """Per-run AI credits of each workflow: the agent's max-ai-credits plus the threat
    detection's max-ai-credits, both read from the gh-aw source."""
    caps = {}
    for workflow in WORKFLOWS:
        text = (WORKFLOW_SOURCE / f'{workflow}.md').read_text()
        agent = re.search(r'^max-ai-credits:\s*(\d+)\s*$', text, re.M)
        detection = re.search(r'^  threat-detection:\n(?:    .*\n)*?    max-ai-credits:\s*(\d+)\s*$', text, re.M)
        if not agent or not detection:
            raise ValueError(f'{workflow}.md must set max-ai-credits for the agent and the threat detection')
        caps[workflow] = int(agent[1]) + int(detection[1])
    return caps


def daily_credit_limit(env):
    value = (env.get('DAILY_AI_CREDIT_LIMIT') or '').strip()
    return int(value) if value.isdigit() else DEFAULT_DAILY_CREDIT_LIMIT


def claim_name(workflow, env):
    return f'{CLAIM_PREFIX}{int(env["GITHUB_RUN_ID"])}-{int(env["GITHUB_RUN_ATTEMPT"])}-{workflow}-{credit_caps()[workflow]}'


def write_claim(workflow, env):
    """Write the claim file and its artifact name; the workflow uploads it next."""
    name = claim_name(workflow, env)
    Path(env['RUNNER_TEMP'], CLAIM_FILE).write_text(json.dumps({'claim': name}) + '\n')
    return name


def claims(now, read):
    """Claims of the past 24 hours, oldest first: (created, run, attempt, workflow, credits)."""
    since = now - timedelta(hours=24)
    found = []
    for page in range(1, 11):
        artifacts = read(f'repos/{REPO}/actions/artifacts?per_page=100&page={page}')['artifacts']
        for artifact in artifacts:
            created = actions_timestamp(artifact['created_at'])
            match = CLAIM.match(artifact['name'])
            if match and created >= since and not artifact.get('expired'):
                found.append((created, int(match['run']), int(match['attempt']), match['workflow'],
                              int(match['credits'])))
        if len(artifacts) < 100 or actions_timestamp(artifacts[-1]['created_at']) < since:
            return sorted(found)
    raise ValueError('Too many artifacts to read the credit claims')


def released(run_id, attempt, read):
    """A completed attempt whose model step never started frees its claim."""
    path = f'repos/{REPO}/actions/runs/{run_id}/attempts/{attempt}'
    if read(path)['status'] != 'completed':
        return False
    jobs = read(f'{path}/jobs?per_page=100')['jobs']
    for job in jobs:
        if job['name'] != 'agent':
            continue
        for step in job.get('steps', []):
            if step['name'] == CLAUDE_EXECUTION_STEP and (
                    step.get('started_at') or step.get('conclusion') not in (None, 'skipped')):
                return False
    return True


def admit(workflow, env, now, read=None, sleep=time.sleep):
    """Return (admitted, message) for this attempt's claim."""
    read = read or bounded_history(CREDIT_HISTORY_REQUEST_LIMIT)
    sleep(int(env.get('CLAIM_SETTLE_SECONDS', CLAIM_SETTLE_SECONDS)))
    limit = daily_credit_limit(env)
    mine = (int(env['GITHUB_RUN_ID']), int(env['GITHUB_RUN_ATTEMPT']))
    ledger = claims(now, read)
    position = next((i for i, c in enumerate(ledger) if (c[1], c[2]) == mine), None)
    if position is None:
        return False, 'This attempt\'s credit claim is not visible yet. No model was called; retry later.'
    need = ledger[position][4]
    reserved = sum(c[4] for c in ledger[:position] if not released(c[1], c[2], read))
    if reserved + need > limit:
        return False, (f'Repository daily AI credit budget: {reserved} claimed earlier in the past 24 hours + {need} '
                       f'for this run exceeds {limit}. Review can resume when earlier claims leave the 24-hour window.')
    return True, f'Admitted: {reserved} claimed earlier + {need} for this run within {limit}.'


def hold_reason(workflow, env, now):
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode != 'auto':
        return f'TEXTBOOK_AI_MODE={mode}. Use the manual review queue.'
    if env.get('HAS_KEY') != 'true':
        return 'No Claude API credential is configured.'
    if workflow == 'pr-revision':
        return None  # Each admitted request is an explicit owner retry, not a timer.
    limit = DAILY_AUTOMATIC_RUN_LIMITS.get(workflow)
    automatic_retry = limit and int(env.get('GITHUB_RUN_ATTEMPT', '1')) > 1
    if automatic_retry:
        actor = env.get('GITHUB_TRIGGERING_ACTOR', '')
        if human_actor(actor):
            return None
    elif human_dispatch(env.get('GITHUB_EVENT_NAME'), env.get('GITHUB_ACTOR', '')):
        return None
    read = bounded_daily_history() if limit else api
    try:
        failure = recent_failure_hold(workflow, env['GITHUB_SHA'], now, read=read)
        if failure is not None:
            run, _ = failure
            return f'This workflow failed on this revision during the past 24 hours ({run["html_url"]}).'
        if limit:
            midnight = now.astimezone(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
            if automatic_retry:
                original = read(f'repos/{REPO}/actions/runs/{int(env["GITHUB_RUN_ID"])}')
                if actions_timestamp(original['created_at']) < midnight - DAILY_HISTORY_LOOKBACK:
                    return 'The original run is outside the automatic history window. Use a manual dispatch.'
            if daily_limit_reached(workflow, midnight, limit, read):
                return f'UTC daily automatic run limit ({limit}) reached. Automatic review can resume after 00:00 UTC.'
    except subprocess.CalledProcessError:
        return HISTORY_UNAVAILABLE
    except (KeyError, TypeError, ValueError):
        if limit is None:
            raise
        return HISTORY_UNAVAILABLE
    return None


def manual_queue(workflow):
    repo = 'https://github.com/' + REPO
    feedback = f'{repo}/issues?q=is%3Aopen+label%3A%22{FEEDBACK_LABEL.replace(" ", "+")}%22'
    if workflow == 'reader-feedback':
        try:
            from reader_feedback import collect
            items = collect()
        except (ImportError, subprocess.CalledProcessError, RuntimeError, ValueError):
            return f'Queue lookup unavailable. [Open corrections on GitHub]({feedback}).'
        links = [f'- [{item["kind"]} #{item["number"]}]({item["url"]}) · revision `{item["key"][:12]}`' for item in items]
        return f'Pending feedback ({len(items)})' + ('\n\n' + '\n'.join(links) if links else '')
    if workflow == 'chapter-review':
        reviews = f'{repo}/issues?q=label%3A%22{CHAPTER_REVIEW_LABEL.replace(" ", "+")}%22'
        return (f'[Chapter review issues]({reviews}) · local queue: '
                '`python3 scripts/chapter_review_intake.py --queue` · '
                '[review guidance](' + f'{repo}/blob/{BASE}/verso/chapter-review.ko.md)')
    if workflow == 'korean-translation':
        return f'[Translation queue and offline commands]({repo}/blob/{BASE}/docs/korean-translation.ko.md)'
    if workflow == 'maintenance-triage':
        return f'[Maintainer dashboard]({repo}/issues/{DASHBOARD}) · [Open proposals]({repo}/pulls)'
    return f'[Open corrections]({feedback})'


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workflow', choices=WORKFLOWS)
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument('--claim', action='store_true', help='write this attempt\'s credit claim (work was found)')
    stage.add_argument('--admit', action='store_true', help='admit this attempt within the repository budget')
    args = parser.parse_args()
    workflow = args.workflow
    output = os.environ.get('GITHUB_OUTPUT')
    if args.claim:
        name = write_claim(workflow, os.environ)
        if output:
            with Path(output).open('a') as out:
                print(f'name={name}', file=out)
        print(name)
        return
    if args.admit:
        try:
            admitted, message = admit(workflow, os.environ, datetime.now(timezone.utc))
        except (subprocess.CalledProcessError, KeyError, TypeError, ValueError):
            admitted, message = False, HISTORY_UNAVAILABLE
        if output:
            with Path(output).open('a') as out:
                print('admitted=' + str(admitted).lower(), file=out)
        print(('admitted · ' if admitted else 'held · ') + message)
        with Path(os.environ.get('GITHUB_STEP_SUMMARY', os.devnull)).open('a') as summary:
            print(message if admitted else f'**Manual review available** · {message}\n\n{manual_queue(workflow)}\n\n'
                  f'[Open the queue and recovery options]({GUIDE}). No model was called.', file=summary)
        return
    reason = hold_reason(workflow, os.environ, datetime.now(timezone.utc))
    # Without GITHUB_OUTPUT (a local dry run) print the decision instead.
    output = os.environ.get('GITHUB_OUTPUT')
    if output:
        with Path(output).open('a') as out:
            print('ready=' + str(reason is None).lower(), file=out)
    print('ready=' + str(reason is None).lower() + (f' · {reason}' if reason else ''))
    if reason:
        with Path(os.environ.get('GITHUB_STEP_SUMMARY', os.devnull)).open('a') as summary:
            print(f'**Manual review available** · {reason}\n\n{manual_queue(workflow)}\n\n'
                  f'[Open the queue and recovery options]({GUIDE}). Feedback remains on GitHub. '
                  'No model was called.', file=summary)


if __name__ == '__main__':
    main()
