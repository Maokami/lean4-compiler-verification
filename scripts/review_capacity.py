"""Choose automated or manual review before starting a metered agent."""
import os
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


# Repository-wide daily AI credit budget. gh-aw's own guard counts each workflow
# separately and skips manual dispatches, so this gate reserves, before any model
# call, the per-run cap of every AI run that reached the model in the past 24 hours
# across all AI workflows (any actor), plus the cap of this run.
DEFAULT_DAILY_CREDIT_LIMIT = 300
# Threat detection (Haiku) runs outside the agent's max-ai-credits; reserve an
# allowance per run for it.
DETECTION_ALLOWANCE = 10
CREDIT_HISTORY_REQUEST_LIMIT = 80
WORKFLOW_SOURCE = Path(__file__).resolve().parents[1] / '.github' / 'workflows'


def credit_caps():
    """max-ai-credits of each AI workflow, read from its gh-aw source."""
    caps = {}
    for workflow in WORKFLOWS:
        found = re.search(r'^max-ai-credits:\s*(\d+)\s*$', (WORKFLOW_SOURCE / f'{workflow}.md').read_text(), re.M)
        if not found:
            raise ValueError(f'{workflow}.md has no max-ai-credits')
        caps[workflow] = int(found[1])
    return caps


def daily_credit_limit(env):
    value = (env.get('DAILY_AI_CREDIT_LIMIT') or '').strip()
    return int(value) if value.isdigit() else DEFAULT_DAILY_CREDIT_LIMIT


def agent_attempts_since(run, since, read):
    """Attempts of a run whose model step started after `since` (or may still start)."""
    run_path = f'repos/{REPO}/actions/runs/{int(run["id"])}'
    count = 0
    for attempt in range(1, int(run['run_attempt']) + 1):
        jobs = read(f'{run_path}/attempts/{attempt}/jobs?per_page=100')['jobs']
        agent_jobs = [job for job in jobs if job['name'] == 'agent']
        if not agent_jobs:
            # A queued or running attempt may still reach the model.
            count += run['status'] != 'completed' and attempt == int(run['run_attempt'])
            continue
        for job in agent_jobs:
            steps = [step for step in job.get('steps', []) if step['name'] == CLAUDE_EXECUTION_STEP]
            if job.get('status') != 'completed' and job.get('conclusion') is None and not steps:
                count += 1  # The agent job has started; its model step may follow.
            elif any(step['conclusion'] != 'skipped' and step.get('started_at')
                     and actions_timestamp(step['started_at']) >= since for step in steps):
                count += 1
    return count


def reserved_credits(now, current_run, read, caps):
    since = now - timedelta(hours=24)
    total = 0
    for workflow in WORKFLOWS:
        page = 1
        while True:
            runs = read(f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=100&page={page}')['workflow_runs']
            older = False
            for run in runs:
                if actions_timestamp(run['updated_at']) < since:
                    older = actions_timestamp(run['created_at']) < since
                    continue
                if str(run['id']) == str(current_run):
                    continue
                total += agent_attempts_since(run, since, read) * (caps[workflow] + DETECTION_ALLOWANCE)
            if older or len(runs) < 100:
                break
            page += 1
    return total


def credit_hold(workflow, env, now, read=None):
    """Hold this run when the repository's 24-hour AI credit budget cannot cover it."""
    read = read or bounded_history(CREDIT_HISTORY_REQUEST_LIMIT)
    caps = credit_caps()
    limit = daily_credit_limit(env)
    need = caps[workflow] + DETECTION_ALLOWANCE
    reserved = reserved_credits(now, env.get('GITHUB_RUN_ID'), read, caps)
    if reserved + need > limit:
        return (f'Repository daily AI credit budget: {reserved} reserved in the past 24 hours + {need} for this run '
                f'exceeds {limit}. Review can resume when earlier runs leave the 24-hour window.')
    return None


def hold_reason(workflow, env, now):
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode != 'auto':
        return f'TEXTBOOK_AI_MODE={mode}. Use the manual review queue.'
    if env.get('HAS_KEY') != 'true':
        return 'No Claude API credential is configured.'
    # The budget binds every run, including human dispatches and /revise requests;
    # raise the repository variable to spend more on a given day.
    try:
        budget = credit_hold(workflow, env, now)
    except (subprocess.CalledProcessError, KeyError, TypeError, ValueError):
        return HISTORY_UNAVAILABLE
    if budget:
        return budget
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
    workflow = parser.parse_args().workflow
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
