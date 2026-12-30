"""Choose automated or manual review before starting a metered agent."""
import json
import os
import re
import subprocess
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

from automation_common import BASE, CHAPTER_REVIEW_LABEL, DASHBOARD, FEEDBACK_LABEL, REPO, api

GUIDE = f'https://github.com/{REPO}/blob/{BASE}/docs/review-recovery.ko.md'
FAILURE_HOLD_WINDOW = timedelta(hours=24)
# Automatic (non-human) runs that reached the model, per UTC day. Human
# dispatches and human re-runs are explicit decisions and are not counted.
DAILY_AUTOMATIC_RUN_LIMITS = {
    'chapter-review': 1,
    'reader-feedback': 1,
    'korean-translation': 1,
    'maintenance-triage': 2,
}
WORKFLOWS = ('chapter-review', 'reader-feedback', 'korean-translation', 'maintenance-triage', 'pr-revision')
DAILY_HISTORY_REQUEST_LIMIT = 32
# An automatic attempt may start the model only when its run was created on or after
# 00:00 UTC yesterday (RUN_AGE_LIMIT). The daily count reads runs created one day
# earlier still (DAILY_HISTORY_LOOKBACK), so every admitted model step, including one
# that starts just after the next midnight, lies inside every later count. An older
# run (a long wait in the shared queue, or a bot retry of an old run) is held; a new
# automatic run or a manual dispatch picks up the work.
RUN_AGE_LIMIT = timedelta(days=1)
DAILY_HISTORY_LOOKBACK = RUN_AGE_LIMIT + timedelta(days=1)
OLD_RUN = ('This run was created before 00:00 UTC yesterday, outside the automatic run history. '
           'A new automatic run or a manual dispatch will pick up the work.')
CLAUDE_EXECUTION_STEP = 'Execute Claude Code CLI'
HISTORY_UNAVAILABLE = ('Actions run history is unavailable. '
                       'Check GitHub status, API rate limits and actions:read access.')
ANTHROPIC_MODELS_URL = 'https://api.anthropic.com/v1/models?limit=1'
ANTHROPIC_API_VERSION = '2023-06-01'
ANTHROPIC_PREFLIGHT_TIMEOUT_SECONDS = 5
OAUTH_TOKEN_MISMATCH = (
    'ANTHROPIC_API_KEY uses an OAuth token prefix (sk-ant-oat*), which the Anthropic API rejects. '
    'Configure an Anthropic Console API key instead.'
)
MALFORMED_API_KEY = (
    'ANTHROPIC_API_KEY contains whitespace or non-ASCII characters. '
    'Re-save the raw Anthropic Console API key without spaces or newlines.'
)


def actions_timestamp(value: str) -> datetime:
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def anthropic_key_problem(env, *, opener=None) -> str | None:
    """Validate ANTHROPIC_API_KEY when present in env without logging any secret bytes."""
    if 'ANTHROPIC_API_KEY' not in env:
        return None
    raw_key = env.get('ANTHROPIC_API_KEY') or ''
    if not raw_key:
        return 'No Claude API credential is configured.'
    if not raw_key.isascii() or any(ch.isspace() for ch in raw_key):
        return MALFORMED_API_KEY
    if raw_key.startswith('sk-ant-oat'):
        return OAUTH_TOKEN_MISMATCH
    open_url = urllib.request.urlopen if opener is None else opener
    request = urllib.request.Request(
        ANTHROPIC_MODELS_URL,
        headers={
            'x-api-key': raw_key,
            'anthropic-version': ANTHROPIC_API_VERSION,
            'accept': 'application/json',
        },
        method='GET',
    )
    try:
        with open_url(request, timeout=ANTHROPIC_PREFLIGHT_TIMEOUT_SECONDS) as response:
            status = getattr(response, 'status', 200)
            if status in (401, 403):
                return (f'Anthropic API key preflight failed with HTTP {status} on /v1/models. '
                        'Rotate or verify ANTHROPIC_API_KEY.')
    except urllib.error.HTTPError as exc:
        code = exc.code
        try:
            exc.close()
        except Exception:
            pass
        if code in (401, 403):
            return (f'Anthropic API key preflight failed with HTTP {code} on /v1/models. '
                    'Rotate or verify ANTHROPIC_API_KEY.')
    except (urllib.error.URLError, TimeoutError, OSError):
        # Transient network issues do not prove an invalid key; let normal retry semantics apply.
        return None
    return None


def infra_start_failure(run_id, *, read=None):
    read = api if read is None else read
    jobs = read(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    failures = [(j['name'], s['name']) for j in jobs if j['conclusion'] == 'failure'
                for s in j.get('steps', []) if s['conclusion'] == 'failure']
    startup = {('agent', 'Download container images'), ('agent', 'Set up job')}
    return (any(failure in startup for failure in failures)
            and all(f in startup or f == ('conclusion', 'Handle agent failure') for f in failures)
            and all(j['name'] in ('agent', 'conclusion') for j in jobs if j['conclusion'] == 'failure'))


def _excluded_feedback_issue(issue) -> bool:
    try:
        from reader_feedback import automatic_exclusion
        return bool(automatic_exclusion(issue))
    except ImportError:
        return False


def _is_open_feedback_issue(issue) -> bool:
    return (
        isinstance(issue, dict)
        and 'pull_request' not in issue
        and issue.get('state', 'open') == 'open'
        and not _excluded_feedback_issue(issue)
        and any(
            isinstance(label, dict) and label.get('name') == FEEDBACK_LABEL
            for label in issue.get('labels', [])
        )
        and bool(issue.get('created_at'))
    )


def feedback_issue_newer_than(failed_created: datetime, env, read) -> bool:
    """Scope reader-feedback failure holds per issue so newer feedback issues are not blocked."""
    event_path = env.get('GITHUB_EVENT_PATH')
    if not event_path:
        return False
    try:
        event = json.loads(Path(event_path).read_text(encoding='utf-8'))
    except (OSError, ValueError, TypeError):
        return False
    if not isinstance(event, dict):
        return False
    event_name = env.get('GITHUB_EVENT_NAME', '')
    if event_name in ('issues', 'issue_comment'):
        issue = event.get('issue')
        if not _is_open_feedback_issue(issue):
            return False
        return actions_timestamp(issue['created_at']) > failed_created
    if event_name in ('schedule', 'workflow_dispatch'):
        label = FEEDBACK_LABEL.replace(' ', '%20')
        issues = read(
            f'repos/{REPO}/issues?state=open&labels={label}&sort=created&direction=desc&per_page=30'
        )
        if not isinstance(issues, list):
            return False
        return any(
            'pull_request' not in item
            and not _excluded_feedback_issue(item)
            and item.get('created_at')
            and actions_timestamp(item['created_at']) > failed_created
            for item in issues
            if isinstance(item, dict)
        )
    return False


def recent_failure_hold(
    workflow: str,
    head_sha: str,
    now: datetime,
    *,
    read=None,
    env=None,
) -> tuple[dict, datetime] | None:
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
                if (workflow == 'reader-feedback'
                        and env is not None
                        and feedback_issue_newer_than(created, env, read)):
                    return None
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


def run_too_old(env, midnight):
    """Whether this automatic attempt's run is older than the runs a later count reads."""
    run = api(f'repos/{REPO}/actions/runs/{int(env["GITHUB_RUN_ID"])}')
    return actions_timestamp(run['created_at']) < midnight - RUN_AGE_LIMIT


def daily_limit_reached(workflow, midnight, limit, read):
    # Include runs that waited across midnight and their retries (RUN_AGE_LIMIT).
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


# Daily AI spending bound (owner: 300 AIC). All AI workflows share one concurrency
# group, so one model runs at a time. Every run is capped in its gh-aw source
# (agent max-ai-credits + threat-detection max-ai-credits), and automatic runs are
# capped per UTC day above, so the automatic daily maximum is the sum of
# cap x daily runs over the workflows (docs/maintenance.md). The cap is checked in
# pre-activation and again by a gate step inside the agent job, which a re-run of
# the failed agent job also repeats.
DAILY_CREDIT_LIMIT = 300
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


def automatic_daily_bound():
    """Worst automatic AI spending in one UTC day: per-run cap x daily runs."""
    caps = credit_caps()
    return {workflow: caps[workflow] * DAILY_AUTOMATIC_RUN_LIMITS.get(workflow, 0) for workflow in WORKFLOWS}


def gate_reason(workflow, env, now):
    """The agent job's own check, repeated when only the agent job is re-run."""
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode != 'auto':
        return f'TEXTBOOK_AI_MODE={mode}.'
    key_problem = anthropic_key_problem(env)
    if key_problem is not None:
        return key_problem
    limit = DAILY_AUTOMATIC_RUN_LIMITS.get(workflow)
    if limit is None:
        return None  # /revise: each request is an explicit owner decision.
    attempt = int(env.get('GITHUB_RUN_ATTEMPT', '1'))
    human = (human_actor(env.get('GITHUB_TRIGGERING_ACTOR', '')) if attempt > 1
             else human_dispatch(env.get('GITHUB_EVENT_NAME'), env.get('GITHUB_ACTOR', '')))
    if human:
        return None
    midnight = now.astimezone(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
    try:
        # First attempts and re-runs alike: a later count must be able to see this attempt.
        if run_too_old(env, midnight):
            return OLD_RUN
        # Earlier attempts of this run are completed and counted; this attempt is not.
        if daily_limit_reached(workflow, midnight, limit, bounded_daily_history()):
            return f'UTC daily automatic run limit ({limit}) reached before the model step.'
    except (subprocess.CalledProcessError, KeyError, TypeError, ValueError):
        return HISTORY_UNAVAILABLE
    return None


def hold_reason(workflow, env, now):
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode != 'auto':
        return f'TEXTBOOK_AI_MODE={mode}. Use the manual review queue.'
    if env.get('HAS_KEY') != 'true':
        return 'No Claude API credential is configured.'
    key_problem = anthropic_key_problem(env)
    if key_problem is not None:
        return key_problem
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
        failure = recent_failure_hold(workflow, env['GITHUB_SHA'], now, read=read, env=env)
        if failure is not None:
            run, _ = failure
            return f'This workflow failed on this revision during the past 24 hours ({run["html_url"]}).'
        if limit:
            midnight = now.astimezone(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
            if run_too_old(env, midnight):
                return OLD_RUN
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
    parser.add_argument('--gate', action='store_true',
                        help='agent-job check: fail before the model step when the daily cap is reached')
    args = parser.parse_args()
    workflow = args.workflow
    if args.gate:
        reason = gate_reason(workflow, os.environ, datetime.now(timezone.utc))
        if reason:
            with Path(os.environ.get('GITHUB_STEP_SUMMARY', os.devnull)).open('a') as summary:
                print(f'**Model step not started** · {reason}\n\n{manual_queue(workflow)}\n\n'
                      f'[Open the queue and recovery options]({GUIDE}).', file=summary)
            raise SystemExit(f'gate: {reason}')
        print('gate: model step allowed')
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
