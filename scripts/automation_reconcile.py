"""Request a missed weekly review once, from default-branch state only.

GitHub may delay or drop scheduled events. When a weekly review has no rotation
run that actually reviewed by Tuesday 12:00 UTC of its rotation week (after the
last scheduled slot), dispatch it with chapter=auto.
The dispatched run follows the same rotation as the schedule, so it reviews the
exercise or chapter that the missed slot would have reviewed.

A dispatch by github-actions[bot] that did not lead to a review (for example a
capacity hold) may be repeated after 24 hours, at most twice a week.

It also recovers the follow-up of closed reader proposals. PR events reach
reader-feedback-followup.yml only through the PR activity workflow, which may
not run (a fork awaiting approval, a merge conflict, an edited or deleted
pr-activity.yml). Each trusted proposal closed in the last seven days gets one
`Recover PR #N follow-up` dispatch after a grace period; notices and the queue
resumption decide from current state, so a normal signal plus a recovery does
not repeat them.

From the schedule and a manual run only, it also recovers the verification of
open bot pull requests (template v0.4.1's needs_followup). Follow-ups whose
producer started from a public event only send notices, so a bot PR that an
Issue-triggered reader feedback run opened is verified here: one
`Recover missing textbook verification` dispatch (retry_failed=false) when an
open bot PR has no `Textbook verification` status or a stale pending one.
"""
from datetime import datetime, timedelta, timezone
import json
import os

from automation_common import BASE, REPO, VERIFICATION_CONTEXT, api, iter_pages, rotation_week, summary, week_start
from feedback_actions import needs_book_check, trusted_translation
from maintenance_status import WEEKLY, weekly_runs
from reader_feedback import automation_author, trusted_proposal

FOLLOWUP = 'reader-feedback-followup.yml'
RECOVERY_WINDOW = timedelta(days=7)
GRACE = timedelta(minutes=10)
MAX_REQUESTS = 3
VERIFY_TITLE = 'Recover missing textbook verification'


def enabled(workflow, env):
    if workflow == 'maintenance.yml':
        return env.get('TOY_JAX_WEEKLY') == 'true', 'TOY_JAX_WEEKLY is not true'
    if (env.get('TEXTBOOK_AI_MODE') or 'auto') != 'auto':
        return False, f'TEXTBOOK_AI_MODE={env.get("TEXTBOOK_AI_MODE")}'
    if env.get('HAS_KEY') != 'true':
        return False, 'no Claude API credential; the review would stop before the model'
    return True, ''


def decisions(now, env, read_week=None):
    read_week = read_week or weekly_runs
    for workflow, _ in WEEKLY:
        key = f'weekly-{workflow.split(".")[0]}-{week_start(rotation_week(now)).date().isoformat()}'
        allowed, why = enabled(workflow, env)
        if not allowed:
            yield workflow, key, False, why
            continue
        week = read_week(workflow, now)
        if not week['installed']:
            yield workflow, key, False, 'workflow is not on the default branch'
        elif week['ran']:
            yield workflow, key, False, 'this week already has a review'
        elif week.get('pending'):
            yield workflow, key, False, 'a rotation run is queued or running'
        elif week['reconciled']:
            yield workflow, key, False, f'already dispatched this week ({week.get("dispatches", 1)}); waiting or at the weekly limit'
        elif not week['overdue']:
            yield workflow, key, False, 'before the Tuesday 12:00 UTC deadline'
        else:
            yield workflow, key, True, 'no rotation run by the deadline'


def paid_wakeup(env=os.environ):
    """Whether this run may request paid AI work (template v0.4.1's merge_wakeup rule).

    Only the six-hourly schedule and a manual run qualify. Every other wake-up can
    start from a public event: an issue comment, PR activity from a fork, or a
    same-repository run that such an event started (triage, reader feedback,
    their follow-ups). A run's own repository does not show where its chain began,
    so those wake-ups never request paid AI work or bot PR verification. This book
    has no translation merging; the rule guards the weekly review dispatch, the
    verification recovery of open bot PRs and the reader feedback queue
    resumption of a closed-PR recovery. Closed-PR recoveries run on every
    wake-up, but from other wake-ups only for the notice (resume_queue=false).
    """
    return env.get('GITHUB_EVENT_NAME') in ('schedule', 'workflow_dispatch')


def when(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def recovery_title(number, resume=True):
    """The run name of a closed-PR recovery: a full one may resume the queue, a notice one may not."""
    return f'Recover PR #{number} follow-up' if resume else f'Recover PR #{number} notice'


def pr_head(pr):
    """The concurrency key that the PR activity follow-up of this PR uses."""
    repo = (pr['head'].get('repo') or {}).get('full_name')
    return f'{repo}:{pr["head"]["ref"]}' if repo else f'#{pr["number"]}'


def closed_pr_recoveries(now, read=api, closed=None, *, resume=True):
    """Yield (pr, dispatch, reason) for trusted proposals closed in the last seven days.

    A full recovery (resume=True, schedule or manual run) counts only full recoveries
    as receipts, so an earlier notice-only recovery never stops the queue resumption.
    A notice-only recovery counts both.
    """
    if closed is None:
        closed = iter_pages(f'repos/{REPO}/pulls?state=closed&base={BASE}&sort=updated&direction=desc')
    for pr in closed:
        if pr.get('updated_at') and now - when(pr['updated_at']) > RECOVERY_WINDOW:
            break  # Sorted by update time; anything older closed earlier still.
        if not pr.get('closed_at') or now - when(pr['closed_at']) > RECOVERY_WINDOW:
            continue
        if not trusted_proposal(pr):
            continue
        number = pr['number']
        if now - when(pr['closed_at']) < GRACE:
            yield pr, False, 'closed less than 10 minutes ago; PR activity may still arrive'
            continue
        runs = read(f'repos/{REPO}/actions/workflows/{FOLLOWUP}/runs?event=workflow_dispatch'
                    f'&created=%3E%3D{pr["closed_at"]}&per_page=100')['workflow_runs']
        titles = {recovery_title(number)} | (set() if resume else {recovery_title(number, False)})
        receipts = [r for r in runs if r.get('display_title') in titles]
        if any(r.get('conclusion') == 'success' for r in receipts):
            yield pr, False, 'already recovered after it closed'
        elif any(r.get('status') != 'completed' for r in receipts):
            yield pr, False, 'a recovery run is queued or running'
        elif len(receipts) >= MAX_REQUESTS:
            yield pr, False, f'{len(receipts)} recovery runs failed; stopped'
        else:
            yield pr, True, 'no successful follow-up recovery since it closed'


def bot_dispatch(run):
    """A workflow_dispatch that github-actions[bot] sent: a receipt of this reconciler."""
    return run.get('event') == 'workflow_dispatch' and (run.get('actor') or {}).get('login') == 'github-actions[bot]'


def failed_attempts(sha, receipts, read=api):
    """Failed recovery runs that wrote a Textbook verification status on this head SHA."""
    failed = {str(r['id']) for r in receipts if r.get('conclusion') != 'success' and r.get('id') is not None}
    if len(failed) < MAX_REQUESTS:
        return len(failed)
    prefix = f'https://github.com/{REPO}/actions/runs/'
    mine = {s['target_url'].removeprefix(prefix) for s in read(f'repos/{REPO}/commits/{sha}/statuses?per_page=100')
            if s.get('context') == VERIFICATION_CONTEXT and (s.get('target_url') or '').startswith(prefix)}
    return len(failed & mine)


def verification_recovery(now, read=api, opened=None, runs=None):
    """Return (dispatch, reason) for one `Recover missing textbook verification` run.

    An open same-repository bot proposal or translation draft needs it when its head
    has no `Textbook verification` status and no successful recovery ran since the
    PR last changed, or when its status is a stale pending one. A failing status
    is not retried (retry_failed=false). A recovery attempt belongs to a PR head
    only when that run wrote a `Textbook verification` status on the head SHA
    (its target_url names the run). Three failed attempts that belong to a head
    stop the requests for that PR until its head changes; failures of runs that
    verified other PRs, or that skipped this one while its own verification ran,
    never count against it.
    """
    if opened is None:
        opened = iter_pages(f'repos/{REPO}/pulls?state=open&base={BASE}&per_page=100')
    if runs is None:
        runs = read(f'repos/{REPO}/actions/workflows/{FOLLOWUP}/runs?event=workflow_dispatch&per_page=100')['workflow_runs']
    receipts = [r for r in runs if bot_dispatch(r) and r.get('display_title') == VERIFY_TITLE]
    if any(r.get('status') != 'completed' for r in receipts):
        return False, 'a verification recovery is queued or running'
    stopped = []
    for pr in opened:
        if (not automation_author(pr) or (pr['head'].get('repo') or {}).get('full_name') != REPO
                or pr['base']['ref'] != BASE or not (trusted_proposal(pr) or trusted_translation(pr))):
            continue
        if now - when(pr['updated_at']) < GRACE:
            continue  # Its own follow-up may still start the verification.
        sha = pr['head']['sha']
        if failed_attempts(sha, receipts, read) >= MAX_REQUESTS:
            stopped.append(pr['number'])
            continue
        since = [r for r in receipts if r['created_at'] >= pr['updated_at']]
        statuses = read(f'repos/{REPO}/commits/{sha}/status')['statuses']
        existing = next((s for s in statuses if s['context'] == VERIFICATION_CONTEXT), None)
        if existing:
            if needs_book_check(existing):
                return True, f'PR #{pr["number"]} has a stale pending verification'
        elif not any(r.get('conclusion') == 'success' for r in since):
            return True, f'PR #{pr["number"]} has no verification'
    if stopped:
        return False, (f'{MAX_REQUESTS} verification recoveries of the current head failed for '
                       + ', '.join(f'PR #{n}' for n in stopped) + '; stopped for them')
    return False, 'every open bot PR has a verification or is too recent'


def main():
    env = os.environ
    dry_run = env.get('RECONCILE_DRY_RUN') == 'true'
    now = datetime.now(timezone.utc)
    lines = ['Weekly review reconciliation' + (' · dry run' if dry_run else '')]
    paid = paid_wakeup(env)
    if not paid:
        lines.append(f'- weekly review · {env.get("GITHUB_EVENT_NAME")} cannot request it; '
                     'only the schedule or a manual run does')
        print(json.dumps({'weekly_review': False, 'reason': f'{env.get("GITHUB_EVENT_NAME")} cannot request it'}))
    for workflow, key, dispatch, why in (decisions(now, env) if paid else ()):
        action = 'dispatch chapter=auto' if dispatch else 'no action'
        if dispatch and not dry_run:
            api(f'repos/{REPO}/actions/workflows/{workflow}/dispatches',
                {'ref': BASE, 'inputs': {'chapter': 'auto'}})
            action = 'dispatched chapter=auto'
        lines.append(f'- `{key}` · {workflow} · {action} · {why}')
        print(json.dumps({'key': key, 'workflow': workflow, 'dispatch': dispatch, 'dry_run': dry_run, 'reason': why}))
    if paid:
        dispatch, why = verification_recovery(now)
        action = 'dispatch retry_failed=false' if dispatch else 'no action'
        if dispatch and not dry_run:
            api(f'repos/{REPO}/actions/workflows/{FOLLOWUP}/dispatches',
                {'ref': BASE, 'inputs': {'retry_failed': 'false'}})
            action = 'dispatched retry_failed=false'
        lines.append(f'- open bot PR verification · {FOLLOWUP} · {action} · {why}')
        print(json.dumps({'workflow': FOLLOWUP, 'verification_recovery': True, 'dispatch': dispatch,
                          'dry_run': dry_run, 'reason': why}))
    else:
        lines.append(f'- open bot PR verification · {env.get("GITHUB_EVENT_NAME")} cannot request it; '
                     'only the schedule or a manual run does')
    for pr, dispatch, why in closed_pr_recoveries(now, resume=paid):
        number = pr['number']
        action = ('dispatch follow-up' if paid else 'dispatch notice-only follow-up') if dispatch else 'no action'
        if dispatch and not dry_run:
            api(f'repos/{REPO}/actions/workflows/{FOLLOWUP}/dispatches',
                {'ref': BASE, 'inputs': {'pull_request': str(number), 'retry_failed': 'false',
                                         'pr_head': pr_head(pr), 'resume_queue': str(paid).lower()}})
            action = 'dispatched follow-up'
        lines.append(f'- PR #{number} · {FOLLOWUP} · {action} · {why}')
        print(json.dumps({'pull_request': number, 'dispatch': dispatch, 'dry_run': dry_run, 'reason': why}))
    summary('\n'.join(lines))


if __name__ == '__main__':
    main()
