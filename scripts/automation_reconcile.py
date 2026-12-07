"""Request a missed weekly review once, from default-branch state only.

GitHub may delay or drop scheduled events. When a weekly review has no rotation
run that actually reviewed by Tuesday 12:00 UTC of its rotation week (after the
last scheduled slot), dispatch it with chapter=auto.
The dispatched run follows the same rotation as the schedule, so it reviews the
exercise or chapter that the missed slot would have reviewed.

A dispatch by github-actions[bot] that did not lead to a review (for example a
capacity hold) may be repeated after 24 hours, at most twice a week.
"""
from datetime import datetime, timezone
import json
import os

from automation_common import BASE, REPO, api, rotation_week, summary, week_start
from maintenance_status import WEEKLY, weekly_runs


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


def main():
    env = os.environ
    dry_run = env.get('RECONCILE_DRY_RUN') == 'true'
    now = datetime.now(timezone.utc)
    lines = ['Weekly review reconciliation' + (' · dry run' if dry_run else '')]
    for workflow, key, dispatch, why in decisions(now, env):
        action = 'dispatch chapter=auto' if dispatch else 'no action'
        if dispatch and not dry_run:
            api(f'repos/{REPO}/actions/workflows/{workflow}/dispatches',
                {'ref': BASE, 'inputs': {'chapter': 'auto'}})
            action = 'dispatched chapter=auto'
        lines.append(f'- `{key}` · {workflow} · {action} · {why}')
        print(json.dumps({'key': key, 'workflow': workflow, 'dispatch': dispatch, 'dry_run': dry_run, 'reason': why}))
    summary('\n'.join(lines))


if __name__ == '__main__':
    main()
