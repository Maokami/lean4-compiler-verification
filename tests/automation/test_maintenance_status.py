import hashlib
import json
import re
import os
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.error import URLError

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
import automation_reconcile as reconcile  # noqa: E402
import maintenance_status as status  # noqa: E402

SUNDAY = datetime(2026, 12, 6, tzinfo=timezone.utc)


def runs_api(runs, review='success'):
    """Workflow run lists (newest first, 100 a page), plus jobs whose review/agent job ended with `review`."""
    def api(path):
        if '/jobs' in path:
            return {'jobs': [{'name': 'review', 'conclusion': review}, {'name': 'agent', 'conclusion': review}]}
        found = re.search(r'[?&]page=(\d+)', path)
        page = int(found[1]) if found else 1
        listed = [r for r in runs if 'event=schedule' not in path or r['event'] == 'schedule']
        size = 1 if 'per_page=1&' in path + '&' else 100
        return {'workflow_runs': listed[(page - 1) * size:page * size]}
    return api


def run(run_id, created, *, title='Chapter maintenance · auto', event='schedule', status_='completed',
        conclusion='success', actor='Maokami'):
    return {'id': run_id, 'created_at': created.isoformat().replace('+00:00', 'Z'), 'display_title': title,
            'event': event, 'status': status_, 'conclusion': conclusion, 'actor': {'login': actor}}


class StatusFactsTests(unittest.TestCase):
    def test_events_that_refresh(self):
        self.assertTrue(status.qualifies('schedule', {}))
        # Pull request events arrive as PR activity runs, forks included; the dashboard reads only the API.
        self.assertFalse(status.qualifies('pull_request_target', {}))
        self.assertFalse(status.qualifies('pull_request', {}))
        activity = {'workflow_run': {'name': 'PR activity', 'path': status.PR_ACTIVITY, 'event': 'pull_request',
                                     'head_repository': {'full_name': 'reader/fork'}}}
        self.assertTrue(status.qualifies('workflow_run', activity))
        for change in ({'path': '.github/workflows/other.yml'}, {'event': 'push'}):
            self.assertFalse(status.qualifies('workflow_run', {'workflow_run': activity['workflow_run'] | change}))
        self.assertFalse(status.qualifies('issue_comment', {'issue': {'number': status.DASHBOARD}}))
        self.assertTrue(status.qualifies('issues', {'issue': {'number': 2}}))
        own = {'workflow_run': {'name': 'Chapter maintenance · auto', 'display_title': 'Chapter maintenance · auto',
                                'path': '.github/workflows/maintenance.yml', 'head_repository': {'full_name': status.REPO}}}
        self.assertTrue(status.qualifies('workflow_run', own))
        fork = {'workflow_run': {'name': 'Verify textbook', 'path': '.github/workflows/book.yml',
                                 'head_repository': {'full_name': 'someone/fork'}}}
        self.assertFalse(status.qualifies('workflow_run', fork))
        self.assertFalse(status.qualifies('workflow_run', {'workflow_run': {
            'name': 'Verify textbook', 'path': '.github/workflows/other.yml', 'head_repository': {'full_name': status.REPO}}}))

    def test_producers_are_identified_by_path_not_by_run_name(self):
        # workflow_run.name carries the producer's run-name (template v0.5.1, actions/runner#4141):
        # these completed runs never matched the workflow names before.
        for path, title in (('.github/workflows/chapter-review.lock.yml', 'Continuous chapter review · auto'),
                            ('.github/workflows/maintenance.yml', 'Chapter maintenance · 03'),
                            ('.github/workflows/reader-feedback-followup.yml',
                             f'PR activity ({status.REPO}) - Fix chapter 2'),
                            ('.github/workflows/reader-feedback-followup.yml', 'Recover PR #30 follow-up'),
                            ('.github/workflows/reader-feedback-followup.yml', 'Reader feedback notices (public event)')):
            run = {'name': title, 'display_title': title, 'path': path, 'head_repository': {'full_name': status.REPO}}
            self.assertTrue(status.qualifies('workflow_run', {'workflow_run': run}), title)

    def test_verification_combines_bot_status_and_check_run(self):
        status_ok = [{'context': 'Textbook verification', 'state': 'success'}]
        check_fail = [{'name': 'Textbook verification', 'status': 'completed', 'conclusion': 'failure'}]
        other = [{'name': 'verify', 'status': 'completed', 'conclusion': 'success'}]
        self.assertEqual(status.textbook_result([], other), '결과 없음')
        self.assertEqual(status.textbook_result(status_ok, other), '통과')
        self.assertEqual(status.textbook_result(status_ok, check_fail), '실패')
        self.assertEqual(status.textbook_result([{'context': 'Textbook verification', 'state': 'pending'}], []), '진행 중')

    def test_weekly_state_uses_the_rotation_week_and_tuesday_deadline(self):
        runs = [run(3, SUNDAY + timedelta(days=1, hours=1)),
                run(2, SUNDAY - timedelta(days=6), title='Chapter maintenance · 03', event='workflow_dispatch'),
                run(1, SUNDAY - timedelta(days=6))]
        with patch.object(status, 'api', side_effect=runs_api(runs)):
            week = status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=1, hours=2))
        self.assertEqual((week['week_start'], week['ran'], week['overdue'], week['installed']),
                         ('2026-12-06', True, False, True))
        self.assertEqual(week['last_schedule']['id'], 3)
        for runs_this_week, moment, ran, overdue in (
                ([], SUNDAY + timedelta(days=1, hours=23), False, False),
                # The last slot is Tuesday 07:53 UTC; the deadline waits until 12:00.
                ([], SUNDAY + timedelta(days=2), False, False),
                ([], SUNDAY + timedelta(days=2, hours=12), False, True),
                ([run(4, SUNDAY + timedelta(days=1), conclusion='failure')], SUNDAY + timedelta(days=3), False, True),
                # A running rotation run is pending: neither reviewed nor overdue.
                ([run(5, SUNDAY + timedelta(days=2), status_='in_progress', conclusion=None)], SUNDAY + timedelta(days=3), False, False),
                ([run(6, SUNDAY + timedelta(days=1), title='Chapter maintenance · 02', event='workflow_dispatch')],
                 SUNDAY + timedelta(days=3), False, True)):
            with self.subTest(runs=runs_this_week, moment=moment), patch.object(
                    status, 'api', side_effect=runs_api(runs_this_week + runs[1:])):
                week = status.weekly_runs('maintenance.yml', moment)
                self.assertEqual((week['ran'], week['overdue']), (ran, overdue))

    def test_missing_workflow_is_reported_not_raised(self):
        missing = subprocess.CalledProcessError(1, ['gh'], stderr='gh: Not Found (HTTP 404)')
        with patch.object(status, 'api', side_effect=missing):
            week = status.weekly_runs('chapter-review.lock.yml', SUNDAY)
        self.assertEqual((week['installed'], week['overdue']), (False, False))
        with patch.object(status, 'api', side_effect=subprocess.CalledProcessError(1, ['gh'], stderr='HTTP 500')):
            with self.assertRaises(subprocess.CalledProcessError):
                status.weekly_runs('chapter-review.lock.yml', SUNDAY)

    def test_public_release_comparison(self):
        self.assertEqual(status.public_release('a' * 40, lambda url: {'source_commit': 'a' * 40})['state'], 'current')
        self.assertEqual(status.public_release('a' * 40, lambda url: {'source_commit': 'b' * 40}),
                         {'state': 'behind', 'served': 'b' * 40})

        def offline(url):
            raise URLError('offline')
        self.assertEqual(status.public_release('a' * 40, offline)['state'], 'unavailable')
        self.assertEqual(status.PUBLIC_RELEASE_URL,
                         'https://maokami.github.io/lean4-compiler-verification/release.json')

    def test_translation_fallback_reads_headers_when_translation_py_fails(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'verso/ToyJaxBook/Translations').mkdir(parents=True)
            (root / 'verso/translation.py').write_text('raise ImportError("broken")\n')
            english = 'English\n'
            (root / 'verso/ToyJaxBook/Ch01.lean').write_text(english)
            (root / 'verso/ToyJaxBook/Ch02.lean').write_text('Changed\n')
            (root / 'verso/ToyJaxBook/Ch03.lean').write_text(english)
            stamp = hashlib.sha256(english.encode()).hexdigest()
            header = f'-- English SHA-256: {stamp}\n-- Terminology SHA-256: {"0" * 64}\n'
            for chapter in ('01', '02'):
                (root / f'verso/ToyJaxBook/Translations/Ch{chapter}.lean').write_text(header + '한국어\n')
            (root / 'verso/ToyJaxBook/Translations/Ch03.lean').write_text('한국어\n')
            with patch.object(status, 'ROOT', root), patch.dict(sys.modules, {'translation': None}):
                states, source = status.translation_states()
        self.assertEqual(source, 'header')
        self.assertEqual(states, {'00': 'missing', '01': 'english-current', '02': 'stale', '03': 'unknown',
                                  '04': 'missing', '05': 'missing', '06': 'missing', '07': 'missing',
                                  '08': 'missing', '09': 'missing', '10': 'missing'})

    def test_translation_states_use_translation_py_when_available(self):
        states, source = status.translation_states()
        self.assertEqual(source, 'translation.py')
        self.assertEqual(set(states), set(status.CHAPTERS))
        self.assertTrue(set(states.values()) <= {'current', 'stale', 'missing'})

    def test_cell_neutralizes_reader_markup(self):
        self.assertEqual(status.cell('[x](y) @user `c` |<b>'), '&#91;x&#93;(y) &#64;user &#96;c&#96; &#124;&lt;b&gt;')


def data(**changes):
    week = {'week_start': '2026-12-06', 'installed': True, 'ran': False, 'reconciled': False, 'runs': [],
            'last_schedule': None, 'overdue': True}
    value = {'issues': [{'number': 2, 'title': '교정 [링크](x)', 'labels': ['textbook feedback']}],
             'prs': [{'number': 9, 'title': 'PR', 'draft': True, 'sha': 'f' * 40, 'verification': '통과'}],
             'translations': {c: 'current' for c in status.CHAPTERS}, 'translation_source': 'translation.py',
             'chapter_review': {'name': 'chapter-review-input-' + 'a' * 64, 'created_at': '2026-12-07T02:40:00Z',
                                'run': 11, 'agent': 'success'},
             'local_review': None, 'weekly': {w: dict(week) for w, _ in status.WEEKLY},
             'weekly_enabled': {'maintenance.yml': True}, 'main': 'c' * 40,
             'release': {'state': 'behind', 'served': 'd' * 40}, 'recent_merged': []}
    value.update(changes)
    return value


class RenderAndWriteTests(unittest.TestCase):
    def test_render_flags_missing_week_and_mirror_lag(self):
        body = status.render(data(), SUNDAY + timedelta(days=2))
        self.assertTrue(body.startswith(status.MARKER))
        self.assertIn('**누락**', body)
        self.assertIn('공개 사이트 `ddddddd`', body)
        self.assertIn('&#91;링크&#93;(x)', body)
        self.assertIn('Textbook verification 통과', body)
        self.assertIn('`aaaaaaaaaaaa`', body)
        self.assertIn('/issues/2', body)
        self.assertNotIn('/issues/8)', body)
        off = data(weekly_enabled={'maintenance.yml': False})
        self.assertIn('예약 꺼짐', status.render(off, SUNDAY))

    def run_main(self, board, comments, snapshot):
        calls = []

        def api(path, payload=None, method=None):
            calls.append((path, payload, method))
            if path.endswith(f'/issues/{status.DASHBOARD}'):
                return board
            return {}
        with patch.object(status, 'api', side_effect=api), patch.object(status, 'pages', return_value=comments), \
                patch.object(status, 'snapshot', return_value=snapshot), \
                patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'schedule'}, clear=True), redirect_stdout(StringIO()):
            status.main()
        return calls[1:]

    def test_writes_only_on_change_and_only_to_the_identified_dashboard(self):
        board = {'title': status.DASHBOARD_TITLE, 'state': 'open'}
        snapshot = data()
        writes = self.run_main(board, [], snapshot)
        self.assertEqual(writes[0][0], f'repos/{status.REPO}/issues/{status.DASHBOARD}/comments')
        body = writes[0][1]['body']
        existing = [{'id': 5, 'user': {'login': 'github-actions[bot]'}, 'body': body}]
        self.assertEqual(self.run_main(board, existing, snapshot), [])
        changed = self.run_main(board, existing, data(main='e' * 40))
        self.assertEqual((changed[0][0], changed[0][2]), (f'repos/{status.REPO}/issues/comments/5', 'PATCH'))
        # A human comment that copies the marker is never edited.
        forged = [{'id': 6, 'user': {'login': 'reader'}, 'body': body}]
        self.assertEqual(self.run_main(board, forged, data(main='e' * 40))[0][2], None)
        self.assertEqual(self.run_main(board | {'state': 'closed'}, [], snapshot), [])
        with self.assertRaisesRegex(ValueError, 'identity'):
            self.run_main(board | {'title': '[Maintenance] 다른 Issue'}, [], snapshot)

    def test_snapshot_digest_ignores_the_check_time(self):
        first = status.render(data(), SUNDAY)
        second = status.render(data(), SUNDAY + timedelta(hours=3))
        marker = [line for line in first.splitlines() if 'snapshot' in line]
        self.assertEqual(marker, [line for line in second.splitlines() if 'snapshot' in line])
        self.assertNotEqual(first, second)


class ReconcileTests(unittest.TestCase):
    ENV = {'TOY_JAX_WEEKLY': 'true', 'HAS_KEY': 'true', 'GITHUB_EVENT_NAME': 'schedule'}

    def week(self, **changes):
        value = {'week_start': '2026-12-06', 'installed': True, 'ran': False, 'reconciled': False, 'overdue': True}
        value.update(changes)
        return lambda workflow, now: value

    def test_dispatches_only_an_overdue_unreconciled_enabled_week(self):
        now = SUNDAY + timedelta(days=2, hours=13)
        result = list(reconcile.decisions(now, self.ENV, self.week()))
        self.assertEqual([(w, k, d) for w, k, d, _ in result], [
            ('maintenance.yml', 'weekly-maintenance-2026-12-06', True),
            ('chapter-review.lock.yml', 'weekly-chapter-review-2026-12-06', True)])
        for changes in ({'ran': True}, {'reconciled': True}, {'overdue': False}, {'installed': False}):
            with self.subTest(changes=changes):
                self.assertFalse(any(d for _, _, d, _ in reconcile.decisions(now, self.ENV, self.week(**changes))))
        for env, dispatched in (({'HAS_KEY': 'true'}, ['chapter-review.lock.yml']),
                                ({'TOY_JAX_WEEKLY': 'true', 'HAS_KEY': 'false'}, ['maintenance.yml']),
                                ({'TOY_JAX_WEEKLY': 'true', 'HAS_KEY': 'true', 'TEXTBOOK_AI_MODE': 'manual'},
                                 ['maintenance.yml'])):
            with self.subTest(env=env):
                self.assertEqual([w for w, _, d, _ in reconcile.decisions(now, env, self.week()) if d], dispatched)

    def test_a_run_that_held_before_the_model_is_not_this_weeks_review(self):
        runs = [run(8, SUNDAY + timedelta(days=1, hours=3), title='Continuous chapter review · auto')]
        with patch.object(status, 'api', side_effect=runs_api(runs, review='skipped')):
            week = status.weekly_runs('chapter-review.lock.yml', SUNDAY + timedelta(days=2, hours=13))
        self.assertEqual((week['ran'], week['overdue']), (False, True))
        with patch.object(status, 'api', side_effect=runs_api(runs)):
            week = status.weekly_runs('chapter-review.lock.yml', SUNDAY + timedelta(days=2, hours=13))
        self.assertEqual((week['ran'], week['overdue']), (True, False))

    def test_an_ineffective_reconcile_dispatch_is_retried_after_a_day_twice_a_week(self):
        first = run(7, SUNDAY + timedelta(days=2, hours=12, minutes=5), event='workflow_dispatch', conclusion='success',
                    actor='github-actions[bot]')
        with patch.object(status, 'api', side_effect=runs_api([first], review='skipped')):
            self.assertTrue(status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=3))['reconciled'])
            self.assertFalse(status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=3, hours=13))['reconciled'])
        second = run(9, SUNDAY + timedelta(days=3, hours=13), event='workflow_dispatch', conclusion='success',
                     actor='github-actions[bot]')
        with patch.object(status, 'api', side_effect=runs_api([second, first], review='skipped')):
            self.assertTrue(status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=6))['reconciled'])

    def test_reconcile_dispatches_beyond_the_first_page_still_count(self):
        # Review: two ineffective reconcile requests, then 50 more runs pushed them off the
        # single 50-run page and a third request was chosen.
        dispatches = [run(20 + i, SUNDAY + timedelta(days=2, hours=12 + 25 * i), event='workflow_dispatch',
                          actor='github-actions[bot]') for i in range(2)]
        pushes = [run(100 + i, SUNDAY + timedelta(days=4, minutes=i), title='Chapter maintenance · push', event='push')
                  for i in range(150)]
        history = sorted(pushes + dispatches, key=lambda r: r['created_at'], reverse=True)
        with patch.object(status, 'api', side_effect=runs_api(history, review='skipped')):
            week = status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=5))
        self.assertEqual((week['dispatches'], week['reconciled']), (2, True))
        result = list(reconcile.decisions(SUNDAY + timedelta(days=5), {'TOY_JAX_WEEKLY': 'true'},
                                          lambda workflow, now: week))
        self.assertFalse(any(d for _, _, d, _ in result))

    def test_a_queued_rotation_run_is_pending_not_reviewed(self):
        queued = run(31, SUNDAY + timedelta(days=1), status_='queued', conclusion=None)
        with patch.object(status, 'api', side_effect=runs_api([queued])):
            week = status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=3))
        self.assertEqual((week['ran'], week['pending'], week['overdue']), (False, True, False))
        result = list(reconcile.decisions(SUNDAY + timedelta(days=3), {'TOY_JAX_WEEKLY': 'true'},
                                          lambda workflow, now: week))
        self.assertIn('queued or running', result[0][3])

    def test_reconciler_dispatch_counts_as_this_weeks_key(self):
        runs = [run(7, SUNDAY + timedelta(days=2, minutes=5), event='workflow_dispatch', conclusion='failure',
                    actor='github-actions[bot]')]
        with patch.object(status, 'api', side_effect=runs_api(runs)):
            week = status.weekly_runs('maintenance.yml', SUNDAY + timedelta(days=3))
        self.assertEqual((week['ran'], week['reconciled']), (False, True))

    def run_main(self, env):
        calls = []
        with patch.object(reconcile, 'api', side_effect=lambda *a, **k: calls.append((a, k))), \
                patch.object(reconcile, 'weekly_runs', self.week()), \
                patch.object(reconcile, 'verification_recovery', return_value=(False, 'stub')), \
                    patch.object(reconcile, 'closed_pr_recoveries', return_value=iter([])), \
                patch.object(reconcile, 'datetime', wraps=datetime) as clock, \
                patch.dict(os.environ, env, clear=True), redirect_stdout(StringIO()) as out:
            clock.now.return_value = SUNDAY + timedelta(days=2, hours=1)
            reconcile.main()
        return calls, [json.loads(line) for line in out.getvalue().splitlines()]

    def test_dry_run_never_dispatches_and_real_run_dispatches_auto_on_main(self):
        calls, report = self.run_main(self.ENV | {'RECONCILE_DRY_RUN': 'true'})
        self.assertEqual(calls, [])
        self.assertTrue(all(item['dry_run'] and item['dispatch'] for item in report if 'key' in item))
        calls, _ = self.run_main(self.ENV | {'RECONCILE_DRY_RUN': 'false'})
        self.assertEqual([c[0] for c in calls], [
            (f'repos/{status.REPO}/actions/workflows/maintenance.yml/dispatches', {'ref': 'main', 'inputs': {'chapter': 'auto'}}),
            (f'repos/{status.REPO}/actions/workflows/chapter-review.lock.yml/dispatches', {'ref': 'main', 'inputs': {'chapter': 'auto'}})])


class ClosedPrRecoveryTests(unittest.TestCase):
    NOW = datetime(2026, 12, 8, 12, 0, tzinfo=timezone.utc)

    def pr(self, number, closed='2026-12-08T11:00:00Z', **changes):
        value = {'number': number, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
                 'state': 'closed', 'closed_at': closed, 'updated_at': closed, 'merged_at': None,
                 'author_association': 'NONE', 'base': {'ref': 'main'},
                 'head': {'ref': 'proposal', 'repo': {'full_name': reconcile.REPO}}}
        value.update(changes)
        return value

    def sweep(self, prs, runs=()):
        reads = []

        def read(path):
            reads.append(path)
            return {'workflow_runs': list(runs)}
        return [(pr['number'], d) for pr, d, _ in reconcile.closed_pr_recoveries(self.NOW, read, prs)], reads

    def test_same_repository_and_fork_proposals_get_one_recovery(self):
        fork = self.pr(8, user={'login': 'reader'}, merged_at='2026-12-08T11:00:00Z',
                       head={'ref': 'proposal', 'repo': {'full_name': 'reader/fork'}})
        closed_unmerged = self.pr(7)
        result, reads = self.sweep([self.pr(9, merged_at='2026-12-08T11:00:00Z'), fork, closed_unmerged])
        self.assertEqual(result, [(9, True), (8, True), (7, True)])
        self.assertEqual(reads[0], f'repos/{reconcile.REPO}/actions/workflows/reader-feedback-followup.yml/runs'
                                   '?event=workflow_dispatch&created=%3E%3D2026-12-08T11:00:00Z&per_page=100')

    def test_untrusted_recent_and_old_pull_requests_are_skipped(self):
        untrusted = self.pr(6, labels=[])
        fork_open_decision = self.pr(5, user={'login': 'reader'}, head={'ref': 'proposal', 'repo': {'full_name': 'reader/fork'}})
        recent = self.pr(4, closed='2026-12-08T11:55:00Z')
        old = self.pr(3, closed='2026-11-30T11:00:00Z', updated_at='2026-12-08T10:00:00Z')
        result, _ = self.sweep([untrusted, fork_open_decision, recent, old])
        self.assertEqual(result, [(4, False)])
        # The list is sorted by update time, so the sweep stops at the first PR older than 7 days.
        stale = self.pr(2, closed='2026-11-30T11:00:00Z')
        result, reads = self.sweep([stale, self.pr(1)])
        self.assertEqual((result, reads), ([], []))

    def test_receipts_stop_repeats_and_failures(self):
        def receipt(number, conclusion, status='completed'):
            return {'display_title': f'Recover PR #{number} follow-up', 'status': status, 'conclusion': conclusion}
        cases = [
            ([receipt(9, 'success')], False),
            ([receipt(9, None, 'in_progress')], False),
            ([receipt(9, 'failure')] * 3, False),
            ([receipt(9, 'failure')] * 2, True),
            ([receipt(10, 'success')], True),  # another PR's receipt
        ]
        for runs, dispatch in cases:
            with self.subTest(runs=runs):
                self.assertEqual(self.sweep([self.pr(9)], runs)[0], [(9, dispatch)])

    def test_main_dispatches_the_named_recovery(self):
        calls = []
        with patch.object(reconcile, 'api', side_effect=lambda *a, **k: calls.append(a)), \
                patch.object(reconcile, 'decisions', return_value=iter([])), \
                patch.object(reconcile, 'verification_recovery', return_value=(False, 'stub')), \
                    patch.object(reconcile, 'closed_pr_recoveries',
                             return_value=iter([(self.pr(9), True, 'why'), (self.pr(8), False, 'no')])), \
                patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false', 'GITHUB_EVENT_NAME': 'workflow_dispatch'},
                           clear=True), redirect_stdout(StringIO()):
            reconcile.main()
        self.assertEqual(calls, [(f'repos/{reconcile.REPO}/actions/workflows/reader-feedback-followup.yml/dispatches',
                                  {'ref': 'main', 'inputs': {'pull_request': '9', 'retry_failed': 'false',
                                                             'pr_head': f'{reconcile.REPO}:proposal',
                                                             'resume_queue': 'true'}})])
        # The followup's run-name gives the dispatch the receipt title the sweep reads.
        followup = (REPO_ROOT / '.github/workflows/reader-feedback-followup.yml').read_text()
        self.assertIn("format('Recover PR #{0} follow-up', github.event.inputs.pull_request)", followup)

    def test_only_the_schedule_or_a_manual_run_requests_the_weekly_review(self):
        def run(env):
            calls = []
            with patch.object(reconcile, 'api', side_effect=lambda *a, **k: calls.append(a)), \
                    patch.object(reconcile, 'decisions', return_value=iter([('maintenance.yml', 'k', True, 'due')])), \
                    patch.object(reconcile, 'verification_recovery', return_value=(False, 'stub')), \
                    patch.object(reconcile, 'closed_pr_recoveries', return_value=iter([(self.pr(9), True, 'why')])), \
                    patch.dict(os.environ, env, clear=True), redirect_stdout(StringIO()):
                reconcile.main()
            return [path.rsplit('/', 2)[-2] for path, *_ in calls]
        for name in ('schedule', 'workflow_dispatch'):
            self.assertTrue(reconcile.paid_wakeup({'GITHUB_EVENT_NAME': name}), name)
            self.assertEqual(run({'RECONCILE_DRY_RUN': 'false', 'GITHUB_EVENT_NAME': name}),
                             ['maintenance.yml', 'reader-feedback-followup.yml'], name)
        # Same-repository runs can start from public events (issue comments, fork PR activity,
        # triage or reader feedback they started), so none of them requests the paid review.
        # Closed-PR recovery still runs on every wake-up (template v0.4.1), with pr_head.
        for name in ('workflow_run', 'issues', 'issue_comment', 'pull_request', 'pull_request_target', None):
            env = {'RECONCILE_DRY_RUN': 'false'} | ({'GITHUB_EVENT_NAME': name} if name else {})
            self.assertFalse(reconcile.paid_wakeup(env), name)
            self.assertEqual(run(env), ['reader-feedback-followup.yml'], name)

    def test_public_wakeups_recover_notices_but_never_resume_the_paid_queue(self):
        # Review of a2dba42: a closed-PR recovery requested from a public wake-up must not
        # resume the paid reader feedback queue (template v0.4.1: paid work only from the
        # schedule or a manual run). It recovers the notice only, and that receipt does not
        # stop the schedule from requesting the full recovery later.
        def dispatched(name, runs=()):
            calls = []
            env = {'RECONCILE_DRY_RUN': 'false', 'GITHUB_EVENT_NAME': name}
            real = reconcile.closed_pr_recoveries
            sweep = lambda now: real(now, lambda path: {'workflow_runs': list(runs)}, [self.pr(9)],
                                     resume=reconcile.paid_wakeup(env))
            with patch.object(reconcile, 'api', side_effect=lambda *a, **k: calls.append(a)), \
                    patch.object(reconcile, 'decisions', return_value=iter([])), \
                    patch.object(reconcile, 'verification_recovery', return_value=(False, 'stub')), \
                    patch.object(reconcile, 'closed_pr_recoveries', side_effect=lambda now, **k: sweep(now)), \
                    patch.object(reconcile, 'datetime', wraps=reconcile.datetime) as clock, \
                    patch.dict(os.environ, env, clear=True), redirect_stdout(StringIO()):
                clock.now.return_value = self.NOW
                reconcile.main()
            return [inputs['inputs'] for _, inputs in calls]
        base = {'pull_request': '9', 'retry_failed': 'false', 'pr_head': f'{reconcile.REPO}:proposal'}
        for name in ('workflow_run', 'issues', 'issue_comment'):
            self.assertEqual(dispatched(name), [base | {'resume_queue': 'false'}], name)
        for name in ('schedule', 'workflow_dispatch'):
            self.assertEqual(dispatched(name), [base | {'resume_queue': 'true'}], name)
        notice = {'display_title': 'Recover PR #9 notice', 'status': 'completed', 'conclusion': 'success'}
        full = dict(notice, display_title='Recover PR #9 follow-up')
        # A successful notice-only recovery ends public requests but not the scheduled one.
        self.assertEqual(dispatched('issue_comment', [notice]), [])
        self.assertEqual(dispatched('schedule', [notice]), [base | {'resume_queue': 'true'}])
        self.assertEqual(dispatched('schedule', [notice, full]), [])
        self.assertEqual(dispatched('issue_comment', [full]), [])

    def test_recovery_shares_the_pr_activity_concurrency_key(self):
        # The fast follow-up keys on head repository and branch; the recovery passes the same value.
        self.assertEqual(reconcile.pr_head(self.pr(9)), f'{reconcile.REPO}:proposal')
        fork = self.pr(8, head={'ref': 'fix', 'repo': {'full_name': 'reader/fork'}})
        self.assertEqual(reconcile.pr_head(fork), 'reader/fork:fix')
        # A deleted fork leaves no head repository; the PR number still keeps the key per PR.
        self.assertEqual(reconcile.pr_head(self.pr(7, head={'ref': 'fix', 'repo': None})), '#7')


class WorkflowTests(unittest.TestCase):
    def test_refresh_has_no_secrets_and_reconcile_is_isolated(self):
        text = (REPO_ROOT / '.github/workflows/maintenance-status.yml').read_text()
        refresh, reconcile_job = text.split('\n  refresh:\n')[1].split('\n  reconcile:\n')
        self.assertNotIn('secrets.', refresh)
        self.assertNotIn('actions: write', refresh)
        self.assertIn('actions: write', reconcile_job)
        self.assertIn("vars.RECONCILE_DRY_RUN == 'true' || inputs.dry_run == true", reconcile_job)
        self.assertIn('permissions: {}', text)
        for name in ('Chapter maintenance', 'Continuous chapter review', 'Verify textbook'):
            self.assertIn(name, text)
        # Run names that mark rotation runs match the suffix the status reads.
        for path in ('.github/workflows/maintenance.yml', '.github/workflows/chapter-review.md'):
            run_name = next(l for l in (REPO_ROOT / path).read_text().splitlines() if l.startswith('run-name:'))
            self.assertIn("'auto'", run_name)
            self.assertIn(' · ', run_name)
