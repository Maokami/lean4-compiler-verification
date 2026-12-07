import os
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
from itertools import product
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import review_capacity as capacity

WORKFLOW = 'maintenance-triage'
MIDNIGHT = datetime(2026, 12, 3, tzinfo=timezone.utc)
NOW = MIDNIGHT + timedelta(hours=6)
ENV = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
       'GITHUB_ACTOR': 'github-actions[bot]', 'GITHUB_RUN_ID': '999', 'GITHUB_RUN_ATTEMPT': '1'}


def historical_run(run_id, *, created=MIDNIGHT, event='schedule', actor='maintainer',
                   conclusion='success', attempts=1):
    return {'id': run_id, 'event': event, 'actor': {'login': actor}, 'conclusion': conclusion,
            'created_at': created.isoformat(), 'updated_at': NOW.isoformat(), 'status': 'completed',
            'head_sha': 'previous', 'run_attempt': attempts}


def agent(start=MIDNIGHT, conclusion='success'):
    return {'name': 'agent', 'steps': [{'name': 'Execute Claude Code CLI', 'conclusion': conclusion,
                                         'started_at': start.isoformat() if start else None}]}


# The algorithm tests below come from the PL textbook and use its larger caps,
# so that every boundary (11/12/13 runs) stays exercised. BookLimitTests checks
# this book's configured caps separately.
PL_LIMITS = {'korean-translation': 6, 'reader-feedback': 6, 'maintenance-triage': 12}


class WithoutCreditBudget:
    """The run-count and failure gates; the credit ledger is a separate step (CreditBudgetTests)."""
    def setUp(self):
        super().setUp()


class TriageCapacityTests(WithoutCreditBudget, unittest.TestCase):
    def setUp(self):
        super().setUp()
        limits = patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, PL_LIMITS)
        limits.start()
        self.addCleanup(limits.stop)

    def history(self, runs, jobs, attempt_metadata=None):
        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': runs}
            if path.endswith('/actions/runs/999'):
                return {'created_at': MIDNIGHT.isoformat()}
            parts = path.split('/')
            run_attempt = (int(parts[5]), int(parts[7].split('?')[0]))
            if '/jobs?' in path:
                return {'jobs': jobs[run_attempt]}
            return attempt_metadata[run_attempt]
        return patch.object(capacity, 'api', side_effect=api)

    def hold(self, **env):
        return capacity.hold_reason(WORKFLOW, ENV | env, NOW)

    def test_twelfth_ai_execution_is_admitted_and_thirteenth_automatic_is_held(self):
        runs = [historical_run(i, event='workflow_dispatch', actor=ENV['GITHUB_ACTOR']) for i in range(1, 13)]
        jobs = {(i, 1): [agent()] for i in range(1, 13)}
        with self.history(runs[:11], jobs):
            self.assertIsNone(self.hold())
        with self.history(runs, jobs):
            self.assertIn('12', self.hold() or '')
            self.assertIn('12', self.hold(GITHUB_ACTOR='maintainer', GITHUB_EVENT_NAME='issues') or '')
            self.assertIsNone(self.hold(GITHUB_ACTOR='maintainer'))

    def test_daily_limit_is_scoped_to_the_workflow(self):
        runs = {
            'korean-translation': [historical_run(i) for i in range(1, 6)],
            'reader-feedback': [historical_run(i) for i in range(6, 12)],
            WORKFLOW: [historical_run(i) for i in range(12, 24)],
        }

        def api(path):
            if '/workflows/' in path:
                workflow_file = path.split('/')[5]
                return {'workflow_runs': runs[workflow_file.removesuffix('.lock.yml')]}
            return {'jobs': [agent()]}

        with patch.object(capacity, 'api', side_effect=api) as read:
            self.assertIsNone(capacity.hold_reason('korean-translation', ENV, NOW))
            for workflow, limit in (('reader-feedback', 6), (WORKFLOW, 12)):
                with self.subTest(workflow=workflow):
                    self.assertIn(f'limit ({limit})', capacity.hold_reason(workflow, ENV, NOW) or '')
            runs['korean-translation'].append(historical_run(24))
            self.assertIn('limit (6)', capacity.hold_reason('korean-translation', ENV, NOW) or '')
            read.reset_mock()
            manual = ENV | {'GITHUB_ACTOR': 'maintainer'}
            for workflow in runs:
                self.assertIsNone(capacity.hold_reason(workflow, manual, NOW))
            read.assert_not_called()

    def test_only_automatic_attempts_that_reach_ai_count(self):
        runs = [historical_run(i) for i in range(1, 12)]
        jobs = {(i, 1): [agent()] for i in range(1, 12)}
        runs += [historical_run(12, event='workflow_dispatch'), historical_run(13),
                 historical_run(14), historical_run(15, conclusion='failure')]
        jobs.update({(12, 1): [agent()], (13, 1): [{'name': 'pre_activation', 'steps': []}],
                     (14, 1): [agent(conclusion='skipped')], (15, 1): [agent(None, None)]})
        with self.history(runs, jobs):
            self.assertIsNone(self.hold())
        # A failed model step still spent an execution, even on another SHA.
        jobs[(15, 1)] = [agent(conclusion='failure')]
        with self.history(runs, jobs):
            self.assertIn('12', self.hold() or '')

    def test_uses_agent_start_at_utc_midnight_even_when_run_started_yesterday(self):
        yesterday = MIDNIGHT - timedelta(seconds=1)
        runs = [historical_run(i, created=yesterday) for i in range(1, 13)]
        jobs = {(i, 1): [agent(yesterday)] for i in range(1, 13)}
        with self.history(runs, jobs):
            self.assertIsNone(self.hold())
            east = timezone(timedelta(hours=9))
            self.assertIsNone(capacity.hold_reason(WORKFLOW, ENV, NOW.astimezone(east)))
        # This offset timestamp is exactly 00:00 UTC.
        boundary = MIDNIGHT.astimezone(timezone(timedelta(hours=9)))
        with self.history(runs, {key: [agent(boundary)] for key in jobs}):
            self.assertIn('12', self.hold() or '')
            west = timezone(-timedelta(hours=8))
            self.assertIn('12', capacity.hold_reason(WORKFLOW, ENV, NOW.astimezone(west)) or '')

    def test_retry_keeps_first_attempt_and_excludes_human_retry(self):
        runs = [historical_run(i) for i in range(1, 11)]
        runs += [historical_run(11, attempts=2), historical_run(12, attempts=2)]
        jobs = {(i, 1): [agent()] for i in range(1, 12)}
        jobs[(11, 2)] = [agent()]
        jobs[(12, 2)] = [agent()]
        meta = {(11, 2): {'triggering_actor': {'login': 'maintainer'}, 'updated_at': NOW.isoformat()},
                (12, 2): {'triggering_actor': {'login': 'app[bot]'}, 'updated_at': NOW.isoformat()}}
        jobs[(12, 1)] = []
        with self.history(runs[:-1], jobs, meta):
            self.assertIsNone(self.hold(), '11 automatic starts plus a human retry fit within the cap')
        with self.history(runs, jobs, meta):
            self.assertIn('12', self.hold() or '')
            self.assertIsNone(self.hold(GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='maintainer'))

    def test_cap_lookup_failure_falls_back_and_manual_mode_and_key_win(self):
        error = subprocess.CalledProcessError(1, ['gh', 'api'])
        with patch.object(capacity, 'recent_failure_hold', return_value=None), patch.object(
                capacity, 'api', side_effect=error) as api:
            self.assertIn('unavailable', self.hold() or '')
            api.reset_mock()
            self.assertIn('manual', self.hold(TEXTBOOK_AI_MODE='manual') or '')
            self.assertIn('credential', self.hold(HAS_KEY='false') or '')
            self.assertIsNone(capacity.hold_reason('pr-revision', ENV, NOW))
            api.assert_not_called()

    def test_failure_hold_precedes_daily_limit(self):
        run = historical_run(1, conclusion='failure') | {'head_sha': 'head', 'html_url': 'failed-run'}
        with self.history([run], {}), patch.object(capacity, 'infra_start_failure', return_value=False):
            self.assertIn('failed-run', self.hold() or '')

    def test_automatic_retry_reads_prior_attempt_but_not_the_current_one(self):
        runs = [historical_run(i) for i in range(1, 12)]
        runs.append(historical_run(999, attempts=2) | {'status': 'in_progress'})
        jobs = {(i, 1): [agent()] for i in range(1, 12)} | {(999, 1): [agent()]}
        with self.history(runs, jobs):
            self.assertIn('12', self.hold(GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='app[bot]') or '')

    def test_history_pages_search_today_and_yesterday_for_cross_midnight_reruns(self):
        runs = [historical_run(i) | {'status': 'pending'} for i in range(100)]
        old = MIDNIGHT - timedelta(days=1)
        yesterday = '2026-12-02T23:59:59Z'
        repeated = historical_run(101, created=old, attempts=2)
        runs[-1] = repeated
        finished = [repeated,
                    historical_run(102, created=old) | {'updated_at': yesterday}]
        def api(path):
            if 'per_page=50&page=1' in path:
                return {'workflow_runs': []}
            if '/workflows/' in path:
                query = parse_qs(urlsplit(path).query)
                self.assertEqual(set(query), {'per_page', 'page'})
            if 'per_page=100&page=1' in path:
                return {'workflow_runs': runs}
            if 'per_page=100&page=2' in path:
                return {'workflow_runs': finished}
            if '/101/attempts/1/jobs?' in path:
                return {'jobs': []}
            if path.endswith('/101/attempts/2'):
                return {'triggering_actor': {'login': 'app[bot]'}}
            if '/101/attempts/2/jobs?' in path:
                job = agent()
                job['steps'][0]['started_at'] = '2026-12-03T00:00:00Z'
                return {'jobs': [job]}
            self.fail(f'Unexpected history request {path}')
        with patch.object(capacity, 'api', side_effect=api):
            with patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {WORKFLOW: 2}):
                self.assertIsNone(self.hold())
            with patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {WORKFLOW: 1}):
                self.assertIn('limit (1)', self.hold() or '')

    def test_history_stops_after_the_lookup_window(self):
        old = MIDNIGHT - timedelta(days=1, seconds=1)
        runs = [historical_run(i, created=old) for i in range(100)]
        with patch.object(capacity, 'api', side_effect=[
                {'workflow_runs': []}, {'workflow_runs': runs}, {'workflow_runs': []}]) as read:
            self.assertIsNone(self.hold())
            self.assertEqual(read.call_count, 2)

    def test_stops_after_32_history_requests_even_if_no_agent_runs(self):
        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': [historical_run(i) for i in range(40)]}
            return {'jobs': []}
        with patch.object(capacity, 'api', side_effect=api) as read:
            self.assertIn('unavailable', self.hold() or '')
            self.assertEqual(read.call_count, 32)

    def test_unfiltered_history_has_no_search_result_cap(self):
        with patch.object(capacity, 'recent_failure_hold', return_value=None), patch.object(
                capacity, 'api', return_value={'workflow_runs': [], 'total_count': 1000}):
            self.assertIsNone(self.hold())

    def test_old_automatic_retry_holds_while_human_retry_is_exempt(self):
        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': []}
            self.assertTrue(path.endswith('/actions/runs/999'), path)
            return {'created_at': '2026-12-01T23:59:59Z'}
        with patch.object(capacity, 'api', side_effect=api):
            self.assertIn('history window', self.hold(
                GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='app[bot]') or '')
            self.assertIsNone(self.hold(GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='maintainer'))

    def test_history_reads_jobs_without_check_suite_queries(self):
        # Intake jobs hold actions:read but not checks:read, so no GraphQL check-suite lookup.
        runs = [historical_run(i) | {'check_suite_node_id': str(i)} for i in range(1, 4)]
        def api(path, payload=None):
            self.assertNotEqual(path, 'graphql')
            if '/workflows/' in path:
                return {'workflow_runs': runs}
            return {'jobs': [agent()]}
        with patch.object(capacity, 'api', side_effect=api):
            with patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {WORKFLOW: 3}):
                self.assertIn('limit (3)', self.hold() or '')

    def test_guard_writes_false_and_summary_in_the_workflow_entry_point(self):
        runs = [historical_run(i) for i in range(1, 13)]
        jobs = {(i, 1): [agent()] for i in range(1, 13)}
        with TemporaryDirectory() as tmp:
            output, summary = Path(tmp, 'output'), Path(tmp, 'summary')
            log = StringIO()
            with self.history(runs, jobs), patch.dict(os.environ, ENV | {
                    'GITHUB_OUTPUT': str(output), 'GITHUB_STEP_SUMMARY': str(summary)}), patch.object(
                        capacity, 'datetime', wraps=datetime) as clock, patch.object(
                            sys, 'argv', ['review_capacity.py', WORKFLOW]), redirect_stdout(log):
                clock.now.return_value = NOW
                capacity.main()
            self.assertEqual(output.read_text(), 'ready=false\n')
            self.assertIn('daily automatic run limit (12)', summary.read_text())
            self.assertIn('daily automatic run limit (12)', log.getvalue())


class BookLimitTests(WithoutCreditBudget, unittest.TestCase):
    def test_configured_caps_and_uncapped_owner_requests(self):
        self.assertEqual(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {
            'chapter-review': 2, 'reader-feedback': 3, 'korean-translation': 3, 'maintenance-triage': 4})
        self.assertNotIn('pr-revision', capacity.DAILY_AUTOMATIC_RUN_LIMITS)

    def test_each_cap_admits_its_last_run_and_holds_the_next(self):
        for workflow, limit in capacity.DAILY_AUTOMATIC_RUN_LIMITS.items():
            for count in (limit - 1, limit):
                runs = [historical_run(i) for i in range(1, count + 1)]

                def api(path, runs=runs):
                    if '/workflows/' in path:
                        self.assertIn(f'/workflows/{workflow}.lock.yml/', path)
                        return {'workflow_runs': runs}
                    return {'jobs': [agent()]}

                with self.subTest(workflow=workflow, count=count), patch.object(capacity, 'api', side_effect=api):
                    reason = capacity.hold_reason(workflow, ENV | {'GITHUB_EVENT_NAME': 'schedule'}, NOW)
                    if count < limit:
                        self.assertIsNone(reason)
                    else:
                        self.assertIn(f'limit ({limit})', reason or '')
                    # A maintainer's Run workflow is an explicit decision.
                    self.assertIsNone(capacity.hold_reason(workflow, ENV | {'GITHUB_ACTOR': 'maintainer'}, NOW))

    def test_push_by_a_maintainer_is_still_automatic(self):
        runs = [historical_run(i) for i in range(1, 3)]
        with patch.object(capacity, 'api', side_effect=lambda path: {'workflow_runs': runs}
                          if '/workflows/' in path else {'jobs': [agent()]}):
            self.assertIn('limit (2)', capacity.hold_reason(
                'chapter-review', ENV | {'GITHUB_EVENT_NAME': 'push', 'GITHUB_ACTOR': 'maintainer'}, NOW) or '')

    def test_missing_key_stops_before_any_lookup_and_reports_the_manual_path(self):
        for workflow in capacity.WORKFLOWS:
            with TemporaryDirectory() as tmp, self.subTest(workflow=workflow):
                output, summary = Path(tmp, 'output'), Path(tmp, 'summary')
                env = {'GITHUB_OUTPUT': str(output), 'GITHUB_STEP_SUMMARY': str(summary),
                       'GITHUB_EVENT_NAME': 'schedule', 'HAS_KEY': 'false'}
                with patch.dict(os.environ, env, clear=True), patch.object(capacity, 'api') as api, patch(
                        'subprocess.run') as run, patch.object(sys, 'argv', ['review_capacity.py', workflow]), \
                        redirect_stdout(StringIO()):
                    if workflow == 'reader-feedback':
                        # The manual queue may read issues, but never starts a model.
                        with patch.dict(sys.modules, {'reader_feedback': None}):
                            capacity.main()
                    else:
                        capacity.main()
                    api.assert_not_called()
                    run.assert_not_called()
                self.assertEqual(output.read_text(), 'ready=false\n')
                text = summary.read_text()
                self.assertIn('Manual review available', text)
                self.assertIn('No Claude API credential', text)
                self.assertIn('review-recovery.ko.md', text)
                self.assertIn('No model was called', text)

    def test_manual_mode_wins_over_a_configured_key(self):
        with patch.object(capacity, 'api') as api:
            for mode in ('manual', 'off'):
                self.assertIn(f'TEXTBOOK_AI_MODE={mode}', capacity.hold_reason(
                    'chapter-review', ENV | {'TEXTBOOK_AI_MODE': mode}, NOW) or '')
            api.assert_not_called()


class RecoveryTests(WithoutCreditBudget, unittest.TestCase):
    def test_missing_key_and_manual_mode_never_probe_or_buy_capacity(self):
        now = datetime.now(timezone.utc)
        with patch.object(capacity, 'api') as api:
            self.assertTrue(capacity.hold_reason('reader-feedback', {}, now))
            self.assertTrue(capacity.hold_reason('reader-feedback', {'HAS_KEY': 'true', 'TEXTBOOK_AI_MODE': 'manual'}, now))
            api.assert_not_called()

    def test_failure_holds_automatic_retries_and_human_dispatch_can_resume(self):
        now = datetime.now(timezone.utc)
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'a' * 40, 'GITHUB_EVENT_NAME': 'workflow_dispatch'}
        failed = {'workflow_runs': [{'html_url': 'run-1', 'conclusion': 'failure', 'id': 1,
                                     'created_at': now.isoformat(), 'head_sha': env['GITHUB_SHA']}]}
        with patch.object(capacity, 'api', return_value=failed) as api, patch.object(
                capacity, 'infra_start_failure', return_value=False):
            self.assertIn('run-1', capacity.hold_reason('chapter-review', env | {'GITHUB_ACTOR': 'github-actions[bot]'}, now))
            self.assertNotIn('head_sha=', api.call_args.args[0])
            self.assertIsNone(capacity.hold_reason('chapter-review', env | {'GITHUB_ACTOR': 'maintainer'}, now))
            self.assertEqual(api.call_count, 1)

    def test_only_recent_model_failure_at_the_same_revision_holds(self):
        now = datetime(2026, 12, 2, 18, tzinfo=timezone.utc)
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head'}
        for same, hours, failure, startup in product((True, False), (23, 24, 25), (True, False), (True, False)):
            run = {'id': 46928217536, 'head_sha': 'head' if same else 'other', 'html_url': 'run',
                   'created_at': (now - timedelta(hours=hours)).isoformat(),
                   'updated_at': now.isoformat(), 'event': 'schedule', 'actor': {'login': 'maintainer'},
                   'status': 'completed', 'run_attempt': 1,
                   'conclusion': 'failure' if failure else 'success'}

            def api(path, run=run):
                return {'jobs': []} if '/jobs?' in path else {'workflow_runs': [run]}
            with self.subTest(run=run, startup=startup), patch.object(capacity, 'api', side_effect=api), patch.object(
                    capacity, 'infra_start_failure', return_value=startup):
                self.assertEqual(bool(capacity.hold_reason('chapter-review', env, now)),
                                 same and hours <= 24 and failure and not startup)

    def test_infra_start_failure_is_recognized(self):
        def jobs(*failures):
            return lambda path: {'jobs': [{'name': job, 'conclusion': 'failure',
                                           'steps': [{'name': step, 'conclusion': 'failure'}]}
                                          for job, step in failures]}
        self.assertTrue(capacity.infra_start_failure(1, read=jobs(('agent', 'Download container images'))))
        self.assertTrue(capacity.infra_start_failure(1, read=jobs(('agent', 'Set up job'),
                                                                  ('conclusion', 'Handle agent failure'))))
        self.assertFalse(capacity.infra_start_failure(1, read=jobs(('agent', 'Execute Claude Code CLI'))))
        self.assertFalse(capacity.infra_start_failure(1, read=jobs(('agent', 'Set up job'),
                                                                   ('safe_outputs', 'Create issue'))))

    def test_actions_api_failure_falls_back_without_model_activation(self):
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'a' * 40}
        with patch.object(capacity, 'api', side_effect=capacity.subprocess.CalledProcessError(1, 'gh')):
            self.assertIn('unavailable', capacity.hold_reason('chapter-review', env, datetime.now(timezone.utc)))

    def test_manual_summary_lists_queue_and_survives_an_api_outage(self):
        item = {'kind': 'issue', 'number': 12, 'url': 'issue-12', 'key': 'a' * 64}
        module = type(sys)('reader_feedback')
        module.collect = lambda: [item]
        with patch.dict(sys.modules, {'reader_feedback': module}):
            self.assertIn('[issue #12](issue-12)', capacity.manual_queue('reader-feedback'))

            def broken():
                raise capacity.subprocess.CalledProcessError(1, 'gh')
            module.collect = broken
            self.assertIn('Open corrections on GitHub', capacity.manual_queue('reader-feedback'))
        self.assertIn('chapter_review_intake.py --queue', capacity.manual_queue('chapter-review'))
        self.assertIn('/issues/8', capacity.manual_queue('maintenance-triage'))


class CreditBudgetTests(unittest.TestCase):
    """One 24-hour AI credit ledger for the whole repository (owner: 300)."""

    def ledger(self, claims, attempts):
        """claims: (minutes after midnight, run, attempt, workflow); attempts: (run, attempt) -> state.

        state is 'running', 'model' (completed after the model started) or 'idle'
        (completed without starting the model).
        """
        caps = capacity.credit_caps()
        artifacts = [{'name': f'{capacity.CLAIM_PREFIX}{run}-{attempt}-{workflow}-{caps[workflow]}',
                      'created_at': (MIDNIGHT + timedelta(minutes=minute)).isoformat(), 'expired': False}
                     for minute, run, attempt, workflow in claims]
        artifacts.sort(key=lambda a: a['created_at'], reverse=True)
        calls = []

        def read(path):
            calls.append(path)
            if '/actions/artifacts?' in path:
                return {'artifacts': artifacts}
            parts = path.split('/')
            run, attempt = int(parts[5]), int(parts[7].split('?')[0])
            state = attempts[(run, attempt)]
            if path.endswith('/jobs?per_page=100'):
                started = state == 'model'
                step = {'name': capacity.CLAUDE_EXECUTION_STEP, 'conclusion': 'success' if started else 'skipped',
                        'started_at': NOW.isoformat() if started else None}
                return {'jobs': [{'name': 'agent', 'steps': [step]}]}
            return {'status': 'in_progress' if state == 'running' else 'completed'}
        return read, calls

    def admit(self, workflow, run, attempt, read, limit=None):
        env = {'GITHUB_RUN_ID': str(run), 'GITHUB_RUN_ATTEMPT': str(attempt)}
        if limit:
            env['DAILY_AI_CREDIT_LIMIT'] = str(limit)
        return capacity.admit(workflow, env, NOW, read, sleep=lambda seconds: None)

    def test_caps_include_the_threat_detection_cap_from_the_sources(self):
        # Agent max-ai-credits + threat-detection max-ai-credits (20, not gh-aw's default 400).
        self.assertEqual(capacity.credit_caps(), {'chapter-review': 80, 'reader-feedback': 120,
                                                  'korean-translation': 120, 'maintenance-triage': 70,
                                                  'pr-revision': 120})
        for workflow in capacity.WORKFLOWS:
            lock = (capacity.WORKFLOW_SOURCE / f'{workflow}.lock.yml').read_text()
            self.assertIn('GH_AW_MAX_AI_CREDITS="20"', lock, workflow)
            self.assertNotIn("GH_AW_DEFAULT_DETECTION_MAX_AI_CREDITS || '400'", lock, workflow)

    def test_an_earlier_attempt_of_the_same_run_stays_claimed(self):
        # Review: reader feedback 110 + translation attempt 1 110, then translation attempt 2
        # of the same run ID was admitted for a total of 330.
        claims = [(10, 1, 1, 'reader-feedback'), (20, 2, 1, 'korean-translation'), (30, 2, 2, 'korean-translation')]
        read, _ = self.ledger(claims, {(1, 1): 'model', (2, 1): 'model', (2, 2): 'running'})
        admitted, message = self.admit('korean-translation', 2, 2, read)
        self.assertFalse(admitted)
        self.assertIn('240 claimed earlier', message)

    def test_an_open_claim_counts_before_its_model_step_starts(self):
        claims = [(10, 1, 1, 'reader-feedback'), (11, 2, 1, 'korean-translation')]
        read, _ = self.ledger(claims, {(1, 1): 'running', (2, 1): 'running'})
        self.assertIn('120 claimed earlier', self.admit('korean-translation', 2, 1, read, limit=200)[1])

    def test_concurrent_requests_admit_the_earliest_that_fit(self):
        # Review: three waiting jobs with no spending each held the other two and all stopped.
        claims = [(10, 1, 1, 'reader-feedback'), (10, 2, 1, 'korean-translation'), (10, 3, 1, 'pr-revision')]
        states = {(1, 1): 'running', (2, 1): 'running', (3, 1): 'running'}
        read, _ = self.ledger(claims, states)
        decisions = [self.admit(w, r, a, read)[0] for _, r, a, w in claims]
        self.assertEqual(decisions, [True, True, False])
        admitted = sum(capacity.credit_caps()[w] for (_, _, _, w), ok in zip(claims, decisions) if ok)
        self.assertLessEqual(admitted, 300)

    def test_an_attempt_that_never_started_the_model_releases_its_claim(self):
        claims = [(10, 1, 1, 'reader-feedback'), (20, 2, 1, 'reader-feedback'), (30, 3, 1, 'korean-translation')]
        read, _ = self.ledger(claims, {(1, 1): 'idle', (2, 1): 'model', (3, 1): 'running'})
        admitted, message = self.admit('korean-translation', 3, 1, read)
        self.assertTrue(admitted, message)
        self.assertIn('120 claimed earlier', message)

    def test_only_claims_are_read_so_idle_history_cannot_exhaust_the_lookup(self):
        # Review: 76 completed runs that never started the model used up 80 lookups.
        read, calls = self.ledger([(10, 1, 1, 'chapter-review')], {(1, 1): 'running'})
        self.assertTrue(self.admit('chapter-review', 1, 1, read)[0])
        self.assertEqual(calls, [f'repos/{capacity.REPO}/actions/artifacts?per_page=100&page=1'])

    def test_claims_outside_the_window_are_ignored_and_a_missing_own_claim_holds(self):
        claims = [(-60 * 30, 1, 1, 'reader-feedback'), (10, 2, 1, 'reader-feedback')]
        read, _ = self.ledger(claims, {(1, 1): 'model', (2, 1): 'running'})
        self.assertTrue(self.admit('reader-feedback', 2, 1, read, limit=120)[0])
        self.assertFalse(self.admit('reader-feedback', 9, 1, read)[0])

    def test_claim_names_carry_the_attempt_and_its_credits(self):
        with TemporaryDirectory() as tmp:
            env = {'GITHUB_RUN_ID': '77', 'GITHUB_RUN_ATTEMPT': '2', 'RUNNER_TEMP': tmp}
            name = capacity.write_claim('maintenance-triage', env)
            self.assertEqual(name, f'{capacity.CLAIM_PREFIX}77-2-maintenance-triage-70')
            self.assertTrue(capacity.CLAIM.match(name))
            self.assertTrue(Path(tmp, capacity.CLAIM_FILE).is_file())

    def test_every_ai_workflow_claims_after_its_intake_and_gates_the_agent_on_admission(self):
        for workflow in capacity.WORKFLOWS:
            source = (capacity.WORKFLOW_SOURCE / f'{workflow}.md').read_text()
            with self.subTest(workflow=workflow):
                self.assertIn(f'python3 scripts/review_capacity.py {workflow} --claim', source)
                self.assertIn(f'python3 scripts/review_capacity.py {workflow} --admit', source)
                self.assertIn('steps.budget.outputs.admitted', source)
