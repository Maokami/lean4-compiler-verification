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


RUN_TOO_OLD = capacity.run_too_old


class RecentRun:
    """The run-count and failure gates for a run created today. The age of the run
    itself (one more API read) is tested in RunAgeTests."""
    def setUp(self):
        super().setUp()
        recent = patch.object(capacity, 'run_too_old', return_value=False)
        recent.start()
        self.addCleanup(recent.stop)


class TriageCapacityTests(RecentRun, unittest.TestCase):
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

    def test_history_pages_reach_back_to_runs_that_waited_across_midnight(self):
        runs = [historical_run(i) | {'status': 'pending'} for i in range(100)]
        old = MIDNIGHT - capacity.DAILY_HISTORY_LOOKBACK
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
        old = MIDNIGHT - capacity.DAILY_HISTORY_LOOKBACK - timedelta(seconds=1)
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
        with patch.object(capacity, 'api', side_effect=api), patch.object(capacity, 'run_too_old', RUN_TOO_OLD):
            self.assertIn('outside the automatic run history', self.hold(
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


class BookLimitTests(RecentRun, unittest.TestCase):
    def test_configured_caps_and_uncapped_owner_requests(self):
        self.assertEqual(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {
            'chapter-review': 1, 'reader-feedback': 1, 'korean-translation': 1, 'maintenance-triage': 2})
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
        runs = [historical_run(i) for i in range(1, 2)]
        with patch.object(capacity, 'api', side_effect=lambda path: {'workflow_runs': runs}
                          if '/workflows/' in path else {'jobs': [agent()]}):
            self.assertIn('limit (1)', capacity.hold_reason(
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


class RecoveryTests(RecentRun, unittest.TestCase):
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


class DailySpendingTests(unittest.TestCase):
    """Owner: at most 300 AIC of automatic AI spending a day, with simple fixed parts."""

    def lock(self, workflow):
        import yaml
        return yaml.safe_load((capacity.WORKFLOW_SOURCE / f'{workflow}.lock.yml').read_text())

    def test_per_run_caps_times_daily_runs_stay_within_300(self):
        # Per run: agent max-ai-credits + threat-detection max-ai-credits (10, not gh-aw's 400).
        self.assertEqual(capacity.credit_caps(), {'chapter-review': 60, 'reader-feedback': 80,
                                                  'korean-translation': 80, 'maintenance-triage': 30,
                                                  'pr-revision': 80})
        bound = capacity.automatic_daily_bound()
        self.assertEqual(bound, {'chapter-review': 60, 'reader-feedback': 80, 'korean-translation': 80,
                                 'maintenance-triage': 60, 'pr-revision': 0})
        self.assertLessEqual(sum(bound.values()), capacity.DAILY_CREDIT_LIMIT)
        for workflow in capacity.WORKFLOWS:
            text = (capacity.WORKFLOW_SOURCE / f'{workflow}.lock.yml').read_text()
            with self.subTest(workflow=workflow):
                self.assertIn('GH_AW_MAX_AI_CREDITS="10"', text)
                self.assertNotIn("GH_AW_DEFAULT_DETECTION_MAX_AI_CREDITS || '400'", text)

    def test_every_ai_workflow_shares_one_queue_and_never_cancels(self):
        for workflow in capacity.WORKFLOWS:
            with self.subTest(workflow=workflow):
                self.assertEqual(self.lock(workflow)['concurrency'],
                                 {'group': 'textbook-ai', 'cancel-in-progress': False, 'queue': 'max'})

    def test_the_gate_runs_inside_the_agent_job_before_the_model(self):
        # Re-running only the failed agent job re-runs the agent job's steps (and later
        # jobs) while reusing earlier jobs' outputs; the gate is one of those steps.
        for workflow in capacity.WORKFLOWS:
            jobs = self.lock(workflow)['jobs']
            steps = [step.get('name', '') for step in jobs['agent']['steps']]
            gate = steps.index('Gate this attempt on the daily AI run cap')
            with self.subTest(workflow=workflow):
                self.assertLess(gate, steps.index('Execute Claude Code CLI'))
                self.assertIn(f'textbook-gate/scripts/review_capacity.py" {workflow} --gate',
                              jobs['agent']['steps'][gate]['run'])
                self.assertEqual(jobs['agent']['needs'], 'activation')
                # No other job may call the model: detection runs only after the agent job.
                self.assertIn('agent', jobs['detection']['needs'])

    def test_no_credit_ledger_remains(self):
        for workflow in capacity.WORKFLOWS:
            source = (capacity.WORKFLOW_SOURCE / f'{workflow}.md').read_text()
            self.assertNotIn('--claim', source)
            self.assertNotIn('--admit', source)
        self.assertFalse(hasattr(capacity, 'admit'))


class GateTests(RecentRun, unittest.TestCase):
    def history(self, attempts):
        """One run of this workflow whose attempts are (status, model started today)."""
        last = len(attempts)
        run = {'id': 5, 'event': 'schedule', 'actor': {'login': 'Maokami'}, 'status': attempts[-1][0],
               'conclusion': None, 'created_at': MIDNIGHT.isoformat(), 'updated_at': NOW.isoformat(),
               'head_sha': 'head', 'run_attempt': last}

        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': [run]}
            attempt = int(path.split('/')[7].split('?')[0])
            if path.endswith('/jobs?per_page=100'):
                started = attempts[attempt - 1][1]
                return {'jobs': [agent(conclusion='failure' if started else 'skipped',
                                       start=MIDNIGHT + timedelta(hours=1) if started else None)]}
            return {'triggering_actor': {'login': 'github-actions[bot]'}}
        return patch.object(capacity, 'api', side_effect=api)

    def gate(self, workflow, **env):
        return capacity.gate_reason(workflow, {'GITHUB_EVENT_NAME': 'schedule', 'GITHUB_ACTOR': 'Maokami',
                                               'GITHUB_RUN_ATTEMPT': '1', **env}, NOW)

    def test_rerunning_only_the_agent_job_cannot_spend_twice(self):
        # Attempt 1 reached the model and failed; re-running the failed agent job is attempt 2.
        with self.history([('completed', True), ('in_progress', False)]):
            reason = self.gate('reader-feedback', GITHUB_RUN_ATTEMPT='2',
                               GITHUB_TRIGGERING_ACTOR='github-actions[bot]')
        self.assertIn('limit (1)', reason or '')

    def test_an_attempt_that_never_reached_the_model_does_not_count(self):
        with self.history([('completed', False), ('in_progress', False)]):
            self.assertIsNone(self.gate('reader-feedback', GITHUB_RUN_ATTEMPT='2',
                                        GITHUB_TRIGGERING_ACTOR='github-actions[bot]'))

    def test_owner_reruns_and_revise_requests_and_manual_mode(self):
        with self.history([('completed', True), ('in_progress', False)]):
            self.assertIsNone(self.gate('reader-feedback', GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='Maokami'))
        self.assertIsNone(self.gate('pr-revision'))
        self.assertIn('manual', self.gate('chapter-review', TEXTBOOK_AI_MODE='manual'))


class FakeActions:
    """Actions REST responses for the runs of one workflow, newest first."""
    def __init__(self):
        self.runs = {}

    def run(self, run_id, created, *, event='issues', actor='reader'):
        self.runs[run_id] = {'id': run_id, 'created': created, 'event': event, 'actor': actor, 'attempts': []}

    def attempt(self, run_id, model_start=None, *, actor='github-actions[bot]', status='completed'):
        """Record an attempt; model_start is when its Claude step started (None: never)."""
        self.runs[run_id]['attempts'].append({'actor': actor, 'start': model_start, 'status': status})

    def listed(self, run):
        attempts = run['attempts']
        times = [run['created']] + [a['start'] for a in attempts if a['start']]
        return {'id': run['id'], 'event': run['event'], 'actor': {'login': run['actor']},
                'created_at': run['created'].isoformat(), 'updated_at': max(times).isoformat(),
                'status': attempts[-1]['status'] if attempts else 'queued', 'conclusion': None,
                'head_sha': 'previous', 'html_url': f'run/{run["id"]}', 'run_attempt': max(len(attempts), 1)}

    def __call__(self, path, payload=None):
        tail = path.split('/actions/', 1)[1]
        if tail.startswith('workflows/'):
            page = int(parse_qs(urlsplit(path).query)['page'][0])
            runs = sorted(self.runs.values(), key=lambda r: r['created'], reverse=True)
            return {'workflow_runs': [self.listed(r) for r in runs] if page == 1 else []}
        parts = tail.split('?')[0].split('/')
        run = self.runs[int(parts[1])]
        if len(parts) == 2:
            return self.listed(run)
        if parts[2] == 'jobs':
            return {'jobs': []}
        attempt = run['attempts'][int(parts[3]) - 1]
        if len(parts) == 4:
            return {'triggering_actor': {'login': attempt['actor']}}
        start = attempt['start']
        return {'jobs': [agent(start=start, conclusion='failure' if start else 'skipped')]}


class RunAgeTests(unittest.TestCase):
    """A run created before 00:00 UTC yesterday would start its model outside the history
    that later counts read, so the next slot could spend the same day's share again."""
    D6 = datetime(2026, 12, 6, tzinfo=timezone.utc)
    D7 = D6 + timedelta(days=1)

    def checks(self, actions, run_id, now, attempt=1, triggering='github-actions[bot]'):
        """(pre_activation, agent gate) decisions for this attempt of reader-feedback."""
        run = actions.runs[run_id]
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head', 'GITHUB_EVENT_NAME': run['event'],
               'GITHUB_ACTOR': run['actor'], 'GITHUB_RUN_ID': str(run_id),
               'GITHUB_RUN_ATTEMPT': str(attempt), 'GITHUB_TRIGGERING_ACTOR': triggering}
        with patch.object(capacity, 'api', side_effect=actions):
            return (capacity.hold_reason('reader-feedback', env, now),
                    capacity.gate_reason('reader-feedback', env, now))

    def reviewer_history(self):
        # Created 12-05 23:55; activated 12-06 00:30; its model failed at 00:35.
        actions = FakeActions()
        actions.run(100, self.D6 - timedelta(minutes=5))
        actions.attempt(100, self.D6 + timedelta(minutes=35), actor='reader')
        return actions

    def test_a_bot_retry_of_a_run_from_the_day_before_yesterday_is_held(self):
        actions = self.reviewer_history()
        actions.attempt(100, status='in_progress')  # 12-07 00:07, attempt 2
        now = self.D7 + timedelta(minutes=7)
        pre, gate = self.checks(actions, 100, now, attempt=2)
        # Re-running the whole workflow stops in pre_activation; re-running only the
        # failed agent job reuses that decision and reaches the gate, which also stops.
        self.assertEqual(pre, capacity.OLD_RUN)
        self.assertEqual(gate, capacity.OLD_RUN)
        # An owner's re-run is explicit spending and passes.
        self.assertEqual(self.checks(actions, 100, now, attempt=2, triggering='Maokami'), (None, None))
        self.next_slot_runs_exactly_once(actions)

    def test_a_first_attempt_that_waited_a_day_in_the_queue_is_held(self):
        actions = FakeActions()
        actions.run(101, self.D6 - timedelta(minutes=5))
        actions.attempt(101, status='in_progress', actor='reader')  # starts 12-07 00:07
        self.assertEqual(self.checks(actions, 101, self.D7 + timedelta(minutes=7)),
                         (capacity.OLD_RUN, capacity.OLD_RUN))
        self.next_slot_runs_exactly_once(actions)

    def next_slot_runs_exactly_once(self, actions):
        actions.run(102, self.D7 + timedelta(hours=12, minutes=7), event='schedule', actor='Maokami')
        actions.attempt(102, status='in_progress', actor='Maokami')
        self.assertEqual(self.checks(actions, 102, self.D7 + timedelta(hours=12, minutes=8)), (None, None))
        actions.runs[102]['attempts'][-1] = {'actor': 'Maokami', 'status': 'completed',
                                             'start': self.D7 + timedelta(hours=12, minutes=10)}
        actions.run(103, self.D7 + timedelta(hours=23), event='schedule', actor='Maokami')
        actions.attempt(103, status='in_progress', actor='Maokami')
        for reason in self.checks(actions, 103, self.D7 + timedelta(hours=23, minutes=1)):
            self.assertIn('limit (1)', reason or '')

    def test_a_model_step_that_starts_after_midnight_is_still_counted(self):
        # Admitted at 12-06 23:59:50 (created 12-05 00:05, within yesterday's range);
        # its model step starts after midnight, on 12-07.
        actions = FakeActions()
        actions.run(104, self.D6 - timedelta(days=1) + timedelta(minutes=5))
        actions.attempt(104, status='in_progress', actor='reader')
        self.assertEqual(self.checks(actions, 104, self.D7 - timedelta(seconds=10)), (None, None))
        actions.runs[104]['attempts'][-1] = {'actor': 'reader', 'status': 'completed',
                                             'start': self.D7 + timedelta(seconds=10)}
        actions.run(105, self.D7 + timedelta(hours=12, minutes=7), event='schedule', actor='Maokami')
        actions.attempt(105, status='in_progress', actor='Maokami')
        for reason in self.checks(actions, 105, self.D7 + timedelta(hours=12, minutes=8)):
            self.assertIn('limit (1)', reason or '')


class PreflightAndIssueScopedHoldTests(RecentRun, unittest.TestCase):
    def test_anthropic_oauth_token_and_401_403_preflight_hold_without_leaking_secrets(self):
        import io
        import urllib.error
        oauth_secret = 'sk-ant-oat01-SUPER-SECRET-TOKEN-VALUE'
        api_secret = 'sk-ant-api03-SUPER-SECRET-KEY-VALUE'

        with patch('urllib.request.urlopen') as urlopen, patch.object(capacity, 'api') as gh_api:
            for fn in (capacity.hold_reason, capacity.gate_reason):
                reason = fn(
                    'chapter-review',
                    ENV | {'ANTHROPIC_API_KEY': oauth_secret},
                    NOW,
                )
                self.assertIsNotNone(reason)
                self.assertIn('sk-ant-oat*', reason or '')
                self.assertNotIn('SUPER-SECRET', reason or '')
                self.assertNotIn(oauth_secret, reason or '')
            urlopen.assert_not_called()
            gh_api.assert_not_called()

        for malformed in (
            '\u2003sk-ant-api03-SUPER-SECRET-KEY-VALUE',
            ' sk-ant-api03-SUPER-SECRET-KEY-VALUE',
            'sk-ant-api03-SUPER-SECRET-KEY-VALUE\n',
            '   ',
            '키-sk-ant-api03-SUPER-SECRET-KEY-VALUE',
        ):
            with patch('urllib.request.urlopen') as urlopen, patch.object(capacity, 'api') as gh_api:
                for fn in (capacity.hold_reason, capacity.gate_reason):
                    reason = fn(
                        'reader-feedback',
                        ENV | {'ANTHROPIC_API_KEY': malformed},
                        NOW,
                    )
                    self.assertIsNotNone(reason)
                    self.assertIn('whitespace or non-ASCII', reason or '')
                    self.assertNotIn('SUPER-SECRET', reason or '')
                    self.assertNotIn('키', reason or '')
                urlopen.assert_not_called()
                gh_api.assert_not_called()

        for status_code in (401, 403):
            http_err = urllib.error.HTTPError(
                capacity.ANTHROPIC_MODELS_URL,
                status_code,
                'Unauthorized',
                hdrs=None,
                fp=io.BytesIO(f'{{"error":"invalid key {api_secret}"}}'.encode()),
            )
            with patch('urllib.request.urlopen', side_effect=http_err), patch.object(capacity, 'api') as gh_api:
                reason = capacity.hold_reason(
                    'reader-feedback',
                    ENV | {'ANTHROPIC_API_KEY': api_secret},
                    NOW,
                )
                self.assertIsNotNone(reason)
                self.assertIn(f'HTTP {status_code}', reason or '')
                self.assertNotIn('SUPER-SECRET', reason or '')
                self.assertNotIn(api_secret, reason or '')
                gh_api.assert_not_called()

        class OkResponse:
            status = 200
            def __enter__(self): return self
            def __exit__(self, *args): return False

        with patch('urllib.request.urlopen', return_value=OkResponse()) as urlopen, \
                patch.object(capacity, 'api', return_value={'workflow_runs': []}):
            self.assertIsNone(
                capacity.hold_reason(
                    'reader-feedback',
                    ENV | {'ANTHROPIC_API_KEY': api_secret},
                    NOW,
                )
            )
            self.assertEqual(urlopen.call_count, 1)

        with patch('urllib.request.urlopen', side_effect=urllib.error.URLError('transient dns')), \
                patch.object(capacity, 'api', return_value={'workflow_runs': []}):
            self.assertIsNone(
                capacity.hold_reason(
                    'reader-feedback',
                    ENV | {'ANTHROPIC_API_KEY': api_secret},
                    NOW,
                )
            )

    def test_reader_feedback_failure_hold_is_scoped_per_issue_and_excludes_questions(self):
        import json
        failed_at = MIDNIGHT + timedelta(hours=1)
        now = failed_at + timedelta(hours=2)
        sha = 'c' * 40
        failed_run = {
            'id': 20,
            'head_sha': sha,
            'html_url': 'https://example.invalid/runs/20',
            'created_at': failed_at.isoformat(),
            'updated_at': failed_at.isoformat(),
            'event': 'issues',
            'actor': {'login': 'reader1'},
            'status': 'completed',
            'run_attempt': 1,
            'conclusion': 'failure',
        }

        with TemporaryDirectory() as tmp:
            older_event = Path(tmp) / 'older.json'
            older_event.write_text(json.dumps({
                'action': 'created',
                'issue': {
                    'number': 50,
                    'title': '[Chapter 01] typo',
                    'body': 'Chapter: 01\nKind: correction',
                    'state': 'open',
                    'created_at': (failed_at - timedelta(minutes=10)).isoformat(),
                    'labels': [{'name': 'textbook feedback'}],
                },
            }))
            newer_event = Path(tmp) / 'newer.json'
            newer_event.write_text(json.dumps({
                'action': 'opened',
                'issue': {
                    'number': 51,
                    'title': '[Chapter 01] table intro',
                    'body': 'Chapter: 01\nKind: correction',
                    'state': 'open',
                    'created_at': (failed_at + timedelta(minutes=25)).isoformat(),
                    'labels': [{'name': 'textbook feedback'}],
                },
            }))
            synthetic_event = Path(tmp) / 'synthetic.json'
            synthetic_event.write_text(json.dumps({
                'action': 'opened',
                'issue': {
                    'number': 52,
                    'title': '[Chapter 01] [Synthetic] probe',
                    'body': 'Chapter: 01\nKind: correction',
                    'state': 'open',
                    'created_at': (failed_at + timedelta(minutes=35)).isoformat(),
                    'labels': [{'name': 'textbook feedback'}],
                },
            }))
            schedule_event = Path(tmp) / 'schedule.json'
            schedule_event.write_text('{}')

            def make_api(open_issues):
                def _api(path, payload=None):
                    if '/workflows/' in path:
                        return {'workflow_runs': [failed_run] if 'per_page=50' in path else []}
                    if '/issues?' in path:
                        return open_issues
                    return {'jobs': []}
                return _api

            with patch.object(capacity, 'api', side_effect=make_api([])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIn(
                    'runs/20',
                    capacity.hold_reason(
                        'reader-feedback',
                        ENV | {
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'issue_comment',
                            'GITHUB_EVENT_PATH': str(older_event),
                        },
                        now,
                    ) or '',
                )
                self.assertIsNone(
                    capacity.hold_reason(
                        'reader-feedback',
                        ENV | {
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'issues',
                            'GITHUB_EVENT_PATH': str(newer_event),
                        },
                        now,
                    )
                )
                # Synthetic probe issues do not bypass a failure hold.
                self.assertIn(
                    'runs/20',
                    capacity.hold_reason(
                        'reader-feedback',
                        ENV | {
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'issues',
                            'GITHUB_EVENT_PATH': str(synthetic_event),
                        },
                        now,
                    ) or '',
                )

            newer_issue_item = {
                'number': 51,
                'title': '[Chapter 01] table intro',
                'body': 'Chapter: 01\nKind: correction',
                'state': 'open',
                'created_at': (failed_at + timedelta(minutes=25)).isoformat(),
                'labels': [{'name': 'textbook feedback'}],
            }
            bot_question_item = {
                'number': 53,
                'title': '[Chapter 01] question',
                'body': 'Chapter: 01\nKind: question',
                'user': {'login': 'maokami-pl-reader-intake[bot]'},
                'state': 'open',
                'created_at': (failed_at + timedelta(minutes=30)).isoformat(),
                'labels': [{'name': 'textbook feedback'}],
            }
            with patch.object(capacity, 'api', side_effect=make_api([newer_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIsNone(
                    capacity.hold_reason(
                        'reader-feedback',
                        ENV | {
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'schedule',
                            'GITHUB_EVENT_PATH': str(schedule_event),
                        },
                        now,
                    )
                )
            with patch.object(capacity, 'api', side_effect=make_api([bot_question_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIn(
                    'runs/20',
                    capacity.hold_reason(
                        'reader-feedback',
                        ENV | {
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'schedule',
                            'GITHUB_EVENT_PATH': str(schedule_event),
                        },
                        now,
                    ) or '',
                )
            # Non-reader-feedback workflows keep revision-wide failure hold.
            with patch.object(capacity, 'api', side_effect=make_api([newer_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIn(
                    'runs/20',
                    capacity.hold_reason(
                        'chapter-review',
                        ENV | {
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'issues',
                            'GITHUB_EVENT_PATH': str(newer_event),
                        },
                        now,
                    ) or '',
                )

    def test_every_workflow_caller_of_review_capacity_passes_anthropic_api_key(self):
        import yaml

        workflows_dir = capacity.WORKFLOW_SOURCE
        expected_workflows = set(capacity.WORKFLOWS)

        def find_capacity_steps(node):
            import re
            found = []
            if isinstance(node, dict):
                run_cmd = node.get('run')
                if isinstance(run_cmd, str) and re.search(r'python3\b.*review_capacity\.py', run_cmd):
                    found.append(node)
                for value in node.values():
                    found.extend(find_capacity_steps(value))
            elif isinstance(node, list):
                for item in node:
                    found.extend(find_capacity_steps(item))
            return found

        md_workflows = set()
        for md_path in sorted(workflows_dir.glob('*.md')):
            frontmatter = md_path.read_text(encoding='utf-8').split('\n---\n', 1)[0].removeprefix('---\n')
            data = yaml.safe_load(frontmatter)
            steps = find_capacity_steps(data)
            self.assertEqual(len(steps), 2, f'{md_path.name} must wire capacity and --gate steps')
            md_workflows.add(md_path.stem)
            for step in steps:
                self.assertEqual(
                    (step.get('env') or {}).get('ANTHROPIC_API_KEY'),
                    '${{ secrets.ANTHROPIC_API_KEY }}',
                    f'{md_path.name} step {step.get("name")} must pass ANTHROPIC_API_KEY',
                )
        self.assertEqual(md_workflows, expected_workflows)

        lock_workflows = set()
        for lock_path in sorted(workflows_dir.glob('*.lock.yml')):
            data = yaml.safe_load(lock_path.read_text(encoding='utf-8'))
            steps = find_capacity_steps(data.get('jobs', {}))
            self.assertEqual(len(steps), 2, f'{lock_path.name} must wire capacity and --gate steps')
            lock_workflows.add(lock_path.name.removesuffix('.lock.yml'))
            for step in steps:
                self.assertEqual(
                    (step.get('env') or {}).get('ANTHROPIC_API_KEY'),
                    '${{ secrets.ANTHROPIC_API_KEY }}',
                    f'{lock_path.name} step {step.get("name")} must pass ANTHROPIC_API_KEY',
                )
        self.assertEqual(lock_workflows, expected_workflows)
