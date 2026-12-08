import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
import maintenance_intake as m


class MaintenanceTests(unittest.TestCase):
    def test_snapshot_key_survives_prompt_compilation(self):
        # A normal audit link preserves the snapshot through gh-aw sanitization;
        # HTML comments were removed both from the prompt and from output.
        lock = (ROOT / '.github/workflows/maintenance-triage.lock.yml').read_text()
        self.assertIn('GH_AW_NEEDS_PRE_ACTIVATION_OUTPUTS_KEY: ${{ needs.pre_activation.outputs.key }}', lock)

    def test_textbook_commit_status_counts_even_without_a_check_run(self):
        passed = {'context': 'Textbook verification', 'state': 'success'}
        failed = {'name': 'Textbook verification', 'status': 'completed', 'conclusion': 'failure'}
        self.assertEqual(m.textbook_result([passed], []), '통과')
        self.assertEqual(m.textbook_result([passed], [failed]), '실패')
        self.assertEqual(m.textbook_result([], []), '결과 없음')
        self.assertEqual(m.korean_time(m.datetime.fromisoformat('2026-11-29T16:03:00+00:00')),
                         '2026-11-30 01:03 KST')

    def test_dashboard_and_bot_activity_do_not_loop(self):
        event = {'sender': {'type': 'User', 'login': 'reader'}, 'issue': {'number': 13},
                 'action': 'created', 'comment': {'user': {'type': 'User'}}}
        self.assertTrue(m.qualifies('issue_comment', event, 99))
        self.assertFalse(m.qualifies('issue_comment', event, 13))
        event['comment']['user']['type'] = 'Bot'
        self.assertFalse(m.qualifies('issue_comment', event, 99))
        self.assertFalse(m.qualifies('issues', {'action': 'opened'}, 99))

    def test_only_human_lifecycle_and_dispatch_wake_triage(self):
        run = {'name': 'Verify textbook', 'conclusion': 'success', 'head_branch': 'main',
               'head_repository': {'full_name': m.REPO}}
        self.assertFalse(m.qualifies('workflow_run', {'workflow_run': run}, 99))
        self.assertFalse(m.qualifies('schedule', {}, 99))
        self.assertTrue(m.qualifies('workflow_dispatch', {}, 99))
        human = {'sender': {'type': 'User', 'login': 'Maokami'}, 'issue': {'number': 13}}
        for action, expected in (('opened', True), ('labeled', True), ('closed', True), ('assigned', False)):
            self.assertEqual(m.qualifies('issues', human | {'action': action}, 99), expected)
        bot = {'sender': {'type': 'Bot', 'login': 'github-actions[bot]'}, 'issue': {'number': 13}, 'action': 'opened'}
        self.assertFalse(m.qualifies('issues', bot, 99))

    def test_workflow_triggers_budget_and_single_dashboard_write(self):
        head = (ROOT / '.github/workflows/maintenance-triage.md').read_text().split('\n---\n', 1)[0]
        on = [line.strip() for line in head.split('\n  steps:\n', 1)[0].splitlines()
              if line.startswith('  ') and not line.strip().startswith('#') and not line.startswith('    ')]
        self.assertEqual(on, ['roles: all', 'issues:', 'issue_comment:', 'workflow_dispatch:', 'permissions:'])
        for text in ("target: '8'", "required-title-prefix: '[Maintenance] '", 'max: 1', 'create-issue: false',
                     'args: ["--max-budget-usd", "0.20"]', 'max-turns: 16', 'timeout-minutes: 10',
                     "MAINTENANCE_ISSUE: '8'", 'run: python3 scripts/review_capacity.py maintenance-triage',
                     'bash: false', 'edit: false'):
            self.assertIn(text, head)
        self.assertEqual(m.DASHBOARD, 8)
        self.assertEqual(m.DASHBOARD_TITLE, '[Maintenance] 교재 운영 현황')
        dispatch = (ROOT / '.github/workflows/maintenance-dispatch.yml').read_text()
        # PR lifecycle arrives as PR activity; pr_event reads the PR from the API before any dispatch.
        self.assertNotIn('pull_request_target', dispatch)
        self.assertIn('workflows: [PR activity]', dispatch)
        self.assertIn('run: python3 scripts/pr_event.py', dispatch)
        self.assertIn("github.event.workflow_run.actor.type == 'User'", dispatch)
        self.assertIn("needs.pr_event.outputs.state_change == 'true'", dispatch)
        self.assertIn('maintenance-triage.lock.yml/dispatches', dispatch)
        self.assertIn('--check-app-slug', dispatch)
        publication = (ROOT / '.github/workflows/maintenance-publication.yml').read_text()
        self.assertIn("api('issues/8')", publication)

    def test_snapshot_excludes_dashboard_and_detects_comment_and_ci_changes(self):
        issue = {'number': 13, 'title': 'Correction', 'body': 'Original', 'state': 'open'}
        pr = {'number': 24, 'title': 'Proposal', 'body': 'Diff', 'state': 'open',
              'head': {'sha': 'abc'}, 'base': {'ref': 'main'}, 'draft': False}
        status = {'context': 'book', 'state': 'pending'}
        comments = []
        def paginated(path):
            if path.endswith('issues?state=open'):
                return [issue, {'number': 99}, {'number': 24, 'pull_request': {}}]
            if path.endswith('pulls?state=open'):
                return [pr]
            return comments if '/issues/13/comments' in path else []
        def api(path):
            if path.endswith('/status'):
                return {'statuses': [status]}
            if '/check-runs?' in path:
                return {'check_runs': []}
            return []
        with patch.object(m, 'pages', side_effect=paginated), patch.object(m, 'api', side_effect=api):
            before, refs = m.snapshot(99)
            self.assertEqual([r['number'] for r in refs], [13, 24])
            issue['updated_at'] = 'new timestamp only'
            self.assertEqual(before, m.snapshot(99)[0])
            comments.append({'id': 1, 'body': 'Additional evidence'})
            after_comment = m.snapshot(99)[0]
            self.assertNotEqual(before, after_comment)
            status['state'] = 'success'
            self.assertNotEqual(after_comment, m.snapshot(99)[0])

    def test_identical_queue_and_closed_dashboard_skip_ai(self):
        key = 'a' * 64
        guidance = {name: (ROOT / name).read_text() for name in m.GUIDANCE if (ROOT / name).is_file()}
        published_key = m.digest({'queue': key, 'guidance': guidance})
        board = {'title': m.DASHBOARD_TITLE, 'state': 'open',
                 'body': '[검토 기록](https://github.com/' + m.REPO + '/actions/runs/123#maintenance-snapshot-' + published_key + ')'}
        with tempfile.TemporaryDirectory() as tmp:
            output = str(Path(tmp) / 'output')
            env = {'MAINTENANCE_ISSUE': '99', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                   'GITHUB_EVENT_PATH': '', 'GITHUB_OUTPUT': output}
            with patch.dict(os.environ, env), patch.object(m, 'api', return_value=board), \
                    patch.object(m, 'snapshot', return_value=(key, [])) as read:
                m.main()
                self.assertIn('run=false', Path(output).read_text())
                board['state'] = 'closed'
                m.main()
                self.assertEqual(read.call_count, 1)

    def test_ignored_event_never_reads_repository(self):
        with tempfile.TemporaryDirectory() as tmp:
            event_path, out = Path(tmp) / 'event', Path(tmp) / 'out'
            event_path.write_text(json.dumps({'sender': {'type': 'Bot'}, 'action': 'edited'}))
            env = {'MAINTENANCE_ISSUE': '99', 'GITHUB_EVENT_NAME': 'issues',
                   'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_OUTPUT': str(out)}
            with patch.dict(os.environ, env), patch.object(m, 'api') as api:
                m.main()
                api.assert_not_called()


if __name__ == '__main__':
    unittest.main()
