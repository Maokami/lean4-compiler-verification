"""Follow-ups of public-event producers only send notices (issue #38, template v0.5.1).

Continuous reader feedback and Continuous PR revision run for Issues and comments
from anyone. Their completed runs below are real workflow_run objects of this
repository, trimmed to the fields the follow-up reads (tests/fixtures/workflow_run):
name equals the run title, and path names the workflow file.

- reader-feedback-issue-comment-by-bot.json: run 49099022512, an issue_comment by
  chatgpt-codex-connector[bot]. Its follow-up 49099189217 took the default title
  "Reader feedback checks and decisions" and planned verification of open bot PRs.
- pr-revision-issue-comment-by-bot.json: run 49098812878, the same comment's
  Continuous PR revision run.
- reader-feedback-issue-by-owner.json: run 49094890947, an issues event that the
  owner started and triggered.

tests/test_pr_activity_workflow.mjs evaluates the follow-up run-name on the same files.
"""
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
import feedback_actions as actions  # noqa: E402

REPO = actions.REPO
FIXTURES = REPO_ROOT / 'tests/fixtures/workflow_run'


def fixture(name):
    return json.loads((FIXTURES / f'{name}.json').read_text())


PUBLIC = ('reader-feedback-issue-comment-by-bot', 'pr-revision-issue-comment-by-bot')


def bot_pr(**changes):
    pr = {'number': 30, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
          'state': 'open', 'title': '[Reader feedback] [Chapter 01] x', 'base': {'ref': 'main', 'sha': 'b' * 40},
          'head': {'repo': {'full_name': REPO}, 'sha': 'c' * 40}}
    pr.update(changes)
    return pr


def plan(run, prs, event_name='workflow_run', notify_for_real=False):
    """Run feedback_actions.main() for a completed producer run; return outputs, writes and notices."""
    writes = []

    def api(path, payload=None):
        if payload is not None:
            writes.append((path, payload))
            return {}
        if path.endswith('/status'):
            return {'statuses': []}
        raise AssertionError(path)
    with TemporaryDirectory() as tmp:
        event_path, output = Path(tmp, 'event.json'), Path(tmp, 'output')
        event_path.write_text(json.dumps({'workflow_run': run}))
        with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': event_name,
                                     'GITHUB_OUTPUT': str(output), 'GITHUB_RUN_ID': '77', 'PR_NUMBER': ''}), \
                patch.object(actions, 'api', side_effect=api), \
                patch.object(actions, 'pages', return_value=prs), \
                patch.object(actions, 'blocked_proposals', return_value=[]), \
                patch.object(actions, 'notify', wraps=actions.notify if notify_for_real else None) as notify:
            actions.main()
        values = dict(line.split('=', 1) for line in output.read_text().splitlines())
    return values, writes, notify


class PublicOriginTests(unittest.TestCase):
    def test_fixtures_have_the_real_payload_shape(self):
        for name in (*PUBLIC, 'reader-feedback-issue-by-owner'):
            run = fixture(name)
            self.assertEqual(run['name'], run['display_title'], name)
            self.assertTrue(run['path'].startswith('.github/workflows/'), name)
            self.assertEqual(run['head_repository']['full_name'], REPO, name)

    def test_a_public_comment_sends_notices_but_starts_no_verification(self):
        for name in PUBLIC:
            with self.subTest(name):
                values, writes, notify = plan(fixture(name), [bot_pr()])
                self.assertEqual(values['has_prs'], 'false')
                self.assertEqual(json.loads(values['matrix']), {'include': []})
                self.assertEqual(writes, [])  # no pending Textbook verification status
                notify.assert_called_once()

    def test_a_public_notice_leaves_the_closing_links_of_the_pr_alone(self):
        # Independent review of c8cf6a7: the notice of a public-event follow-up synced the
        # managed "Closes #N" block of the bot PR body, which closes Issues on merge.
        # Only trusted runs change it; the Issue comments are still updated.
        def run(name):
            with patch.object(actions, 'proposal_records', return_value=[]), \
                    patch.object(actions, 'closing_refs', return_value=([21], [21])) as refs, \
                    patch.object(actions, 'sync_closing_block') as sync:
                plan(fixture(name), [bot_pr()], notify_for_real=True)
            return refs.call_count, sync.call_count
        for name in PUBLIC:
            self.assertEqual(run(name), (0, 0), name)
        self.assertEqual(run('reader-feedback-issue-by-owner'), (1, 1))

    def test_a_public_issue_event_is_public_too(self):
        # A reader's Issue (event issues, actor and triggering actor the reader).
        run = fixture('reader-feedback-issue-by-owner') | {'actor': {'login': 'reader', 'type': 'User'},
                                                          'triggering_actor': {'login': 'reader', 'type': 'User'}}
        self.assertFalse(actions.trusted_origin('workflow_run', run))
        # The owner re-running a reader's run keeps it public: the original actor is the reader.
        rerun = run | {'triggering_actor': {'login': 'Maokami', 'type': 'User'}}
        self.assertFalse(actions.trusted_origin('workflow_run', rerun))

    def test_trusted_producers_keep_verification(self):
        owner = fixture('reader-feedback-issue-by-owner')
        values, writes, _ = plan(owner, [bot_pr()])
        self.assertEqual(values['has_prs'], 'true')
        self.assertEqual([path for path, _ in writes], [f'repos/{REPO}/statuses/{"c" * 40}'])
        public = fixture('reader-feedback-issue-comment-by-bot')
        for event in actions.TRUSTED_PRODUCER_EVENTS:
            with self.subTest(event=event):
                self.assertTrue(actions.trusted_origin('workflow_run', public | {'event': event}))
                self.assertEqual(plan(public | {'event': event}, [bot_pr()])[0]['has_prs'], 'true')
        # Dispatches (the reconcile recovery, a manual run) and PR activity stay trusted.
        self.assertTrue(actions.trusted_origin('workflow_dispatch', {}))
        self.assertTrue(actions.trusted_origin('workflow_run', public | {'path': '.github/workflows/pr-activity.yml',
                                                                          'event': 'pull_request'}))

    def test_the_run_name_applies_the_same_rule(self):
        run_name = (REPO_ROOT / '.github/workflows/reader-feedback-followup.yml').read_text().split('\n')[1]
        self.assertIn("&& 'Reader feedback notices (public event)' || 'Reader feedback checks and decisions'", run_name)
        for event in actions.TRUSTED_PRODUCER_EVENTS:
            self.assertIn(f"github.event.workflow_run.event == '{event}'", run_name)
        self.assertIn('(github.event.workflow_run.actor.login == github.repository_owner && '
                      'github.event.workflow_run.triggering_actor.login == github.repository_owner)', run_name)


if __name__ == '__main__':
    unittest.main()
