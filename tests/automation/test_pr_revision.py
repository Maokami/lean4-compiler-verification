import copy
import os
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path
import unittest
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import pr_revision as r
from automation_common import APP_SLUG
import review_capacity as capacity
from datetime import datetime, timezone

OWNER = {'type': 'User', 'login': 'Maokami'}
SHA = 'a' * 40
PR = {'number': 62, 'state': 'open', 'user': {'login': 'github-actions[bot]'},
      'title': '[Reader feedback] [Chapter 01] Fix notation', 'labels': [{'name': 'reader proposal'}],
      'base': {'ref': r.BASE}, 'head': {'ref': 'feedback/fix', 'sha': SHA, 'repo': {'full_name': r.REPO}}}
COMMENT = {'id': 9, 'user': OWNER, 'body': '/revise 기호를 구분해 주세요.',
           'issue_url': f'https://api.github.com/repos/{r.REPO}/issues/62', 'html_url': 'https://github.com/request'}
EVENT = {'sender': OWNER, 'action': 'created', 'issue': {'number': 62, 'pull_request': {}}, 'comment': COMMENT}
# GitHub supplies a nonempty pull_request object on issue comments.
EVENT['issue']['pull_request'] = {'url': f'https://api.github.com/repos/{r.REPO}/pulls/62'}


class RevisionTests(unittest.TestCase):
    def test_intake_before_installation_skips_but_installed_failures_surface(self):
        workflow = (Path(__file__).resolve().parents[2] / '.github/workflows/pr-revision.md').read_text()
        command = textwrap.dedent(workflow.split('      run: |\n', 1)[1].split('    - name:', 1)[0])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            env = os.environ | {'GITHUB_OUTPUT': str(root / 'output'),
                                'GITHUB_STEP_SUMMARY': str(root / 'summary')}
            result = subprocess.run(['bash', '-e', '-c', command], cwd=root, env=env, capture_output=True)
            self.assertEqual(result.returncode, 0)
            self.assertEqual((root / 'output').read_text(), 'eligible=false\n')
            self.assertIn('not installed', (root / 'summary').read_text())
            (root / 'scripts').mkdir()
            (root / 'scripts/pr_revision.py').write_text('raise SystemExit(17)\n')
            result = subprocess.run(['bash', '-e', '-c', command], cwd=root, env=env, capture_output=True)
            self.assertEqual(result.returncode, 17)

    def test_generated_default_branches_accept_commands_and_reviews(self):
        # gh-aw v1.2.2 falls back to <workflow-id>-<random-hex> when the
        # agent does not choose its own branch name.
        for title, branch, labels in [
            ('[Reader feedback] Fix notation', 'reader-feedback-0123456789abcdef',
             [{'name': 'reader proposal'}]),
            ('[Korean translation] 한국어 3장', 'korean-translation-0123456789abcdef', []),
            ('[Reader feedback] Fix notation', 'fix/evaluation-notation',
             [{'name': 'reader proposal'}]),
            ('[Korean translation] 한국어 3장', 'translation/chapter-three', []),
        ]:
            with self.subTest(branch=branch):
                pr = copy.deepcopy(PR)
                pr.update(title=title, labels=labels)
                pr['head']['ref'] = branch
                with patch.object(r, 'api', side_effect=[pr, COMMENT]):
                    item = r.collect('issue_comment', EVENT)
                self.assertIsNotNone(item)
                self.assertEqual(item['branch'], branch)
                review = {'id': 10, 'user': OWNER, 'state': 'CHANGES_REQUESTED',
                          'commit_id': SHA, 'body': 'Please clarify the notation.',
                          'html_url': 'https://github.com/review'}
                event = {'sender': OWNER, 'action': 'submitted',
                         'pull_request': pr, 'review': review}
                with patch.object(r, 'api', side_effect=[pr, review]), \
                        patch.object(r, 'pages', return_value=[]):
                    item = r.collect('pull_request_review', event)
                self.assertIsNotNone(item)
                self.assertEqual(item['head'], SHA)

    def test_default_branch_names_do_not_bypass_pr_guards(self):
        pr = copy.deepcopy(PR)
        pr['head']['ref'] = 'reader-feedback-0123456789abcdef'
        for mutate in [lambda p: p.update(labels=[]),
                       lambda p: p.update(user={'login': 'Maokami'}),
                       lambda p: p['head'].update(repo={'full_name': 'other/fork'}),
                       lambda p: p['base'].update(ref='other'),
                       lambda p: p.update(state='closed'),
                       lambda p: p.update(title='Unrelated automation'),
                       lambda p: p['head'].update(ref=r.BASE)]:
            candidate = copy.deepcopy(pr)
            mutate(candidate)
            self.assertFalse(r.supported(candidate))

    def test_command_admitted_and_payload_is_data(self):
        with patch.object(r, 'api', side_effect=[PR, COMMENT]):
            item = r.collect('issue_comment', EVENT)
        self.assertEqual(item['head'], SHA)
        self.assertEqual(item['body'], '기호를 구분해 주세요.')

    def test_no_paid_work_for_non_requests(self):
        for edit in [dict(action='edited'), dict(sender={'type': 'User', 'login': 'reader'}),
                     dict(sender={'type': 'Bot', 'login': 'github-actions[bot]'})]:
            e = copy.deepcopy(EVENT); e.update(edit)
            with patch.object(r, 'api') as api:
                self.assertIsNone(r.collect('issue_comment', e)); api.assert_not_called()
        for body in ['Thanks', '/revise', 'quoted /revise change', '/revision change']:
            e=copy.deepcopy(EVENT); e['comment']['body']=body
            self.assertIsNone(r.request('issue_comment', e))

    def test_wrong_pr_or_author_rejected(self):
        for mutate in [lambda p:p.update(state='closed'), lambda p:p.update(merged_at='today'),
                       lambda p:p['head'].update(repo={'full_name':'attacker/fork'}),
                       lambda p:p['head'].update(ref=r.BASE), lambda p:p['base'].update(ref='other'),
                       lambda p:p.update(user={'login':'Maokami'}), lambda p:p.update(labels=[])]:
            p=copy.deepcopy(PR); mutate(p)
            self.assertFalse(r.supported(p))
        p=copy.deepcopy(PR); p.update(title='[Korean translation] 한국어 3장', labels=[], draft=True)
        p['head']['ref']='translate-ch03-ko-123'; self.assertTrue(r.supported(p))

    def test_current_head_review_and_inline_requests(self):
        review={'id':10, 'user':OWNER, 'state':'CHANGES_REQUESTED', 'commit_id':SHA,
                'body':'', 'html_url':'https://github.com/review'}
        event={'sender':OWNER,'action':'submitted','pull_request':PR,'review':review}
        inline={'path':'verso/ToyJaxBook/Ch01.lean','line':65,'body':'Use constructors',
                'user':OWNER,'html_url':'https://github.com/inline'}
        with patch.object(r,'api',side_effect=[PR,review]), patch.object(r,'pages',return_value=[inline]):
            self.assertEqual(r.collect('pull_request_review',event)['inline'][0]['line'],65)
        for state,commit in [('APPROVED',SHA),('CHANGES_REQUESTED','b'*40)]:
            live=dict(review,state=state,commit_id=commit)
            with patch.object(r,'api',side_effect=[PR,live]),patch.object(r,'pages') as pages:
                self.assertIsNone(r.collect('pull_request_review',event)); pages.assert_not_called()
        with patch.object(r,'api',side_effect=[PR,review]),patch.object(r,'pages',return_value=[]):
            self.assertIsNone(r.collect('pull_request_review',event))

    def test_live_comment_cannot_switch_target_or_author(self):
        for changes in [dict(user={'type':'User','login':'other'}), dict(body='removed'), dict(issue_url='https://api.github.com/repos/other/repo/issues/62')]:
            live=dict(COMMENT,**changes)
            with patch.object(r,'api',side_effect=[PR,live]):
                self.assertIsNone(r.collect('issue_comment',EVENT))

    def test_explicit_request_keeps_mode_and_key_gates(self):
        now = datetime.now(timezone.utc)
        # /revise has no daily run cap but shares the repository credit budget.
        with patch.object(capacity, 'api') as api, patch.object(capacity, 'credit_hold', return_value=None) as budget:
            self.assertIsNone(capacity.hold_reason('pr-revision', {'HAS_KEY':'true'}, now))
            budget.assert_called_once()
            self.assertIn('manual', capacity.hold_reason('pr-revision', {'HAS_KEY':'true', 'TEXTBOOK_AI_MODE':'manual'}, now))
            self.assertIn('credential', capacity.hold_reason('pr-revision', {}, now))
            api.assert_not_called()

    def test_api_failure_is_not_empty_success(self):
        with patch.object(r,'api',side_effect=RuntimeError('API unavailable')):
            with self.assertRaises(RuntimeError): r.collect('issue_comment',EVENT)

    def test_app_bot_is_an_automation_author_and_allowed_files_exclude_pilot(self):
        pr = copy.deepcopy(PR)
        pr['user'] = {'login': f'{APP_SLUG}[bot]'}
        self.assertTrue(r.supported(pr))
        workflow = (Path(__file__).resolve().parents[2] / '.github/workflows/pr-revision.md').read_text()
        head = workflow.split('\n---\n', 1)[0]
        allowed = head.split('allowed-files:\n', 1)[1].split('    max-patch-size', 1)[0]
        files = [line.strip()[2:] for line in allowed.splitlines() if line.strip().startswith('- ')]
        self.assertEqual(files, ['verso/ToyJaxBook/Ch*.lean', 'verso/ToyJaxBook/Translations/Ch*.lean',
                                 'verso/ToyJaxBook/Glossary.lean', 'verso/term-evidence.json', 'feedback/reviews/*.json'])
        self.assertFalse(any(f.startswith('pilot/') for f in files))
        for text in ('roles: [admin]', 'model: sonnet', 'args: ["--max-budget-usd", "2.00"]', 'max-turns: 40',
                     'timeout-minutes: 25', 'target: triggering', 'ref: main'):
            self.assertIn(text, head)


if __name__ == '__main__':
    unittest.main()
