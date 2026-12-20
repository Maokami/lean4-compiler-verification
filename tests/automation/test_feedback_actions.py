import base64
import json
import os
import subprocess
import sys
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
from automation_common import APP_SLUG  # noqa: E402
import feedback_actions as actions  # noqa: E402
import reader_feedback as feedback  # noqa: E402

MANAGED = '<!-- reader-closes:managed -->'
START = '<!-- reader-closes:start -->'
END = '<!-- reader-closes:end -->'
REPO = feedback.REPO
# Completed producer runs as workflow_run carries them: name equals the run-name
# (display_title), and only path names the workflow file (template v0.5.1).
READER_RUN = {'name': 'Continuous reader feedback', 'display_title': 'Continuous reader feedback',
              'path': '.github/workflows/reader-feedback.lock.yml', 'event': 'schedule'}
TRANSLATION_RUN = {'name': 'Continuous Korean translation', 'display_title': 'Continuous Korean translation',
                   'path': '.github/workflows/korean-translation.lock.yml', 'event': 'schedule'}
PUBLISH_RUN = {'name': 'Verify textbook', 'display_title': 'Verify textbook', 'path': '.github/workflows/book.yml'}


def proposal_fixture():
    """A bot proposal for issue #82 shaped like PL PR #85, with this book's paths."""
    issue = {'number': 82, 'title': '[Chapter 02] 한국어 문단의 어색한 표현', 'state': 'open',
             'body': '## 본문 위치\n\nko/chapter-02/#ch02-s1\n\n## 수정 제안과 근거\n\n표현을 고쳐 주세요.',
             'html_url': f'https://github.com/{REPO}/issues/82', 'labels': [{'name': 'textbook feedback'}]}
    comments = [{'id': 7369162832, 'user': {'login': 'github-actions[bot]', 'type': 'Bot'},
                 'body': 'Pull request created: [#85](https://github.com/x/y/pull/85)'}]
    key = feedback.snapshot('issue', issue, comments)['key']
    record = {'key': key, 'source_url': issue['html_url'], 'disposition': 'change',
              'reason_ko': '번역 표현만 고쳤다.', 'target': 'ko/chapter-02/#ch02-s1',
              'sections': ['2장 §2.1'], 'validation': ['python3 verso/translation.py --check 2']}
    pull = {'number': 85, 'title': '[Reader feedback] [Chapter 02] 한국어 표현 정정', 'state': 'open',
            'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
            'author_association': 'CONTRIBUTOR', 'html_url': f'https://github.com/{REPO}/pull/85',
            'base': {'ref': 'main', 'sha': 'b' * 40}, 'head': {'repo': {'full_name': REPO}, 'sha': 'c' * 40},
            'body': f'## 문제\n독자 의견([Issue #82]({issue["html_url"]}))\n\n'
                    f'[검토한 의견 리비전]({issue["html_url"]}#reader-feedback-{key})\n'}
    files = [{'filename': f'feedback/reviews/{key}.json', 'sha': 'blob82', 'status': 'added'},
             {'filename': 'verso/ToyJaxBook/Translations/Ch02.lean', 'sha': 'tr', 'status': 'modified'}]
    return issue, comments, record, pull, files


PR_ACTIVITY = '.github/workflows/pr-activity.yml'

class ClosingIssuesTests(unittest.TestCase):
    def setUp(self):
        issue, comments, self.record, self.pr, self.files = proposal_fixture()
        self.blobs = {'blob82': self.record}
        self.original = self.pr['body']
        self.api_root = f'repos/{REPO}'
        self.patches = []
        self.current_pull = None
        self.issues = {82: issue}
        self.comments = {82: comments}
        self.failed_routes = set()
        stack = ExitStack()
        self.addCleanup(stack.close)
        directory = Path(stack.enter_context(TemporaryDirectory()))
        self.event = directory / 'event.json'
        stack.enter_context(patch.dict(os.environ, {
            'GITHUB_EVENT_PATH': str(self.event), 'GITHUB_OUTPUT': str(directory / 'output'),
            'GITHUB_RUN_ID': '1',
        }))
        for module in (feedback, actions):
            stack.enter_context(patch.object(module, 'api', side_effect=self.api))
            stack.enter_context(patch.object(module, 'pages', side_effect=self.api))
        stack.enter_context(patch.object(actions.subprocess, 'run', side_effect=self.patch_pr))

    def api(self, path, payload=None):
        self.assertTrue(path.startswith(self.api_root + '/'), path)
        route = path.removeprefix(self.api_root + '/').split('?')[0]
        if payload is not None:
            return {}  # Status and comment writes are recorded by other tests.
        if route in self.failed_routes:
            raise subprocess.CalledProcessError(1, ['gh', 'api', path], stderr='HTTP 404')
        if route == 'pulls':
            return [dict(self.pr)]
        if route == f'pulls/{self.pr["number"]}':
            return dict(self.current_pull or self.pr)
        if route == f'pulls/{self.pr["number"]}/files':
            return self.files
        if route.startswith('git/blobs/'):
            content = json.dumps(self.blobs[route.split('/')[-1]]).encode()
            return {'encoding': 'base64', 'size': len(content), 'content': base64.b64encode(content)}
        if route == 'issues':
            return []  # No failed creation fallback from gh-aw.
        if route.startswith('issues/') and route.endswith('/comments'):
            number = int(route.split('/')[1])
            record = next(r for r in self.blobs.values() if r['source_url'].endswith(f'/issues/{number}'))
            body = actions.notification(self.pr, record=record)
            return [*self.comments.get(number, []),
                    {'id': 1, 'user': {'login': 'github-actions[bot]', 'type': 'Bot'}, 'body': body}]
        if route.startswith('issues/') and route.endswith('/events'):
            return []
        if route.startswith('issues/'):
            return self.issues[int(route.split('/')[1])]
        if route == f'commits/{self.pr["head"]["sha"]}/status':
            return {'statuses': [{'context': actions.CONTEXT, 'state': 'success'}]}
        self.fail(f'Unexpected API request: {path}')

    def patch_pr(self, command, *, input, text, check, capture_output):
        self.assertEqual(command, [
            'gh', 'api', self.api_root + f'/pulls/{self.pr["number"]}', '--method', 'PATCH', '--input', '-',
        ])
        body = json.loads(input)['body']
        self.patches.append(body)
        self.pr['body'] = body  # Replay the new body on the next API read.
        return subprocess.CompletedProcess(command, 0)

    def run_plan(self, *, synchronize=False):
        # synchronize: a PR activity run that pr_event resolved to this pull request.
        event = ({'workflow_run': {'name': 'PR activity', 'path': PR_ACTIVITY, 'event': 'pull_request'}}
                 if synchronize else {'workflow_run': READER_RUN})
        self.event.write_text(json.dumps(event))
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run',
                                     'PR_NUMBER': str(self.pr['number']) if synchronize else ''}):
            actions.main()

    def add_record(self, kind, number, disposition, *, key=None):
        if kind == 'issues':
            issue = self.issues.setdefault(number, {
                'number': number, 'title': 'Reader comment', 'body': 'Revise this passage',
                'html_url': f'https://github.com/{REPO}/issues/{number}',
                'state': 'open', 'labels': [{'name': 'textbook feedback'}],
            })
            key = key or feedback.snapshot('issue', issue, self.comments.get(number, []))['key']
        key = key or f'{number:064x}'
        self.files.append({'filename': f'feedback/reviews/{key}.json', 'status': 'added', 'sha': key})
        self.blobs[key] = {
            'key': key, 'source_url': f'https://github.com/{REPO}/{kind}/{number}',
            'disposition': disposition,
        }
        return self.blobs[key]

    def expected_body(self, *numbers, covered=(), changed=()):
        parts = []
        if covered:
            parts.append('<!-- reader-closes:covered ' + ' '.join(map(str, covered)) + ' -->')
        if numbers:
            parts.append('<!-- reader-closes:linked ' + ' '.join(map(str, numbers)) + ' -->')
            parts.append('\n'.join(f'Closes #{number}' for number in numbers))
        parts.extend(f'Issue #{number}의 내용이나 댓글이 검토 뒤 바뀌어 자동 연결에서 제외했습니다. '
                     '최신 내용을 확인하고 필요하면 PR 보완을 요청하세요.' for number in changed)
        content = '\n\n'.join(parts)
        return f'{self.original}\n\n{MANAGED}\n\n{START}\n{content}\n{END}'

    def test_creates_one_block_and_replay_is_idempotent(self):
        self.run_plan()
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_only_unique_change_issues_are_sorted_for_app_pr(self):
        self.pr['user']['login'] = f'{APP_SLUG}[bot]'
        self.add_record('issues', 9, 'change')
        self.add_record('issues', 83, 'needs-discussion')
        self.add_record('issues', 84, 'no-change')
        self.add_record('issues', 82, 'change', key='f' * 64)
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(9, 82)])

    def test_discussion_record_is_rejected(self):
        self.add_record('discussions', 1, 'change')
        with self.assertRaisesRegex(ValueError, 'issue in this repository'):
            self.run_plan()
        self.assertEqual(self.patches, [])

    def test_synchronize_updates_then_removes_block_when_records_change(self):
        other = self.add_record('issues', 9, 'change')
        self.run_plan()
        self.record['disposition'] = 'no-change'
        self.run_plan(synchronize=True)
        other['disposition'] = 'no-change'
        self.run_plan(synchronize=True)
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(9, 82), self.expected_body(9), self.original])
        self.record['disposition'] = 'change'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches[-1], self.expected_body(82))

    def test_does_not_duplicate_existing_keyword_in_original_pr_body(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,))])
        self.pr['body'] = self.pr['body'].removeprefix(prefix)
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,))])

    def test_does_not_duplicate_case_insensitive_qualified_keyword_in_prose(self):
        prefix = f'This FIXES: {REPO}#82.\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.run_plan()
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,))])

    def test_new_eligible_issue_is_linked_even_after_owner_removes_prose_keyword(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        other = self.add_record('issues', 9, 'no-change')
        self.run_plan()
        self.pr['body'] = self.pr['body'].removeprefix(prefix)
        other['disposition'] = 'change'
        self.run_plan(synchronize=True)
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,)),
                                        self.expected_body(9, covered=(82,))])

    def test_removing_the_whole_block_still_opts_out_with_prose_keyword_present(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.assertEqual(self.patches, [prefix + self.expected_body(9, covered=(82,))])
        self.pr['body'] = f'{prefix}{self.original}\n\n{MANAGED}'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(9, covered=(82,))])

    def test_owner_can_delete_managed_link_leaving_covered_marker(self):
        self.pr['body'] = 'Closes #82\n\n' + self.original
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.pr['body'] = self.pr['body'].replace('Closes #9\n', '')
        self.run_plan(synchronize=True)
        self.assertEqual(len(self.patches), 1)
        self.add_record('issues', 12, 'change')
        self.run_plan(synchronize=True)
        self.run_plan(synchronize=True)
        self.assertEqual(len(self.patches), 2)
        self.assertIn('Closes #12', self.patches[-1])
        self.assertNotIn('Closes #9', self.patches[-1])

    def test_changed_issue_with_prose_keyword_warns_that_merge_still_closes_it(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.issues[82]['body'] += '\nMore details from the reader.'
        self.run_plan(synchronize=True)
        self.run_plan(synchronize=True)
        self.assertEqual(len(self.patches), 2)
        self.assertTrue(self.pr['body'].startswith(prefix))
        self.assertIn('본문의 다른 위치에 종료 키워드가 남아 있어 병합하면 이 Issue가 닫힙니다.', self.pr['body'])
        self.assertNotIn('자동 연결에서 제외했습니다', self.pr['body'])

    def test_excludes_unlabeled_pr_shaped_and_closed_issues(self):
        self.add_record('issues', 12, 'change')
        self.issues[12]['labels'] = []
        self.add_record('issues', 89, 'change')
        self.issues[89]['pull_request'] = {}
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])
        self.issues[82]['state'] = 'closed'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches[-1], self.original)

    def test_removes_existing_link_after_reader_edits_issue(self):
        self.run_plan()
        self.issues[82]['body'] += '\nMore details from the reader.'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82), self.expected_body(changed=(82,))])
        # The opt-in publication path also checks the current revision.
        self.issues[82]['labels'].append({'name': actions.CLOSE_LABEL})
        actions.close_published_issue({'merged_at': '2026-12-03'}, 82, [self.record])
        self.assertEqual(self.patches, [self.expected_body(82), self.expected_body(changed=(82,))])

    def test_human_comment_replaces_link_with_one_stable_notice(self):
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.comments[82].append({'id': 42, 'user': {'login': 'Maokami', 'type': 'User'}, 'body': 'PR 확인 중입니다.'})
        self.run_plan(synchronize=True)
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(9, 82), self.expected_body(9, changed=(82,))])
        self.comments[82].pop()
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches[-1], self.expected_body(9, 82))

    def test_skips_issue_when_lookup_fails(self):
        self.add_record('issues', 12, 'change')
        self.failed_routes.add('issues/12')
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])
        self.failed_routes.clear()
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82), self.expected_body(12, 82)])

    def test_excludes_issue_when_comment_lookup_fails(self):
        self.run_plan()
        self.failed_routes.add('issues/82/comments')
        # The notification still reports its API failure, after the link is removed.
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82), self.original])

    def test_excludes_issue_when_a_review_record_has_a_different_disposition(self):
        for disposition in ('needs-discussion', 'no-change'):
            with self.subTest(disposition=disposition):
                self.add_record('issues', 82, disposition, key='f' * 64)
                self.run_plan()
                self.assertEqual(self.patches, [])
                self.files.pop()

    def test_line_endings_and_examples_in_code(self):
        self.run_plan()
        self.pr['body'] = self.pr['body'].replace('\n', '\r\n')
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82)])
        self.patches.clear()
        self.original = '\n'.join(['<!-- Closes #82 -->', '`Closes #82`', '```text', 'Closes #82', '```', ''])
        self.pr['body'] = self.original
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_creates_block_in_empty_body(self):
        self.pr['body'] = None
        self.run_plan()
        self.assertEqual(self.patches, [f'{MANAGED}\n\n{START}\n<!-- reader-closes:linked 82 -->\n\nCloses #82\n{END}'])

    def test_does_not_overwrite_a_newer_body_or_use_records_from_an_old_head(self):
        for changes in ({'body': 'new text'}, {'head': {**self.pr['head'], 'sha': 'later'}},
                        {'state': 'closed'}, {'base': {**self.pr['base'], 'ref': 'elsewhere'}},
                        {'labels': []}):
            with self.subTest(changes=changes):
                self.current_pull = self.pr | changes
                self.run_plan()
                self.assertEqual(self.patches, [])

    def test_owner_can_remove_block_or_its_lines_and_keep_the_marker(self):
        self.run_plan()
        self.pr['body'] = f'{self.original}\n\n{MANAGED}'
        self.run_plan(synchronize=True)
        self.pr['body'] = f'{self.original}\n\n{MANAGED}\n\n{START}\n{END}'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_out_of_scope_prs_are_not_edited(self):
        for change in ({'user': {'login': 'Maokami'}, 'author_association': 'OWNER'},
                       {'base': {'ref': 'another-branch', 'sha': 'b' * 40}},
                       {'head': {'repo': {'full_name': 'reader/fork'}, 'sha': 'c' * 40}},
                       {'labels': []}):
            with self.subTest(change=change):
                saved = dict(self.pr)
                self.pr.update(change)
                self.run_plan()
                self.assertEqual(self.patches, [])
                self.pr.clear()
                self.pr.update(saved)
        self.pr['state'] = 'closed'
        self.run_plan(synchronize=True)
        self.assertEqual(self.patches, [])

    def test_smoke_pr_without_review_records_is_not_edited(self):
        self.pr['title'] = '[Smoke test] feedback pipeline — close without merging'
        self.pr['body'] = 'Smoke'
        self.files = [{'filename': 'feedback/reviews/smoke-47044629798.json', 'status': 'added', 'sha': 'smoke'}]
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_published_notification_reads_the_deployed_record(self):
        deployed = {'target': self.record['target'], 'disposition': 'change'}
        content = base64.b64encode(json.dumps(deployed).encode())
        with patch.object(actions, 'api', return_value={'content': content}) as api, \
                patch.object(actions, 'notice_changed', return_value=False), \
                patch.object(actions, 'close_published_issue') as close:
            actions.notify(self.pr, published=True, revision='a' * 40)
        self.assertIn('?ref=' + 'a' * 40, api.call_args_list[0].args[0])
        close.assert_called_once()
        self.assertEqual(close.call_args.args[1], '82')
        self.assertEqual(self.patches, [])


class NotificationTests(unittest.TestCase):
    def test_publication_is_not_claimed_on_merge(self):
        pr = {'number': 5, 'state': 'closed', 'merged_at': 'date', 'html_url': 'https://example.com/5'}
        self.assertNotIn('게시가 완료', actions.notification(pr))
        self.assertIn('게시가 완료', actions.notification(pr, published=True))

    def test_no_change_is_distinct_from_published_manuscript(self):
        pr = {'number': 42, 'html_url': 'pr-42', 'merged_at': 'today', 'state': 'closed'}
        for disposition in ('needs-discussion', 'no-change'):
            self.assertNotIn('교재에 반영되었습니다', actions.notification(pr, True, {'disposition': disposition}, 'a' * 40))
        body = actions.notification(pr, True, {'disposition': 'change', 'kind': 'issue',
                                               'target': 'ko/chapter-02/#ch02-s1-p-0123456789ab'}, 'b' * 40)
        self.assertIn(actions.PUBLIC_SITE + 'ko/chapter-02/#ch02-s1-p-0123456789ab', body)
        self.assertIn('/commit/' + 'b' * 40, body)
        # Sections have semantic tags since the chapters were renumbered.
        for target in ('chapter-00/#ch00-running', 'chapter-07/#left-first-translation-p-0123456789ab',
                       'ko/chapter-03/#sol-C03-TRACE', 'chapter-08/#shape-safety-p-0123456789ab',
                       'ko/chapter-10/#sol-C10-PIPE'):
            body = actions.notification(pr, True, {'disposition': 'change', 'target': target}, 'b' * 40)
            self.assertIn(actions.PUBLIC_SITE + target, body)
        for target in ('chapter-11/#ch11-s1', 'https://evil.example/', 'chapter-01/#ch01-s1)',
                       'chapter-03/#Evaluation-rules', 'chapter-03/#a b'):
            self.assertNotIn('교재 문단 보기', actions.notification(pr, True, {'disposition': 'change', 'target': target}, 'b' * 40))

    def test_replayed_merge_event_cannot_downgrade_publication(self):
        published = 'marker\n\n교재에 반영\n\n게시 리비전 [abc](commit/abc)'
        self.assertFalse(actions.notice_changed(published, 'marker\n\n관리자가 승인했습니다.'))
        self.assertFalse(actions.notice_changed(published, published.replace('abc', 'def')))
        self.assertTrue(actions.notice_changed('marker\n\n대기', 'marker\n\n승인'))

    def test_source_markers_are_restricted_and_unique(self):
        body = '<!-- reader-source: issue:42 -->\n<!-- reader-source: issue:42 -->\n<!-- reader-source: discussion:4 -->'
        self.assertEqual(actions.sources({'user': {'login': 'github-actions[bot]'}, 'body': body}, []), [('issue', '42')])
        self.assertEqual(actions.sources({'user': {'login': 'reader'}, 'body': body}, []), [])

    def test_notify_updates_one_bot_comment_and_ignores_copied_markers(self):
        pr = {'number': 24, 'html_url': 'pr-24', 'state': 'open', 'merged_at': None,
              'user': {'login': 'github-actions[bot]'}, 'body': '<!-- reader-source: issue:7 -->', 'labels': []}
        marker = '<!-- reader-proposal: 24 -->'
        copied = {'id': 1, 'user': {'login': 'reader'}, 'body': marker + '\nfake'}
        ours = {'id': 2, 'user': {'login': 'github-actions[bot]'}, 'body': marker + '\n\nold'}
        writes = []
        with patch.object(actions, 'proposal_records', return_value=[]), \
                patch.object(actions, 'pages', return_value=[copied, ours]), \
                patch.object(actions, 'api', side_effect=lambda *a: writes.append(a)), \
                patch.object(actions, 'patch_body', side_effect=lambda *a: writes.append(('PATCH', *a))):
            actions.notify(pr)
        self.assertEqual(len(writes), 1)
        self.assertEqual(writes[0][:2], ('PATCH', f'repos/{REPO}/issues/comments/2'))
        with patch.object(actions, 'proposal_records', return_value=[]), \
                patch.object(actions, 'pages', return_value=[copied]), \
                patch.object(actions, 'api', side_effect=lambda *a: writes.append(a)):
            actions.notify(pr)
        self.assertEqual(writes[-1][0], f'repos/{REPO}/issues/7/comments')


class PlanTests(unittest.TestCase):
    def test_duplicate_builds_and_automatic_failure_retries_are_avoided(self):
        self.assertTrue(actions.needs_book_check(None))
        self.assertFalse(actions.needs_book_check({'state': 'success'}))
        self.assertFalse(actions.needs_book_check({'state': 'failure'}))
        self.assertTrue(actions.needs_book_check({'state': 'failure'}, retry=True))
        status = {'state': 'pending', 'target_url': f'https://github.com/{REPO}/actions/runs/123'}
        with patch.object(actions, 'api', return_value={'status': 'in_progress'}):
            self.assertFalse(actions.needs_book_check(status, retry=True))
        with patch.object(actions, 'api', return_value={'status': 'completed'}):
            self.assertTrue(actions.needs_book_check(status))
        with patch.object(actions, 'api', side_effect=subprocess.CalledProcessError(1, 'gh', stderr='(HTTP 404)')):
            self.assertTrue(actions.needs_book_check(status))

    def test_trusted_translation_requires_automation_same_repo_main_and_prefix(self):
        pr = {'user': {'login': 'github-actions[bot]'}, 'head': {'repo': {'full_name': REPO}},
              'base': {'ref': 'main'}, 'title': '[Korean translation] Ch02'}
        self.assertTrue(actions.trusted_translation(pr))
        for change in ({'user': {'login': 'reader'}}, {'head': {'repo': {'full_name': 'x/y'}}},
                       {'base': {'ref': 'other'}}, {'title': 'Ch02'}):
            self.assertFalse(actions.trusted_translation(pr | change))

    def run_main(self, event_name, event, prs, statuses=(), *, pr_number='', events=(), later_runs=0):
        writes = []

        def api(path, payload=None):
            if payload is not None:
                writes.append((path, payload))
                return {}
            if '/status' in path:
                return {'statuses': list(statuses)}
            if path.startswith(f'repos/{REPO}/pulls/'):
                return prs[0]
            if path.startswith(f'repos/{REPO}/actions/workflows/reader-feedback.lock.yml/runs?'):
                return {'workflow_runs': [self.queue_run(path)] * later_runs}
            raise AssertionError(path)

        def pages(path):
            return list(events) if path.endswith('/events') else prs
        with TemporaryDirectory() as tmp:
            event_path, output = Path(tmp, 'event.json'), Path(tmp, 'output')
            event_path.write_text(json.dumps(event))
            with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': event_name,
                                         'GITHUB_OUTPUT': str(output), 'GITHUB_RUN_ID': '77',
                                         'PR_NUMBER': pr_number}), \
                    patch.object(actions, 'api', side_effect=api), \
                    patch.object(actions, 'pages', side_effect=pages), \
                    patch.object(actions, 'blocked_proposals', return_value=[]), \
                    patch.object(actions, 'notify') as notify:
                actions.main()
            values = dict(line.split('=', 1) for line in output.read_text().splitlines())
        return values, writes, notify

    def bot_pr(self, **changes):
        pr = {'number': 30, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
              'state': 'open', 'title': '[Reader feedback] [Chapter 01] x', 'base': {'ref': 'main', 'sha': 'b' * 40},
              'head': {'repo': {'full_name': REPO}, 'sha': 'c' * 40}}
        pr.update(changes)
        return pr

    def test_bot_proposal_gets_a_pending_status_and_a_build(self):
        values, writes, notify = self.run_main('workflow_run', {'workflow_run': READER_RUN},
                                               [self.bot_pr()])
        self.assertEqual(json.loads(values['matrix']), {'include': [{'number': 30, 'sha': 'c' * 40, 'base': 'b' * 40}]})
        self.assertEqual(values['has_prs'], 'true')
        self.assertEqual(writes, [(f'repos/{REPO}/statuses/{"c" * 40}', {
            'state': 'pending', 'context': 'Textbook verification',
            'description': 'Verifying the proposed textbook revision',
            'target_url': f'https://github.com/{REPO}/actions/runs/77'})])
        notify.assert_called_once()

    def test_translation_draft_is_built_but_not_notified(self):
        pr = self.bot_pr(labels=[], title='[Korean translation] Ch03')
        values, _, notify = self.run_main('workflow_run', {'workflow_run': TRANSLATION_RUN}, [pr])
        self.assertEqual(values['has_prs'], 'true')
        notify.assert_not_called()

    def test_human_and_fork_prs_are_not_built_and_success_is_not_rebuilt(self):
        for pr in (self.bot_pr(user={'login': 'Maokami'}, author_association='OWNER'),
                   self.bot_pr(head={'repo': {'full_name': 'reader/fork'}, 'sha': 'c' * 40})):
            values, writes, _ = self.run_main('workflow_run', {'workflow_run': READER_RUN}, [pr])
            self.assertEqual((values['has_prs'], writes), ('false', []))
        values, writes, _ = self.run_main('workflow_run', {'workflow_run': READER_RUN},
                                          [self.bot_pr()], [{'context': 'Textbook verification', 'state': 'success'}])
        self.assertEqual((values['has_prs'], writes), ('false', []))

    PR_EVENT = {'workflow_run': {'name': 'PR activity', 'path': PR_ACTIVITY, 'event': 'pull_request'}}

    def test_decision_close_wakes_queue_once(self):
        pr = self.bot_pr(state='closed', closed_at='2026-12-08T05:00:00Z')
        values, _, notify = self.run_main('workflow_run', self.PR_EVENT, [pr], pr_number='30')
        self.assertEqual(values['wake_queue'], 'true')
        notify.assert_called_once_with(pr, sync_closing=True)
        # A feedback run after the close means the queue already resumed.
        values, _, _ = self.run_main('workflow_run', self.PR_EVENT, [pr], pr_number='30', later_runs=1)
        self.assertEqual(values['wake_queue'], 'false')
        # Only a single named pull request (PR activity or a recovery dispatch) can resume it.
        values, _, _ = self.run_main('workflow_run', {'workflow_run': READER_RUN}, [pr])
        self.assertEqual(values['wake_queue'], 'false')

    @staticmethod
    def queue_run(path):
        event = 'schedule' if 'event=schedule' in path else 'workflow_dispatch'
        return {'event': event, 'status': 'completed', 'conclusion': 'success',
                'head_branch': 'main', 'head_repository': {'full_name': REPO}}

    def queue_api(self, pr, posts, statuses, *, dispatch=None, runs=(), fail_success_receipt=False):
        """GitHub as the resume step sees it: the PR, its commit statuses, queue runs and dispatches."""
        sha = pr['head']['sha']

        def api(path, payload=None):
            if path == f'repos/{REPO}/pulls/{pr["number"]}':
                return pr
            if path == f'repos/{REPO}/commits/{sha}/status':
                return {'statuses': list(statuses)}
            if path == f'repos/{REPO}/statuses/{sha}' and payload is not None:
                if fail_success_receipt and payload['state'] == 'success':
                    raise subprocess.CalledProcessError(1, 'gh', stderr='HTTP 502')
                statuses[:] = [s for s in statuses if s['context'] != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{REPO}/actions/workflows/reader-feedback.lock.yml/runs?'):
                return {'workflow_runs': list(runs)}
            if path == f'repos/{REPO}/actions/workflows/reader-feedback.lock.yml/dispatches':
                posts.append(payload)
                return dispatch(len(posts)) if callable(dispatch) else dispatch
            raise AssertionError(path)
        return api

    def test_concurrent_plans_resume_the_queue_once(self):
        # Review scenario: the fast follow-up (branch key) and the recovery (PR key) plan the
        # same closed proposal before any Continuous reader feedback run exists. Both plans
        # say wake_queue=true; the serialized resume step must dispatch only once, even when
        # the dispatched run is never listed (DT #75): the receipt blocks the second POST.
        pr = self.bot_pr(state='closed', closed_at='2026-12-08T05:00:00Z')
        fast, _, _ = self.run_main('workflow_run', self.PR_EVENT, [pr], pr_number='30')
        recovery, _, _ = self.run_main('workflow_dispatch', {'inputs': {'pull_request': '30', 'retry_failed': 'false'}},
                                       [pr], pr_number='30')
        self.assertEqual((fast['wake_queue'], recovery['wake_queue']), ('true', 'true'))
        self.assertEqual((fast['number'], recovery['number']), ('30', '30'))
        for dispatch in (None, {'workflow_run_id': 901, 'html_url': f'https://github.com/{REPO}/actions/runs/901'}):
            with self.subTest(dispatch=dispatch):
                posts, statuses = [], []
                with patch.object(actions, 'api', side_effect=self.queue_api(pr, posts, statuses, dispatch=dispatch)), \
                        patch.dict(os.environ, {'GITHUB_RUN_ID': '77'}), patch('builtins.print'):
                    self.assertTrue(actions.resume_queue('30', sleep=lambda _: None, attempts=2))
                    self.assertFalse(actions.resume_queue('30', sleep=lambda _: None, attempts=2))
                self.assertEqual(posts, [{'ref': 'main', 'return_run_details': True}])
                receipt = statuses[-1]
                self.assertEqual((receipt['context'], receipt['state']), ('Reader feedback queue', 'success'))
                self.assertTrue(receipt['description'].startswith('Resumed after 2026-12-08T05:00:00Z'))
                # Reopened and closed again: a new closed_at resumes the queue once more.
                with patch.object(actions, 'api', side_effect=self.queue_api(
                        dict(pr, closed_at='2026-12-08T07:00:00Z'), posts, statuses, dispatch=dispatch)), \
                        patch.dict(os.environ, {'GITHUB_RUN_ID': '78'}), patch('builtins.print'):
                    self.assertTrue(actions.resume_queue('30', sleep=lambda _: None, attempts=2))
                self.assertEqual(len(posts), 2)

    def test_resume_queue_keeps_the_pending_marker_unless_github_rejects(self):
        pr = self.bot_pr(state='closed', closed_at='2026-12-08T05:00:00Z')
        # The POST was accepted but the success receipt could not be written: the pending
        # marker written before the POST keeps the next serialized job from posting again.
        for label, kwargs in [
            ('receipt write failed', {'dispatch': {'workflow_run_id': 902}, 'fail_success_receipt': True}),
            ('response lost', {'dispatch': lambda _: (_ for _ in ()).throw(
                subprocess.CalledProcessError(1, 'gh', stderr='connection reset'))}),
        ]:
            with self.subTest(label=label):
                posts, statuses = [], []
                with patch.object(actions, 'api', side_effect=self.queue_api(pr, posts, statuses, **kwargs)), \
                        patch.dict(os.environ, {'GITHUB_RUN_ID': '77'}), patch('builtins.print'):
                    with self.assertRaises(subprocess.CalledProcessError):
                        actions.resume_queue('30', sleep=lambda _: None, attempts=1)
                    self.assertFalse(actions.resume_queue('30', sleep=lambda _: None, attempts=1))
                self.assertEqual(len(posts), 1)
                self.assertEqual(statuses[-1]['state'], 'pending')
        # An explicit HTTP 4xx rejection clears the marker to error, so a later job retries.
        posts, statuses = [], []

        def reject_first(count):
            if count == 1:
                raise subprocess.CalledProcessError(1, 'gh', stderr='HTTP 422 Unprocessable Entity')
            return {'workflow_run_id': 903}
        with patch.object(actions, 'api', side_effect=self.queue_api(pr, posts, statuses, dispatch=reject_first)), \
                patch.dict(os.environ, {'GITHUB_RUN_ID': '77'}), patch('builtins.print'):
            with self.assertRaises(subprocess.CalledProcessError):
                actions.resume_queue('30', sleep=lambda _: None, attempts=1)
            self.assertEqual(statuses[-1]['state'], 'error')
            self.assertTrue(actions.resume_queue('30', sleep=lambda _: None, attempts=1))
        self.assertEqual(len(posts), 2)
        self.assertEqual(statuses[-1]['description'], 'Resumed after 2026-12-08T05:00:00Z (run 903)')

    def test_closed_pr_recovery_plans_and_resumes_once_but_skips_a_reopened_pr(self):
        pr = self.bot_pr(state='closed', closed_at='2026-12-08T05:00:00Z')
        recovery = {'inputs': {'pull_request': '30', 'retry_failed': 'false',
                               'pr_head': f'{REPO}:reader-feedback/30'}}
        values, _, notify = self.run_main('workflow_dispatch', recovery, [pr], pr_number='30')
        self.assertEqual((values['wake_queue'], values['number']), ('true', '30'))
        notify.assert_called_once_with(pr, sync_closing=True)
        posts, statuses = [], []
        with patch.object(actions, 'api', side_effect=self.queue_api(pr, posts, statuses,
                                                                     dispatch={'workflow_run_id': 904})), \
                patch.dict(os.environ, {'GITHUB_RUN_ID': '77', 'PR_NUMBER': values['number']}), patch('builtins.print'):
            actions.cli(['--resume-queue'])
        self.assertEqual(len(posts), 1)
        # Reopened while the recovery waited: no notice, no verification, no queue resumption.
        reopened = self.bot_pr()
        values, writes, notify = self.run_main('workflow_dispatch', recovery, [reopened], pr_number='30')
        self.assertEqual((values['has_prs'], values['wake_queue'], writes), ('false', 'false', []))
        notify.assert_not_called()
        with patch.dict(os.environ, {'PR_NUMBER': ''}), self.assertRaisesRegex(ValueError, 'PR_NUMBER'):
            actions.cli(['--resume-queue'])

    def test_notice_only_recovery_never_resumes_the_queue(self):
        # A recovery requested from a public wake-up (resume_queue=false) still notifies
        # but plans no queue resumption; the scheduled recovery or the fast path does that.
        pr = self.bot_pr(state='closed', closed_at='2026-12-08T05:00:00Z')
        notice = {'inputs': {'pull_request': '30', 'retry_failed': 'false', 'resume_queue': 'false'}}
        values, _, notify = self.run_main('workflow_dispatch', notice, [pr], pr_number='30')
        self.assertEqual((values['wake_queue'], values['number']), ('false', ''))
        notify.assert_called_once_with(pr, sync_closing=True)
        full = {'inputs': {'pull_request': '30', 'retry_failed': 'false', 'resume_queue': 'true'}}
        values, _, _ = self.run_main('workflow_dispatch', full, [pr], pr_number='30')
        self.assertEqual((values['wake_queue'], values['number']), ('true', '30'))

    def test_pr_number_must_be_a_number(self):
        for bad in ('0', '30 ', '-1', 'x', '30;1'):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'PR_NUMBER'):
                self.run_main('workflow_run', self.PR_EVENT, [self.bot_pr()], pr_number=bad)

    def test_reopened_after_a_failed_check_retries_once(self):
        failed = {'context': 'Textbook verification', 'state': 'failure', 'updated_at': '2026-12-08T05:00:00Z'}
        reopened = [{'event': 'labeled', 'created_at': '2026-12-08T06:00:00Z'},
                    {'event': 'reopened', 'created_at': '2026-12-08T05:30:00Z'}]
        values, writes, _ = self.run_main('workflow_run', self.PR_EVENT, [self.bot_pr()], [failed],
                                          pr_number='30', events=reopened)
        self.assertEqual(values['has_prs'], 'true')
        self.assertEqual(writes[0][1]['state'], 'pending')
        # The retry rewrote the status; a later label or synchronize signal does not retry again.
        rewritten = dict(failed, updated_at='2026-12-08T05:40:00Z')
        values, writes, _ = self.run_main('workflow_run', self.PR_EVENT, [self.bot_pr()], [rewritten],
                                          pr_number='30', events=reopened)
        self.assertEqual((values['has_prs'], writes), ('false', []))
        # Without a reopening, a failed check stays failed.
        values, _, _ = self.run_main('workflow_run', self.PR_EVENT, [self.bot_pr()], [failed],
                                     pr_number='30', events=reopened[:1])
        self.assertEqual(values['has_prs'], 'false')

    def test_fallback_issue_fails_the_followup(self):
        with TemporaryDirectory() as tmp:
            event_path = Path(tmp, 'event.json')
            event_path.write_text(json.dumps({'workflow_run': READER_RUN}))
            with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': 'workflow_run'}), \
                    patch.object(actions, 'blocked_proposals', return_value=[{'html_url': 'fallback-17'}]):
                with self.assertRaisesRegex(RuntimeError, 'fallback-17'):
                    actions.main()

    def test_publication_requires_the_current_public_deployment(self):
        event = {'workflow_run': PUBLISH_RUN | {'head_sha': 'a' * 40, 'head_branch': 'main', 'event': 'push'}}
        with TemporaryDirectory() as tmp:
            event_path = Path(tmp, 'event.json')
            event_path.write_text(json.dumps(event))
            with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': 'workflow_run'}), \
                    patch.object(actions, 'published_head', return_value='d' * 40), \
                    patch.object(actions, 'pages') as pages, patch('builtins.print'):
                actions.main()
            pages.assert_not_called()

    def test_a_superseded_deploy_does_not_announce_an_unserved_merge(self):
        # Main commits A then B: A's deploy job sees B, skips its push, and still records a
        # successful github-pages deployment of A. Pages keeps serving the previous commit P.
        A, B, P, merge = 'a' * 40, 'b' * 40, 'f' * 40, '9' * 40
        pr = self.bot_pr(state='closed', merged_at='2026-12-07T10:00:00Z', merge_commit_sha=merge)
        contains = {(merge, A): 'identical', (merge, B): 'behind', (merge, P): 'behind'}

        def run(served):
            event = {'workflow_run': PUBLISH_RUN | {'head_sha': A, 'head_branch': 'main', 'event': 'push'}}
            def api(path, payload=None):
                if '/compare/' in path:
                    base, head = path.rsplit('/compare/', 1)[1].split('...')
                    return {'status': contains[(base, head)]}
                raise AssertionError(path)
            with TemporaryDirectory() as tmp:
                event_path = Path(tmp, 'event.json')
                event_path.write_text(json.dumps(event))
                with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': 'workflow_run',
                                             'GITHUB_OUTPUT': str(Path(tmp, 'out'))}), \
                        patch.object(actions, 'published_head', return_value=A), \
                        patch.object(actions, 'served_revision', return_value=served), \
                        patch.object(actions, 'api', side_effect=api), \
                        patch.object(actions, 'pages', return_value=[pr]), \
                        patch.object(actions, 'notify') as notify, patch('builtins.print'):
                    actions.main()
            return notify
        self.assertFalse(run(P).called, 'Pages still serves P, which lacks the merge')
        self.assertFalse(run(None).called, 'an unreadable release.json announces nothing')
        contains[(merge, B)] = 'ahead'
        notify = run(B)
        notify.assert_called_once_with(pr, published=True, revision=B)

    def test_a_reverted_correction_does_not_stop_other_publication_notices(self):
        # Review: a later revert removed one record from the served tree; the 404 escaped and
        # stopped the notice for every other reader.
        served, merge_a, merge_b = 'b' * 40, '7' * 40, '8' * 40
        first = self.bot_pr(number=31, state='closed', merged_at='2026-12-07T10:00:00Z', merge_commit_sha=merge_a)
        second = self.bot_pr(number=32, state='closed', merged_at='2026-12-07T11:00:00Z', merge_commit_sha=merge_b)
        event = {'workflow_run': PUBLISH_RUN | {'head_sha': served, 'head_branch': 'main', 'event': 'push'}}
        missing = subprocess.CalledProcessError(1, ['gh'], stderr='gh: Not Found (HTTP 404)')
        with TemporaryDirectory() as tmp:
            event_path = Path(tmp, 'event.json')
            event_path.write_text(json.dumps(event))
            with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': 'workflow_run',
                                         'GITHUB_OUTPUT': str(Path(tmp, 'out'))}), \
                    patch.object(actions, 'published_head', return_value=served), \
                    patch.object(actions, 'served_revision', return_value=served), \
                    patch.object(actions, 'api', side_effect=lambda path, payload=None: {'status': 'ahead'}), \
                    patch.object(actions, 'pages', return_value=[first, second]), \
                    patch.object(actions, 'notify', side_effect=[actions.CorrectionWithdrawn('x.json'), None]) as notify, \
                    patch('builtins.print'):
                actions.main()
        self.assertEqual([c.args[0]['number'] for c in notify.call_args_list], [31, 32])

    def test_only_a_missing_record_counts_as_withdrawn(self):
        pr = self.bot_pr(state='closed', merged_at='2026-12-07T10:00:00Z')
        record = {'key': 'k', 'kind': 'issue', 'number': 5}
        for stderr, expected in (('gh: Not Found (HTTP 404)', actions.CorrectionWithdrawn),
                                 ('gh: Server Error (HTTP 502)', subprocess.CalledProcessError)):
            error = subprocess.CalledProcessError(1, ['gh'], stderr=stderr)
            with self.subTest(stderr=stderr), patch.object(actions, 'proposal_records', return_value=[record]), \
                    patch.object(actions, 'api', side_effect=error):
                with self.assertRaises(expected):
                    actions.notify(pr, published=True, revision='b' * 40)

    def test_served_revision_reads_the_public_release(self):
        self.assertEqual(actions.served_revision(lambda url: {'source_commit': 'e' * 40}), 'e' * 40)
        self.assertIsNone(actions.served_revision(lambda url: {'source_commit': 'unknown'}))
        def broken(url):
            raise OSError('offline')
        self.assertIsNone(actions.served_revision(broken))

    def test_published_head_reads_the_public_book_environment(self):
        calls = []

        def api(path):
            calls.append(path)
            return [{'state': 'success'}]
        with patch.object(actions, 'iter_pages', return_value=iter([{'id': 5, 'sha': 'e' * 40}])) as deployments, \
                patch.object(actions, 'api', side_effect=api):
            self.assertEqual(actions.published_head(), 'e' * 40)
        self.assertIn('environment=github-pages', deployments.call_args.args[0])
        book = (REPO_ROOT / '.github/workflows/book.yml').read_text()
        self.assertIn('name: github-pages', book)
        self.assertEqual(actions.PUBLISH_WORKFLOW, '.github/workflows/book.yml')
        self.assertTrue(book.startswith('name: Verify textbook\n'))
        self.assertIn('Verify textbook', (REPO_ROOT / '.github/workflows/reader-feedback-followup.yml').read_text())


if __name__ == '__main__':
    unittest.main()
