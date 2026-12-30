import base64
import json
import re
import sys
import unittest
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
from automation_common import APP_SLUG  # noqa: E402
import feedback_actions as actions  # noqa: E402
import reader_feedback as f  # noqa: E402
import review_capacity as capacity  # noqa: E402

WORKFLOW = (REPO_ROOT / '.github/workflows/reader-feedback.md').read_text()
INTAKE_APP = next(iter(f.READER_INTAKE_LOGINS))


def frontmatter():
    return WORKFLOW.split('\n---\n', 1)[0]


class IntakeTests(unittest.TestCase):
    def item(self):
        return {'number': 1, 'title': '[Chapter 01] Question', 'body': 'Question',
                'html_url': f'https://github.com/{f.REPO}/issues/1'}

    def test_bot_reply_does_not_requeue_and_human_edit_does(self):
        item = self.item()
        comment = {'id': 1, 'body': 'Why?', 'user': {'login': 'reader', 'type': 'User'}}
        before = f.snapshot('issue', item, [comment])
        bot = {'id': 2, 'body': 'Proposal ready', 'user': {'login': 'github-actions[bot]', 'type': 'Bot'}}
        self.assertEqual(before, f.snapshot('issue', item, [comment, bot]))
        comment['body'] = 'Why? Here is a counterexample.'
        self.assertNotEqual(before['key'], f.snapshot('issue', item, [comment])['key'])

    def test_snapshot_ignores_labels_and_timestamps(self):
        item = self.item()
        key = f.snapshot('issue', item, [])['key']
        labeled = item | {'labels': [{'name': 'textbook feedback'}], 'updated_at': '2026-12-07T00:00:00Z'}
        self.assertEqual(f.snapshot('issue', labeled, [])['key'], key)
        self.assertEqual(set(f.snapshot('issue', item, [])), {'key', 'kind', 'number', 'url', 'title'})

    def test_closed_proposals_deduplicate_but_forged_markers_do_not(self):
        item = f.snapshot('issue', self.item(), [])
        pr = {'body': '<!-- reader-feedback: ' + item['key'] + ' -->', 'state': 'closed',
              'user': {'login': 'reader'}, 'labels': [{'name': f.LABEL}]}
        with patch.object(f, 'pages', return_value=[]):
            self.assertEqual(f.pending([item], [pr]), [item])
        pr['user']['login'] = 'github-actions[bot]'
        self.assertEqual(f.pending([item], [pr]), [])
        pr['user']['login'] = f'{APP_SLUG}[bot]'
        self.assertEqual(f.pending([item], [pr]), [])

    def test_markdown_link_marker_survives_comment_stripping(self):
        item = f.snapshot('issue', self.item(), [])
        link = f'[검토한 의견 리비전]({item["url"]}#reader-feedback-{item["key"]})'
        pr = {'body': link, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        self.assertEqual(f.pending([item], [pr]), [])
        self.assertEqual(actions.sources(pr, []), [('issue', '1')])
        other = link.replace(f.REPO, 'someone/else')
        self.assertEqual(f.body_keys(other), [])
        self.assertEqual(f.body_sources(other), [])

    def test_paginated_rest(self):
        with patch('automation_common.api', side_effect=[list(range(100)), [101]]) as call:
            self.assertEqual(len(f.pages('repos/a/b/issues?state=open')), 101)
            self.assertIn('&per_page=100&page=2', call.call_args.args[0])

    def test_only_trusted_workflow_fallback_issues_block(self):
        issue = {'html_url': 'https://example.com/17',
                 'user': {'login': 'github-actions[bot]'},
                 'labels': [{'name': f.LABEL}],
                 'body': f.FALLBACK_MARKER}
        forged = dict(issue, user={'login': 'reader'})
        pr = dict(issue, pull_request={})
        unrelated = dict(issue, body='Other workflow')
        with patch.object(f, 'pages', return_value=[issue, forged, pr, unrelated]) as pages:
            self.assertEqual(f.blocked_proposals(), [issue])
            self.assertIn('labels=reader%20proposal', pages.call_args.args[0])

    def test_blocked_intake_does_not_collect_or_run_ai(self):
        with patch.dict(f.os.environ, {'SMOKE_TEST': 'false', 'GITHUB_OUTPUT': '', 'GITHUB_EVENT_NAME': 'schedule'}), \
                patch.object(f, 'blocked_proposals', return_value=[{'html_url': 'https://example.com/17'}]), \
                patch.object(f, 'collect') as collect, \
                patch.object(f, 'pages', return_value=[]), patch('builtins.print') as output:
            f.main()
            collect.assert_not_called()
            self.assertFalse(json.loads(output.call_args_list[0].args[0])['run'])

    def test_outstanding_bot_proposal_waits(self):
        proposal = {'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        with patch.dict(f.os.environ, {'SMOKE_TEST': 'false', 'GITHUB_OUTPUT': '', 'GITHUB_EVENT_NAME': 'schedule'}), \
                patch.object(f, 'pages', return_value=[proposal]), patch.object(f, 'collect') as collect, \
                patch('builtins.print') as output:
            f.main()
            collect.assert_not_called()
            report = json.loads(output.call_args_list[0].args[0])
            self.assertEqual((report['run'], report['outstanding_proposal']), (False, True))

    def test_at_most_three_items_and_missing_key_fails_closed(self):
        items = [{'key': str(n)} for n in range(5)]
        with patch.dict(f.os.environ, {'SMOKE_TEST': 'false', 'GITHUB_OUTPUT': '', 'GITHUB_EVENT_NAME': 'schedule',
                                     'HAS_KEY': 'true'}), \
                patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals', return_value=[]), \
                patch.object(f, 'collect', return_value=items), patch('builtins.print') as output:
            f.main()
            self.assertEqual(len(json.loads(output.call_args_list[0].args[0])['selected']), 3)
        with patch.dict(f.os.environ, {'SMOKE_TEST': 'false', 'GITHUB_OUTPUT': '', 'GITHUB_EVENT_NAME': 'schedule',
                                     'HAS_KEY': 'false'}), \
                patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals', return_value=[]), \
                patch.object(f, 'collect', return_value=items), self.assertRaisesRegex(RuntimeError, 'ANTHROPIC'):
            f.main()

    def test_collect_reads_only_open_labeled_issues(self):
        issue = self.item() | {'labels': [{'name': 'textbook feedback'}]}
        calls = []

        def pages(path):
            calls.append(path)
            if path.startswith(f'repos/{f.REPO}/issues?'):
                return [issue, issue | {'number': 2, 'pull_request': {}}]
            return []
        with patch.object(f, 'pages', side_effect=pages):
            found = f.collect()
        self.assertEqual([item['number'] for item in found], [1])
        self.assertIn('state=open&labels=textbook%20feedback', calls[0])
        self.assertFalse(any('discussions' in call for call in calls))

    def test_human_and_bot_identity(self):
        self.assertFalse(f.human({'author': {'login': 'robot', '__typename': 'Bot'}}))
        self.assertFalse(f.human({'user': {'login': INTAKE_APP, 'type': 'Bot'}}))
        self.assertTrue(f.human({'user': {'login': 'reader', 'type': 'User'}}))

    def test_review_records_recover_omitted_markers_for_dedup_and_notification(self):
        item = f.snapshot('issue', self.item(), [])
        pr = {'number': 24, 'body': 'No machine-readable markers',
              'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        changed = {'filename': f'feedback/reviews/{item["key"]}.json', 'status': 'added', 'sha': 'blob-sha'}
        record = {'key': item['key'], 'source_url': f'https://github.com/{f.REPO}/issues/13'}

        def blob():
            content = base64.b64encode(json.dumps(record).encode()).decode()
            return {'encoding': 'base64', 'size': 300, 'content': content}
        with patch.object(f, 'pages', return_value=[changed]), patch.object(f, 'api', side_effect=lambda path: blob()):
            self.assertEqual(f.pending([item], [pr]), [])
            self.assertEqual(actions.sources(pr), [('issue', '13')])
            for url in ('https://github.com/someone/else/issues/13',
                        f'https://github.com/{f.REPO}/discussions/13',
                        f'https://github.com/{f.REPO}/issues/13#issuecomment-1'):
                record['source_url'] = url
                with self.assertRaises(ValueError):
                    f.proposal_records(pr)
            record['source_url'] = f'https://github.com/{f.REPO}/issues/13'
            record['key'] = '0' * 64
            with self.assertRaises(ValueError):
                f.proposal_records(pr)

    def test_smoke_record_is_not_a_reader_source(self):
        pr = {'number': 21, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        with patch.object(f, 'pages', return_value=[{'filename': 'feedback/reviews/smoke-123.json', 'status': 'added'}]), \
                patch.object(f, 'api') as api:
            self.assertEqual(f.proposal_records(pr), [])
            api.assert_not_called()

    def test_fork_proposal_is_trusted_only_after_merge(self):
        pr = {'user': {'login': 'editor'}, 'labels': [{'name': f.LABEL}], 'author_association': 'COLLABORATOR',
              'head': {'repo': {'full_name': f.REPO}}}
        self.assertTrue(f.trusted_proposal(pr))
        fork = pr | {'head': {'repo': {'full_name': 'reader/fork'}}}
        self.assertFalse(f.trusted_proposal(fork))
        self.assertTrue(f.trusted_proposal(fork | {'merged_at': 'today'}))
        self.assertFalse(f.trusted_proposal(pr | {'labels': []}))

    def test_manual_queue_uses_collect(self):
        item = {'kind': 'issue', 'number': 12, 'url': 'issue-12', 'key': 'a' * 64, 'title': 't'}
        with patch.object(f, 'collect', return_value=[item]):
            self.assertIn('[issue #12](issue-12)', capacity.manual_queue('reader-feedback'))


class FeedbackEventTests(unittest.TestCase):
    def issue(self, action='opened'):
        return {'action': action, 'sender': {'login': 'reader', 'type': 'User'},
                'issue': {'state': 'open', 'labels': [{'name': 'textbook feedback'}], 'user': {'login': 'reader'}},
                'comment': {'user': {'login': 'reader', 'type': 'User'}}}

    def decision(self):
        return {'workflow_run': {'name': 'Reader feedback checks and decisions',
                'path': '.github/workflows/reader-feedback-followup.yml',
                'event': 'pull_request_target', 'conclusion': 'success',
                'repository': {'full_name': f.REPO}, 'head_repository': {'full_name': f.REPO},
                'head_sha': 'a' * 40}}

    def test_issue_lifecycle_and_feedback_label_only(self):
        for action in ('opened', 'reopened'):
            self.assertTrue(f.event_qualifies('issues', self.issue(action)))
        e = self.issue('labeled')
        e['label'] = {'name': 'textbook feedback'}
        self.assertTrue(f.event_qualifies('issues', e))
        e['label']['name'] = 'unrelated'
        self.assertFalse(f.event_qualifies('issues', e))
        e = self.issue('edited')
        e['changes'] = {'body': {'from': 'old'}}
        self.assertTrue(f.event_qualifies('issues', e))
        e['changes'] = {'milestone': {}}
        self.assertFalse(f.event_qualifies('issues', e))
        self.assertFalse(f.event_qualifies('issues', self.issue('closed')))

    def test_unrelated_closed_and_pr_issues_are_ignored(self):
        for change in ({'labels': []}, {'state': 'closed'}, {'pull_request': {}}):
            e = self.issue('created')
            e['issue'].update(change)
            self.assertFalse(f.event_qualifies('issue_comment', e))

    def test_comments_include_edits_and_deletions(self):
        for action in ('created', 'edited', 'deleted'):
            self.assertTrue(f.event_qualifies('issue_comment', self.issue(action)))
        self.assertFalse(f.event_qualifies('discussion_comment', self.issue('created')))

    def test_bot_sender_and_bot_notifications_never_trigger(self):
        e = self.issue('created')
        e['sender'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertFalse(f.event_qualifies('issue_comment', e))
        e['sender'] = {'login': 'maintainer', 'type': 'User'}
        e['comment']['user'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertFalse(f.event_qualifies('issue_comment', e))

    def test_reader_intake_app_issue_wakes_review_but_nothing_else_from_bots(self):
        app = {'login': INTAKE_APP, 'type': 'Bot'}
        e = self.issue('opened')
        e['sender'] = app
        e['issue']['user'] = {'login': INTAKE_APP}
        self.assertTrue(f.event_qualifies('issues', e))
        # Same sender for other actions, comments, or an issue written by someone else.
        for action in ('edited', 'labeled', 'reopened'):
            other = dict(e, action=action, changes={'body': {}}, label={'name': 'textbook feedback'})
            self.assertFalse(f.event_qualifies('issues', other))
        self.assertFalse(f.event_qualifies('issue_comment', dict(e, action='created', comment={'user': app})))
        self.assertFalse(f.event_qualifies('issues', dict(e, issue=dict(e['issue'], user={'login': 'reader'}))))
        unlabeled = dict(e, issue=dict(e['issue'], labels=[]))
        self.assertFalse(f.event_qualifies('issues', unlabeled))
        for login in ('github-actions[bot]', 'other-app[bot]', *f.AUTOMATION_LOGINS):
            forged = dict(e, sender={'login': login, 'type': 'Bot'}, issue=dict(e['issue'], user={'login': login}))
            self.assertFalse(f.event_qualifies('issues', forged), login)
        self.assertTrue(f.READER_INTAKE_LOGINS.isdisjoint(f.AUTOMATION_LOGINS))

    def test_reader_intake_issue_body_is_part_of_the_snapshot(self):
        issue = {'number': 3, 'title': '[Chapter 01] 오타', 'body': 'Chapter: 01\n\nKind: correction',
                 'html_url': f'https://github.com/{f.REPO}/issues/3', 'user': {'login': INTAKE_APP, 'type': 'Bot'}}
        key = f.snapshot('issue', issue, [])['key']
        self.assertNotEqual(key, f.snapshot('issue', issue | {'body': 'changed'}, [])['key'])

    CLOSED_PR = {'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
                 'state': 'closed', 'closed_at': '2026-12-08T05:00:00Z', 'merged_at': None,
                 'base': {'ref': 'main'}, 'head': {'repo': {'full_name': 'Maokami/lean4-compiler-verification'}}}

    QUEUE_RUN = {'event': 'workflow_dispatch', 'status': 'completed', 'conclusion': 'success',
                 'head_branch': 'main', 'head_repository': {'full_name': 'Maokami/lean4-compiler-verification'}}

    def releases(self, pr, runs=()):
        calls = []

        def api(path, *args, **kwargs):
            calls.append(path)
            if path.endswith('/status'):
                return {'statuses': []}
            event = re.search(r'[?&]event=([a-z_]+)', path)[1]
            return {'workflow_runs': [r for r in runs if r['event'] == event]}
        with patch.object(actions, 'api', side_effect=api):
            return actions.decision_releases_queue(pr), calls

    def test_decision_wakeup_cannot_form_a_workflow_loop(self):
        pr = dict(self.CLOSED_PR, labels=[{'name': f.LABEL}], head={'repo': {'full_name': f.REPO}, 'sha': 'a' * 40})
        # A closed bot proposal resumes the queue until a queue-checking feedback run starts after it closed.
        released, calls = self.releases(pr)
        self.assertTrue(released)
        runs = f'repos/{f.REPO}/actions/workflows/reader-feedback.lock.yml/runs'
        self.assertEqual(calls, [f'repos/{f.REPO}/commits/{"a" * 40}/status',
                                 f'{runs}?event=workflow_dispatch&created=%3E%3D2026-12-08T05:00:00Z&per_page=10',
                                 f'{runs}?event=schedule&created=%3E%3D2026-12-08T05:00:00Z&per_page=10'])
        # A later signal for the same PR (label, synchronize, recovery) resumes nothing again.
        self.assertFalse(self.releases(pr, [self.QUEUE_RUN])[0])
        self.assertFalse(self.releases(pr, [dict(self.QUEUE_RUN, event='schedule')])[0])
        self.assertFalse(self.releases(pr, [dict(self.QUEUE_RUN, status='queued', conclusion=None)])[0])
        # A comment run on another issue (DT #75), a failed run or another branch is not a resumption.
        for run in (dict(self.QUEUE_RUN, event='issue_comment'), dict(self.QUEUE_RUN, conclusion='failure'),
                    dict(self.QUEUE_RUN, head_branch='other'),
                    dict(self.QUEUE_RUN, head_repository={'full_name': 'reader/fork'})):
            with self.subTest(run=run):
                self.assertTrue(self.releases(pr, [run])[0])
        # Closing without merging resumes the queue as well.
        self.assertTrue(self.releases(dict(pr, merged_at='2026-12-08T05:00:00Z'))[0])
        self.assertFalse(f.event_qualifies('workflow_run', self.decision()))

    def test_decision_wakeup_requires_same_repo_closed_bot_proposal(self):
        pr = dict(self.CLOSED_PR, labels=[{'name': f.LABEL}], head={'repo': {'full_name': f.REPO}})
        for change in ({'state': 'open'}, {'closed_at': None}, {'user': {'login': 'reader'}},
                       {'head': {'repo': {'full_name': 'other/fork'}}}, {'base': {'ref': 'other'}}):
            released, calls = self.releases(dict(pr, **change))
            self.assertFalse(released, change)
            self.assertEqual(calls, [], change)

    def test_irrelevant_event_exits_before_any_api_or_ai(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issue_comment', 'GITHUB_EVENT_PATH': 'event.json', 'GITHUB_OUTPUT': ''}), \
             patch.object(f.Path, 'read_text', return_value=json.dumps({'sender': {'type': 'Bot'}})), \
             patch.object(f, 'pages') as pages, patch.object(f, 'collect') as collect, patch('builtins.print') as output:
            f.main()
            pages.assert_not_called()
            collect.assert_not_called()
            self.assertFalse(json.loads(output.call_args.args[0])['run'])

    def test_relevant_event_batches_then_collects_latest_snapshot(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issues', 'GITHUB_EVENT_PATH': 'event.json',
                                     'GITHUB_OUTPUT': '', 'SMOKE_TEST': 'false', 'HAS_KEY': 'true',
                                     'FEEDBACK_DEBOUNCE_SECONDS': '60'}), \
             patch.object(f.Path, 'read_text', return_value=json.dumps(self.issue())), \
             patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals', return_value=[]), \
             patch.object(f.time, 'sleep') as sleep, patch.object(f, 'collect', return_value=[{'key': 'latest'}]) as collect, \
             patch('builtins.print') as output:
            f.main()
            sleep.assert_called_once_with(60)
            collect.assert_called_once()
            self.assertTrue(json.loads(output.call_args.args[0])['run'])

    def test_smoke_test_runs_without_collecting(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_OUTPUT': '',
                                     'SMOKE_TEST': 'true', 'HAS_KEY': 'true'}), \
             patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals') as blocked, \
             patch.object(f, 'collect') as collect, patch('builtins.print') as output:
            f.main()
            collect.assert_not_called()
            blocked.assert_not_called()
            self.assertTrue(json.loads(output.call_args.args[0])['run'])


class WorkflowTests(unittest.TestCase):
    def test_allowed_files_exclude_learner_checks_and_starters(self):
        head = frontmatter()
        block = re.search(r'allowed-files:\n((?:\s+- .+\n)+)', head)[1]
        allowed = [line.strip()[2:] for line in block.splitlines()]
        self.assertEqual(allowed, ['verso/ToyJaxBook/Ch*.lean', 'verso/ToyJaxBook/Translations/Ch*.lean',
                                   'verso/ToyJaxBook/Glossary.lean', 'feedback/reviews/*.json'])
        self.assertFalse(any(p.startswith('pilot/') or p.startswith('.github/') for p in allowed))
        lock = (REPO_ROOT / '.github/workflows/reader-feedback.lock.yml').read_text()
        config = re.search(r'"allowed_files\\":\[(.*?)\]', lock)[1]
        self.assertNotIn('pilot', config)
        self.assertEqual(config.count('\\"') // 2, 4)

    def test_budget_limits_and_output(self):
        head = frontmatter()
        for text in ('model: sonnet', 'args: ["--max-budget-usd", "0.70"]', 'max-turns: 35', 'timeout-minutes: 20',
                     'max-ai-credits: 70', 'title-prefix: "[Reader feedback] "', 'labels: [reader proposal]',
                     'reviewers: [Maokami]', 'draft: false', 'base-branch: main', 'auto-close-issue: false',
                     'fallback-as-issue: false', 'max-patch-files: 8', 'max-patch-size: 256',
                     'ignore-if-missing: true', 'client-id: ${{ vars.TEXTBOOK_APP_CLIENT_ID }}',
                     'private-key: ${{ secrets.TEXTBOOK_APP_PRIVATE_KEY }}', 'roles: all',
                     "FEEDBACK_DEBOUNCE_SECONDS: '60'", 'run: python3 scripts/review_capacity.py reader-feedback',
                     'job-discriminator: ${{ github.run_id }}', 'model: haiku', 'ref: main'):
            self.assertIn(text, head)
        self.assertGreaterEqual(len(re.findall(r'- cron: "', head)), 2)
        self.assertNotIn('curriculum-v1.2', WORKFLOW)
        self.assertNotIn('discussion', head.lower())
        self.assertEqual(capacity.DAILY_AUTOMATIC_RUN_LIMITS['reader-feedback'], 1)

    def test_prompt_points_to_the_marker_section_and_translation_cli(self):
        guide = (REPO_ROOT / 'docs/feedback-maintenance.ko.md').read_text()
        section = guide.split('## PR 연결 표식', 1)[1].split('\n## ', 1)[0]
        example = re.search(r'```html\n(.*?)\n```', section, re.S)[1].splitlines()
        self.assertEqual(len(example), 3)
        key, number = 'a' * 64, '7'
        url = f'https://github.com/{f.REPO}/issues/{number}'
        filled = '\n'.join(example).replace('URL', url).replace('KEY', key).replace('NUMBER', number)
        self.assertEqual(f.body_keys(filled), [key, key])
        self.assertEqual(sorted(set(f.body_sources(filled))), [('issue', number)])
        self.assertIn('“PR 연결 표식”', WORKFLOW)
        self.assertIn('python3 verso/translation.py --chapter N', WORKFLOW)
        self.assertIn('python3 verso/translation.py --check N', WORKFLOW)
        source = (REPO_ROOT / 'verso/translation.py').read_text()
        self.assertIn("'--chapter'", source)
        self.assertIn("'--check'", source)

    def test_followup_records_the_required_status_from_an_isolated_build(self):
        text = (REPO_ROOT / '.github/workflows/reader-feedback-followup.yml').read_text()
        self.assertIn('permissions: {}', text)
        jobs = re.split(r'\n  (?=[a-z_]+:\n)', text.split('\njobs:\n', 1)[1])
        by_name = {job.split(':', 1)[0].strip(): job for job in jobs}
        book = by_name['book']
        self.assertIn('ref: ${{ matrix.sha }}', book)
        self.assertIn('persist-credentials: false', book)
        # The same script as book.yml's verification job, so the status covers the same checks.
        self.assertIn('run: sh tools/ci_verify.sh "$RUNNER_TEMP/site"', book)
        main = (REPO_ROOT / '.github/workflows/book.yml').read_text()
        self.assertIn('sh tools/ci_verify.sh site', main)
        script = (REPO_ROOT / 'tools/ci_verify.sh').read_text()
        for check in ('test_pages_workflow.mjs', 'sh tools/verify.sh', 'release_site.py build', 'lake build',
                      'test_release_browser.cjs', 'test_feedback_browser.cjs', 'test_stale_browser.cjs',
                      'release_site.py verify'):
            self.assertIn(check, script)
        self.assertNotIn('secrets.', book)
        self.assertEqual(re.search(r'permissions:\n((?:      .+\n)+)', book)[1], '      contents: read\n')
        self.assertIn("context='Textbook verification'", by_name['status'])
        self.assertIn('ref: main', by_name['plan'])
        self.assertNotIn('matrix.sha', by_name['plan'])
        # The dispatch moved into feedback_actions.resume_queue, which rechecks it on main code.
        self.assertIn('run: python3 scripts/feedback_actions.py --resume-queue', by_name['resume_queue'])
        self.assertIn('ref: main', by_name['resume_queue'])
        script = (REPO_ROOT / 'scripts/feedback_actions.py').read_text()
        self.assertIn("QUEUE = 'reader-feedback.lock.yml'", script)
        self.assertIn('actions/workflows/{QUEUE}/dispatches', script)
        # The serialized job writes a commit-status receipt on the PR head.
        self.assertIn('statuses: write', by_name['resume_queue'])
        self.assertNotIn('curriculum-v1.2', text)
        self.assertNotIn(APP_SLUG, text)


if __name__ == '__main__':
    unittest.main()


class SyntheticIntakeTests(unittest.TestCase):
    def test_synthetic_intake_issues_never_start_a_review(self):
        app = {'login': next(iter(f.READER_INTAKE_LOGINS)), 'type': 'Bot'}
        for title, expected in (('[Chapter 03] [Synthetic] intake check', False),
                                ('[Synthetic] intake check', False), ('[Chapter 03] Typo', True)):
            event = {'action': 'opened', 'sender': app,
                     'issue': {'title': title, 'state': 'open', 'user': app,
                               'labels': [{'name': f.FEEDBACK_LABEL}]}}
            with self.subTest(title=title):
                self.assertEqual(f.event_qualifies('issues', event), expected)
        self.assertTrue(f.synthetic({'title': '[Chapter 01] [Synthetic] x'}))
        self.assertFalse(f.synthetic({'title': 'Synthetic data question'}))

    def test_reader_questions_from_the_site_never_start_a_review(self):
        app = {'login': next(iter(f.READER_INTAKE_LOGINS)), 'type': 'Bot'}
        reader = {'login': 'reader', 'type': 'User'}
        body = '## 본문 위치\n\nx\n\n## 질문\n\nWhy?\n\nChapter: 03\nKind: {}\n<!-- marker -->'
        question_form = (
            'Chapter: 03\n\nKind: question\n\nPassage link and manuscript revision:\n\n'
            'What would you like to ask?\nWhy does rfl close transpose_twice?'
        )
        for kind, author, issue_body, expected in (
            ('question', app, body.format('question'), False),
            ('correction', app, body.format('correction'), True),
            ('question', reader, body.format('question'), False),
            ('question-template', reader, question_form, False),
            ('correction', reader, body.format('correction'), True),
        ):
            issue = {'title': '[Chapter 03] Why?', 'state': 'open', 'user': author, 'body': issue_body,
                     'labels': [{'name': f.FEEDBACK_LABEL}]}
            event = {'action': 'opened', 'sender': author, 'issue': issue}
            with self.subTest(kind=kind, author=author['login']):
                self.assertEqual(not f.automatic_exclusion(issue), expected)
                self.assertEqual(f.event_qualifies('issues', event), expected)
