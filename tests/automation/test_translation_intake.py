import base64
from copy import deepcopy
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
import automation_common  # noqa: E402
import translation_intake as intake  # noqa: E402

OWNER = {'login': intake.REPO.split('/')[0], 'type': 'User'}
BOT = {'login': 'github-actions[bot]', 'type': 'Bot'}
STAMPS = {2: ('2' * 64, 'a' * 64), 3: ('3' * 64, 'a' * 64)}
KOREAN = 'verso/ToyJaxBook/Translations/Ch{:02}.lean'
CLOSED_AT = '2026-12-07T04:33:09Z'


def encoded(text):
    return {'encoding': 'base64', 'size': len(text.encode()), 'content': base64.b64encode(text.encode()).decode()}


def header(stamps):
    return f'-- English SHA-256: {stamps[0]}\n-- Terminology SHA-256: {stamps[1]}\nimport VersoManual\n'


def proposal(number, chapter=2, *, user=BOT, closed=True, draft=True):
    return {'number': number, 'state': 'closed' if closed else 'open', 'title': f'[Korean translation] {chapter:02}장 한국어 번역',
            'closed_at': CLOSED_AT if closed else None, 'merged_at': None, 'draft': draft, 'labels': [],
            'html_url': f'https://github.com/{intake.REPO}/pull/{number}', 'body': '', 'user': user,
            'head': {'sha': f'{number:040d}', 'repo': {'full_name': intake.REPO}},
            'base': {'ref': 'main', 'sha': 'b' * 40}}


class IntakeFixture(unittest.TestCase):
    def setUp(self):
        self.texts = {n: intake.chapter_paths(n)[0].read_text() for n in (2, 3)}
        self.stamps = deepcopy(STAMPS)
        self.closed = []
        self.opened = []
        self.issues = []
        self.files = {}
        self.contents = {}
        self.events = {}
        self.calls = []
        self.fail_route = None
        self.pending = [2, 3]
        for name, kwargs in (('api', {'side_effect': self.api}), ('pages', {'side_effect': self.pages}),
                             ('queue', {'side_effect': lambda: list(self.pending)}),
                             ('stamps', {'side_effect': self.stamp})):
            patcher = patch.object(intake, name, **kwargs)
            patcher.start()
            self.addCleanup(patcher.stop)

    def stamp(self, source):
        return next(stamps for n, stamps in self.stamps.items() if self.texts[n] == source)

    def key(self, n):
        return intake.digest(':'.join(self.stamps[n]))

    def add_closed(self, number, chapter=2, *, stamps=None, closer=OWNER, **kwargs):
        pr = proposal(number, chapter, **kwargs)
        self.closed.append(pr)
        self.files[number] = [{'filename': KOREAN.format(chapter), 'status': 'modified'}]
        self.contents[f'contents/{KOREAN.format(chapter)}?ref={pr["head"]["sha"]}'] = header(stamps or self.stamps[chapter])
        self.events[number] = [{'event': 'closed', 'created_at': CLOSED_AT, 'actor': closer}]
        return pr

    def add_open(self, number, chapter=2, *, stamps=None, extra_files=(), **kwargs):
        pr = proposal(number, chapter, closed=False, **kwargs)
        self.opened.append(pr)
        self.files[number] = [{'filename': KOREAN.format(chapter), 'status': 'modified'}, *extra_files]
        self.contents[f'contents/{KOREAN.format(chapter)}?ref={pr["head"]["sha"]}'] = header(stamps or self.stamps[chapter])
        return pr

    def pages(self, path):
        route = path.removeprefix(f'repos/{intake.REPO}/')
        if route.startswith('pulls?state=open'):
            return self.opened
        if route.startswith('issues?state=open'):
            return self.issues
        return self.api(path)

    def api(self, path, payload=None, *, method=None, timeout=None):
        self.assertIsNone(payload, 'the intake never writes')
        self.assertIsNone(method)
        route = path.removeprefix(f'repos/{intake.REPO}/')
        self.calls.append(route)
        if self.fail_route and route.startswith(self.fail_route):
            raise subprocess.CalledProcessError(1, ['gh', 'api', path])
        if route.startswith('pulls?state=closed'):
            query = parse_qs(urlsplit(route).query)
            self.assertEqual(query['base'], ['main'])
            size, page = int(query['per_page'][0]), int(query['page'][0])
            return self.closed[(page - 1) * size:page * size]
        if route in self.contents:
            return encoded(self.contents[route])
        match = re.fullmatch(r'issues/(\d+)/events\?per_page=100', route)
        if match:
            return self.events[int(match[1])]
        match = re.fullmatch(r'pulls/(\d+)/files(?:\?per_page=100)?', route)
        if match:
            return self.files[int(match[1])]
        self.fail(f'unexpected API route: {route}')


class QueueTests(IntakeFixture):
    def test_first_pending_chapter_is_selected(self):
        self.assertEqual(intake.select(), ((2, self.key(2)), 'Selected chapter 02.'))
        self.pending = []
        self.calls.clear()
        self.assertEqual(intake.select(), (None, 'All chapters are up to date.'))
        self.assertEqual(self.calls, [])

    def test_owner_closed_proposal_skips_that_revision_only(self):
        self.add_closed(75)
        self.assertEqual(intake.select()[0], (3, self.key(3)))
        # A changed English or terminology fingerprint makes a new revision.
        for stamps in (('9' * 64, 'a' * 64), ('2' * 64, 'f' * 64)):
            with self.subTest(stamps=stamps):
                self.stamps[2] = stamps
                self.assertEqual(intake.select()[0], (2, self.key(2)))

    def test_retry_label_releases_the_revision(self):
        pr = self.add_closed(75)
        pr['labels'] = [{'name': automation_common.TRANSLATION_RETRY_LABEL}]
        self.assertEqual(intake.select()[0][0], 2)
        self.assertNotIn('issues/75/events?per_page=100', self.calls)
        pr['labels'].clear()
        self.assertEqual(intake.select()[0][0], 3)

    def test_only_an_owner_close_of_an_unmerged_bot_proposal_is_a_decision(self):
        cases = (
            {'closer': BOT}, {'closer': {'login': 'another-reviewer', 'type': 'User'}}, {'closer': None},
            {'user': {'login': 'Maokami', 'type': 'User'}},
        )
        for kwargs in cases:
            with self.subTest(kwargs=kwargs):
                self.closed.clear()
                self.add_closed(75, **kwargs)
                self.assertEqual(intake.select()[0][0], 2)
        self.closed.clear()
        self.add_closed(75)['merged_at'] = CLOSED_AT
        self.assertEqual(intake.select()[0][0], 2)
        self.closed.clear()
        self.add_closed(76, user={'login': f'{automation_common.APP_SLUG}[bot]', 'type': 'Bot'})
        self.assertEqual(intake.select()[0][0], 3, 'the textbook App is trusted like github-actions')

    def test_current_close_must_match_the_listed_timestamp_across_reopen(self):
        self.add_closed(75)
        bot_close = {'event': 'closed', 'created_at': '2026-12-07T04:31:00Z', 'actor': BOT}
        reopened = {'event': 'reopened', 'created_at': '2026-12-07T04:32:00Z', 'actor': OWNER}
        self.events[75][:0] = [bot_close, reopened]
        self.assertEqual(intake.select()[0][0], 3)
        self.closed[0]['closed_at'] = bot_close['created_at']
        self.assertEqual(intake.select()[0][0], 2)

    def test_missing_or_foreign_header_is_not_a_decision(self):
        self.add_closed(75, stamps=('9' * 64, 'a' * 64))
        self.assertEqual(intake.select()[0][0], 2)
        self.contents[f'contents/{KOREAN.format(2)}?ref={self.closed[0]["head"]["sha"]}'] = 'import VersoManual\n'
        self.assertEqual(intake.select()[0][0], 2)

    def test_lookup_failures_hold_translation_proposals(self):
        # The owner may have closed this very revision; an unknown history must not
        # pay for proposing it again (review of PR #10).
        self.add_closed(75)
        for route in ('pulls?state=closed', 'issues/75/events', 'pulls/75/files', 'contents/'):
            with self.subTest(route=route):
                self.fail_route = route
                self.assertIsNone(intake.select()[0])
        self.fail_route = None
        self.assertEqual(intake.select()[0][0], 3)

    def test_page_limit_is_reported_and_verified_decisions_are_kept(self):
        for number in range(1000, 2000):
            self.closed.append(proposal(number, user={'login': 'reader', 'type': 'User'}))
        self.add_closed(75)
        with TemporaryDirectory() as directory:
            summary = Path(directory) / 'summary'
            with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary)):
                self.assertIsNone(intake.select()[0])
            self.assertIn('page limit', summary.read_text())
            self.assertIn('held', summary.read_text())
        self.assertEqual(len([c for c in self.calls if c.startswith('pulls?state=closed')]), intake.MAX_CLOSED_PR_PAGES)

    def test_proposal_that_changed_glossary_is_judged_at_its_base_terminology(self):
        pr = self.add_closed(75)
        self.files[75].append({'filename': 'verso/ToyJaxBook/Glossary.lean', 'status': 'modified'})
        glossary = (':::table +header\n*\n  * English\n  * Korean\n  * Meaning\n  * First use\n'
                    '*\n  * matrix\n  * 행렬\n  * A table of integers.\n  * Chapter 1\n:::\n')
        base = pr['base']['sha']
        self.contents[f'contents/verso/ToyJaxBook/Glossary.lean?ref={base}'] = glossary
        self.contents[f'contents/verso/term-evidence.json?ref={base}'] = '{}'
        english = self.texts[2]
        at_base = intake.stamps_with_terminology(2, english, lambda path: self.contents[
            f'contents/{path}?ref={base}'].encode())
        self.assertEqual(at_base[0], intake.digest(english))
        # The proposal's header carries its own (new) vocabulary fingerprint.
        self.contents[f'contents/{KOREAN.format(2)}?ref={pr["head"]["sha"]}'] = header((at_base[0], '1' * 64))
        self.stamps[2] = at_base
        self.assertEqual(intake.select()[0][0], 3)
        self.stamps[2] = (at_base[0], '0' * 64)  # The owner changed the glossary since then.
        self.assertEqual(intake.select()[0][0], 2)
        del pr['base']['sha']
        self.stamps[2] = at_base
        self.assertIsNone(intake.select()[0], 'an unreadable decision holds proposals until it can be read')


class OpenProposalTests(IntakeFixture):
    def test_open_bot_draft_holds_the_queue_without_being_replaced(self):
        self.add_open(80, stamps=('0' * 64, 'a' * 64))
        result, message = intake.select()
        self.assertIsNone(result)
        self.assertIn('hold=stale-draft state=stale', message)
        self.assertIn('원문 변경 · 번역 갱신 대기', intake.HOLDS['stale-draft'])
        self.assertFalse(any('comments' in call for call in self.calls))

    def test_hold_reasons(self):
        cases = (
            ({}, 'under-review', 'current'),
            ({'user': {'login': 'Maokami', 'type': 'User'}}, 'human-author', 'current'),
            ({'extra_files': [{'filename': KOREAN.format(3), 'status': 'modified'}]}, 'multiple-chapters', 'unknown'),
            ({'extra_files': [{'filename': 'verso/ToyJaxBook/Glossary.lean', 'status': 'modified'}]}, 'unknown', 'unknown'),
        )
        for kwargs, hold, state in cases:
            with self.subTest(kwargs=kwargs):
                self.opened.clear()
                self.add_open(81, **kwargs)
                fact, = intake.open_proposals(self.opened)
                self.assertEqual((fact['hold'], fact['state']), (hold, state))

    def test_unrelated_open_pr_does_not_hold(self):
        pr = self.add_open(82)
        self.files[82] = [{'filename': 'README.md', 'status': 'modified'}]
        self.assertEqual(intake.open_proposals([pr], read_files=lambda pr: []), [])
        self.assertEqual(intake.select()[0][0], 2)

    def test_fallback_issue_blocks_until_closed(self):
        self.issues.append({'number': 9, 'html_url': 'issue-9', 'user': BOT,
                            'body': 'Could not create PR\n' + intake.FALLBACK_MARKER})
        self.assertEqual(intake.select(), (None, 'Agent reported a blocker: issue-9'))
        self.issues[0]['user'] = {'login': 'reader', 'type': 'User'}
        self.assertEqual(intake.select()[0][0], 2)

    def test_main_writes_selection_or_hold_outputs(self):
        for hold in (False, True):
            with self.subTest(hold=hold), TemporaryDirectory() as directory:
                self.opened.clear()
                if hold:
                    self.add_open(83, stamps=('0' * 64, 'a' * 64))
                output, summary = Path(directory) / 'output', Path(directory) / 'summary'
                with patch.dict(os.environ, GITHUB_OUTPUT=str(output), GITHUB_STEP_SUMMARY=str(summary)), \
                        patch('sys.stdout'):
                    intake.main()
                values = dict(line.split('=', 1) for line in output.read_text().splitlines())
                self.assertEqual(values['queue'], '02 03')
                if hold:
                    self.assertEqual((values['blocked_by'], values['hold']), ('83', 'stale-draft'))
                    self.assertNotIn('chapter', values)
                else:
                    self.assertEqual((values['chapter'], values['key']), ('02', self.key(2)))


class WorkflowTests(unittest.TestCase):
    text = (REPO_ROOT / '.github/workflows/korean-translation.md').read_text()

    def frontmatter(self):
        return self.text.split('\n---\n', 1)[0]

    def test_bots_match_the_trusted_app_slug(self):
        bots = re.search(r'^  bots: \[(.*)\]$', self.frontmatter(), re.M)[1]
        self.assertEqual([b.strip(' "') for b in bots.split(',')],
                         ['github-actions[bot]', f'{automation_common.APP_SLUG}[bot]'])

    def test_limits_outputs_and_allowed_files(self):
        head = self.frontmatter()
        for text in ('model: sonnet', 'args: ["--max-budget-usd", "2.00"]', 'max-turns: 45', 'max-ai-credits: 100',
                     'timeout-minutes: 30', 'draft: true', 'max: 1', 'title-prefix: "[Korean translation] "',
                     'base-branch: main', 'fallback-as-issue: false', 'ignore-if-missing: true',
                     'max-patch-files: 3', 'max-patch-size: 128', 'job-discriminator: ${{ github.run_id }}',
                     'run: python3 scripts/review_capacity.py korean-translation',
                     'run: python3 scripts/translation_intake.py', 'ref: main'):
            self.assertIn(text, head)
        allowed = re.search(r'allowed-files:\n((?:      - .+\n)+)', head)[1].split()
        self.assertEqual([p for p in allowed if p != '-'], [
            'verso/ToyJaxBook/Translations/Ch*.lean', 'verso/term-evidence.json', 'verso/ToyJaxBook/Glossary.lean'])
        self.assertEqual(intake.TERM_FILES, ('verso/ToyJaxBook/Glossary.lean', 'verso/term-evidence.json'))
        self.assertGreaterEqual(len(re.findall(r'- cron: ', head)), 2)
        self.assertNotIn('<!--', self.text)
        self.assertIn('python3 verso/translation.py --check NN', self.text)
        self.assertIn('import ToyJaxBook.Translations.ChMM', self.text)
