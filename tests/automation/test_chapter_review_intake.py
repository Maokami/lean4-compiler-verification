import json
import os
import re
import shutil
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timezone
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
import chapter_review_intake as intake  # noqa: E402

NOW = datetime(2026, 12, 7, 2, 37, tzinfo=timezone.utc)
WORKFLOW = (REPO_ROOT / '.github/workflows/chapter-review.md').read_text()
GLOSSARY = '''#doc (Manual) "Glossary" =>

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * fixture term (first use)
  * 고정 용어
  * Introduced in chapter 1.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * zzquux machine
  * 쿡스 기계
  * Introduced in chapter 5.
  * Chapter 5 · [§5.1](chapter-05/index.html#ch05-s1)
:::
'''


def artifact(run_id, expired=False):
    return {'expired': expired, 'workflow_run': {'id': run_id}}


class Fixture(unittest.TestCase):
    """A copy of the chapter inputs so that tests can edit them."""

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for path in ('verso/ToyJaxBook', 'pilot/exercises', 'pilot/checks'):
            shutil.copytree(REPO_ROOT / path, self.root / path)
        for path in intake.GUIDANCE_FILES:
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(REPO_ROOT / path, self.root / path)
        (self.root / 'verso/ToyJaxBook/Glossary.lean').write_text(GLOSSARY)
        root = patch.object(intake, 'ROOT', self.root)
        root.start()
        self.addCleanup(root.stop)

    def edit(self, path, old, new):
        """Replace OLD once, or append NEW when OLD is None (manuscripts change often)."""
        file = self.root / path
        text = file.read_text()
        if old is None:
            file.write_text(text + new)
            return
        self.assertIn(old, text)
        file.write_text(text.replace(old, new, 1))


class InputKeyTests(Fixture):
    def test_key_covers_every_input_of_the_chapter_only(self):
        baseline = {c: intake.input_key(c) for c in ('01', '02')}
        changes = (
            ('verso/ToyJaxBook/Ch01.lean', None, '\nA new paragraph.\n'),
            ('verso/ToyJaxBook/Translations/Ch01.lean', None, '\n새 문단.\n'),
            ('pilot/exercises/01/C01-CALC.lean', None, '\n-- note\n'),
            ('pilot/checks/01/C01-GOAL.lean', None, '\n#print axioms transpose_three\n'),
            ('verso/chapter-review.ko.md', '# 장 검토 지침', '# 장 검토 지침 v2'),
            ('.github/workflows/chapter-review.md', 'Rules:', 'Rules (v2):'),
            ('verso/ToyJaxBook/Glossary.lean', '고정 용어', '고정된 용어'),
        )
        for path, old, new in changes:
            with self.subTest(path=path):
                original = (self.root / path).read_text()
                self.edit(path, old, new)
                self.assertNotEqual(intake.input_key('01'), baseline['01'])
                shared = path.startswith(('verso/chapter-review', '.github/'))
                self.assertEqual(intake.input_key('02') != baseline['02'], shared)
                (self.root / path).write_text(original)
        self.assertEqual(intake.input_key('01'), baseline['01'])

    def test_glossary_rows_follow_first_use_or_term_use(self):
        rows = intake.glossary_rows('01')
        self.assertEqual([row[0] for row in rows], ['fixture term (first use)'])
        self.edit('verso/ToyJaxBook/Ch01.lean', None, '\nTwo zzquux machines aside.\n')
        self.assertEqual([row[0] for row in intake.glossary_rows('01')], ['fixture term (first use)', 'zzquux machine'])
        (self.root / 'verso/ToyJaxBook/Glossary.lean').unlink()
        self.assertEqual(intake.glossary_rows('01'), [])

    def test_missing_translation_is_part_of_the_key(self):
        key = intake.input_key('01')
        (self.root / 'verso/ToyJaxBook/Translations/Ch01.lean').unlink()
        self.assertNotEqual(intake.input_key('01'), key)
        self.assertNotIn('verso/ToyJaxBook/Translations/Ch01.lean',
                         [p for p in intake.chapter_files('01') if intake.read_text(p) is not None])


class InputCoverageTests(Fixture):
    def test_learner_modules_and_the_checker_are_part_of_the_input(self):
        (self.root / 'pilot/Chapter03').mkdir(parents=True, exist_ok=True)
        core = self.root / 'pilot/Chapter03/Core.lean'
        core.write_text('def a := 1\n')
        checker = self.root / 'pilot/check_exercise.py'
        checker.write_text('# v1\n')
        before = intake.input_key('03')
        core.write_text('def a := 2\n')
        self.assertNotEqual(intake.input_key('03'), before)
        middle = intake.input_key('03')
        checker.write_text('# v2\n')
        self.assertNotEqual(intake.input_key('03'), middle)
        self.assertIn('pilot/check_exercise.py', intake.chapter_files('03'))


class DependencyTests(Fixture):
    def test_an_imported_learner_module_changes_the_dependent_chapters(self):
        # Review: editing Chapter03/Core.lean changed chapter 3's key but not chapter 4's.
        for chapter, text in (('03', 'def a := 1\n'), ('04', 'import Chapter03.Core\ndef b := 2\n')):
            (self.root / f'pilot/Chapter{chapter}').mkdir(parents=True, exist_ok=True)
            (self.root / f'pilot/Chapter{chapter}/Core.lean').write_text(text)
        before = {c: intake.input_key(c) for c in ('02', '03', '04')}
        (self.root / 'pilot/Chapter03/Core.lean').write_text('def a := 3\n')
        after = {c: intake.input_key(c) for c in ('02', '03', '04')}
        self.assertEqual([c for c in before if before[c] != after[c]], ['03', '04'])

    def test_push_targets_follow_imports_and_the_shared_checker(self):
        for chapter, text in (('04', 'def a := 1\n'), ('05', 'import Chapter04.Core\n')):
            (self.root / f'pilot/Chapter{chapter}').mkdir(parents=True, exist_ok=True)
            (self.root / f'pilot/Chapter{chapter}/Core.lean').write_text(text)
        changed = lambda *paths: intake.changed_chapters({'commits': [{'modified': list(paths)}]})
        self.assertEqual(changed('pilot/Chapter04/Core.lean'), ['04', '05'])
        self.assertEqual(changed('pilot/check_exercise.py'), list(intake.CHAPTERS))
        source = (REPO_ROOT / '.github/workflows/chapter-review.md').read_text()
        for path in ('pilot/Chapter*.lean', 'pilot/Chapter*/**', 'pilot/check_exercise.py'):
            self.assertIn(f'- {path}', source)


class SelectionTests(Fixture):
    def test_rotation_is_offset_from_the_local_lane_and_stable_within_a_week(self):
        local = intake.CHAPTERS[intake.rotation_week(NOW) % len(intake.CHAPTERS)]
        order = intake.rotation_order(NOW)
        self.assertNotEqual(order[0], local)
        self.assertEqual(sorted(order), list(intake.CHAPTERS))
        for day in range(6, 13):  # Sunday 6 Dec to Saturday 12 Dec
            self.assertEqual(intake.rotation_order(datetime(2026, 12, day, 23, tzinfo=timezone.utc)), order)
        self.assertNotEqual(intake.rotation_order(datetime(2026, 12, 13, tzinfo=timezone.utc)), order)

    def test_select_skips_missing_manuscripts_and_reviewed_inputs(self):
        (self.root / 'verso/ToyJaxBook/Ch03.lean').unlink(missing_ok=True)
        reviewed = {intake.input_key('01')}
        read = self.reader(lambda key: key in reviewed)
        chapter, key, skipped = intake.select(['03', '01', '02'], [], read=read)
        self.assertEqual(chapter, '02')
        self.assertEqual(key, intake.input_key('02'))
        self.assertEqual([c for c, _ in skipped], ['03', '01'])
        self.assertIn('no manuscript', skipped[0][1])
        chapter, _, _ = intake.select(['03', '01', '02'], [], read=read, force=True)
        self.assertEqual(chapter, '01')
        reviewed.add(intake.input_key('02'))
        self.assertEqual(intake.select(['01', '02'], [], read=read)[0], None)

    def test_later_slots_of_a_reviewed_week_stop_instead_of_moving_on(self):
        # Review of 7 Dec: the three slots used to select 04, then 05, then 06.
        reviewed = set()
        read = self.reader(lambda key: key in reviewed)
        picked = []
        for slot in range(3):
            order, _ = intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': 'auto'}, NOW)
            chapter, key, _ = intake.select(order, [], read=read)
            picked.append(chapter)
            if key:
                reviewed.add(key)
        self.assertEqual(picked, [intake.rotation_order(NOW)[0], None, None])

    def reader(self, done):
        def read(path):
            if '/artifacts?name=' in path:
                key = re.search(r'name=chapter-review-input-([a-f0-9]{64})', path)[1]
                return {'artifacts': [artifact(7)] if done(key) else []}
            if path.endswith('/runs/7'):
                return {'conclusion': 'success'}
            if '/runs/7/jobs' in path:
                return {'jobs': [{'name': 'agent', 'conclusion': 'success'}]}
            self.fail(path)
        return read

    def test_reviewed_requires_a_completed_agent_or_an_issue_link(self):
        key = 'a' * 64
        runs = {1: ('success', 'success'), 2: ('failure', 'success'), 3: ('success', 'skipped'), 4: ('success', 'success')}

        def read(path):
            run_id = int(re.search(r'/runs/(\d+)', path)[1]) if '/runs/' in path else None
            if '/artifacts?' in path:
                return {'artifacts': self.artifacts}
            if path.endswith('/jobs?per_page=100'):
                return {'jobs': [{'name': 'agent', 'conclusion': runs[run_id][1]}]}
            return {'conclusion': runs[run_id][0]}

        for artifacts, expected in (([artifact(1)], True), ([artifact(2)], False), ([artifact(3)], False),
                                    ([artifact(1, expired=True)], False), ([artifact(4)], False)):
            with self.subTest(artifacts=artifacts):
                self.artifacts = artifacts
                self.assertEqual(intake.reviewed(key, [], read=read, current_run=4), expected)
        self.artifacts = []
        link = f'[검토 기록](https://github.com/x/y/actions/runs/9#chapter-review-{key})'
        self.assertTrue(intake.reviewed(key, [{'body': link}], read=read))
        self.assertFalse(intake.reviewed(key, [{'body': f'<!-- chapter-review-{key} -->'}], read=read))

    def test_push_reviews_only_changed_chapters(self):
        event = {'commits': [{'added': ['pilot/exercises/02/C02-NEW.lean'],
                              'modified': ['verso/ToyJaxBook/Translations/Ch01.lean', 'README.md',
                                           'verso/ToyJaxBook/Glossary.lean', 'pilot/Chapter03/Core.lean'],
                              'removed': []}]}
        # A learner module of chapter 3 is part of chapter 3's input.
        self.assertEqual(intake.changed_chapters(event, read=self.fail), ['01', '02', '03'])
        compare = {'files': [{'filename': 'pilot/checks/04/C04-LITERAL.lean'}]}
        self.assertEqual(intake.changed_chapters({'commits': [], 'before': 'a' * 40, 'after': 'b' * 40},
                                                 read=lambda path: compare), ['04'])
        self.assertEqual(intake.changed_chapters({'commits': [], 'before': '0' * 40, 'after': 'b' * 40},
                                                 read=self.fail), [])
        order, mode = intake.candidates('push', event, {}, NOW, read=self.fail)
        self.assertEqual((order, mode), (['01', '02', '03'], 'push'))

    def test_dispatch_and_schedule_candidates(self):
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '0'}, NOW), (['00'], 'explicit'))
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '00'}, NOW), (['00'], 'explicit'))
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '05'}, NOW), (['05'], 'explicit'))
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '8'}, NOW), (['08'], 'explicit'))
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': 'auto'}, NOW),
                         (intake.rotation_order(NOW)[:1], 'rotation'))
        # A delayed or re-run scheduled run keeps its original creation week.
        created = {'created_at': '2026-12-01T02:37:00Z'}
        order, mode = intake.candidates('schedule', {}, {'GITHUB_RUN_ID': '5'}, NOW, read=lambda path: created)
        self.assertEqual((order, mode), (intake.rotation_order(datetime(2026, 12, 1, tzinfo=timezone.utc))[:1], 'rotation'))
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '9'}, NOW), (['09'], 'explicit'))
        self.assertEqual(intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '10'}, NOW), (['10'], 'explicit'))
        with self.assertRaises(ValueError):
            intake.candidates('workflow_dispatch', {}, {'CHAPTER_INPUT': '11'}, NOW)

    def test_only_default_branch_events_are_eligible(self):
        self.assertTrue(intake.eligible_event('schedule', {}))
        self.assertTrue(intake.eligible_event('push', {'GITHUB_REF': 'refs/heads/main'}))
        self.assertFalse(intake.eligible_event('workflow_dispatch', {'GITHUB_REF': 'refs/heads/feature'}))
        self.assertFalse(intake.eligible_event('issues', {}))


class FindingTests(Fixture):
    def test_fingerprints_are_deterministic_and_suppress_open_and_not_planned(self):
        key = intake.finding_key('01', 'C01-CALC', 'commands')
        self.assertEqual(key, intake.finding_key('01', 'C01-CALC', 'commands'))
        self.assertRegex(key, r'^[a-f0-9]{32}$')
        self.assertEqual(len({intake.finding_key('01', a, c) for a in intake.anchors('01')
                              for c in intake.CATEGORIES}), len(intake.anchors('01')) * len(intake.CATEGORIES))
        body = f'### F1 · 복사 경로가 다름 (확신도: 높음)\n- 지문: [F1](https://x/runs/1#finding-{key})\n'
        issues = [
            {'state': 'open', 'body': body, 'html_url': 'open'},
            {'state': 'closed', 'state_reason': 'not_planned', 'html_url': 'rejected',
             'body': body.replace(key, intake.finding_key('01', 'C01-GOAL', 'goals'))},
            {'state': 'closed', 'state_reason': 'completed', 'html_url': 'fixed',
             'body': body.replace(key, intake.finding_key('01', 'C01-PROBE', 'goals'))},
            {'state': 'open', 'html_url': 'comment', 'body': '<!-- #finding-' + 'f' * 32 + ' -->'},
        ]
        suppressed = intake.suppressed_findings(issues)
        self.assertEqual(suppressed[key], {'key': key, 'issue': 'open', 'state': 'open', 'summary': '복사 경로가 다름 (확신도: 높음)'})
        self.assertIn(intake.finding_key('01', 'C01-GOAL', 'goals'), suppressed)
        self.assertNotIn(intake.finding_key('01', 'C01-PROBE', 'goals'), suppressed)
        table = intake.finding_table('01', suppressed)
        self.assertNotIn('commands', table['C01-CALC'])
        self.assertNotIn('goals', table['C01-GOAL'])
        self.assertIn('goals', table['C01-PROBE'])
        self.assertEqual(list(table)[0], 'ch01')
        self.assertIn('sol-C01-CALC', table)


class MainTests(Fixture):
    def run_main(self, env, read, issues=()):
        with TemporaryDirectory() as tmp:
            output, summary = Path(tmp, 'output'), Path(tmp, 'summary')
            env = {'GITHUB_OUTPUT': str(output), 'GITHUB_STEP_SUMMARY': str(summary), 'RUNNER_TEMP': tmp,
                   'GITHUB_REF': 'refs/heads/main', 'GITHUB_RUN_ID': '42'} | env
            with patch.dict(os.environ, env, clear=True), patch.object(intake, 'api', side_effect=read), \
                    patch.object(intake, 'pages', return_value=list(issues)), \
                    patch.object(intake.subprocess, 'check_output', return_value='c' * 40 + '\n'), \
                    redirect_stdout(StringIO()):
                intake.main()
            values = dict(line.split('=', 1) for line in output.read_text().splitlines())
            record = Path(tmp, 'chapter-review-input.json')
            return values, json.loads(record.read_text()) if record.exists() else None, summary.read_text()

    def test_dispatch_writes_single_line_outputs_and_the_retained_record(self):
        values, record, summary = self.run_main(
            {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'CHAPTER_INPUT': '01', 'HAS_KEY': 'true'},
            lambda path: {'artifacts': []})
        self.assertEqual(values['run'], 'true')
        self.assertEqual((values['chapter'], values['key'], values['mode']), ('01', intake.input_key('01'), 'explicit'))
        self.assertEqual(values['sha'], 'c' * 40)
        self.assertIn('verso/chapter-review.ko.md', json.loads(values['guidance']))
        self.assertEqual(json.loads(values['files'])[:2], ['verso/ToyJaxBook/Ch01.lean',
                                                           'verso/ToyJaxBook/Translations/Ch01.lean'])
        self.assertIn('C01-CALC', json.loads(values['findings']))
        self.assertEqual(record, {'chapter': '01', 'key': values['key'], 'mode': 'explicit', 'sha': 'c' * 40,
                                  'files': json.loads(values['files'])})
        self.assertIn('Selected Ch01', summary)

    def test_reviewed_input_skips_without_a_record(self):
        key = intake.input_key('01')
        issue = {'state': 'closed', 'state_reason': 'completed', 'html_url': 'u',
                 'body': f'[검토 기록](https://x/actions/runs/3#chapter-review-{key})'}
        values, record, summary = self.run_main(
            {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'CHAPTER_INPUT': '01', 'HAS_KEY': 'true'},
            lambda path: {'artifacts': []}, [issue])
        self.assertEqual(values['run'], 'false')
        self.assertIsNone(record)
        self.assertIn('already reviewed', summary)
        values, _, _ = self.run_main(
            {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'CHAPTER_INPUT': '01', 'FORCE': 'true', 'HAS_KEY': 'true'},
            lambda path: {'artifacts': []}, [issue])
        self.assertEqual(values['run'], 'true')

    def test_missing_key_with_ready_input_fails_closed(self):
        with self.assertRaisesRegex(RuntimeError, 'ANTHROPIC_API_KEY'):
            self.run_main({'GITHUB_EVENT_NAME': 'workflow_dispatch', 'CHAPTER_INPUT': '01', 'HAS_KEY': 'false'},
                          lambda path: {'artifacts': []})

    def test_feature_branch_dispatch_is_ignored(self):
        values, record, _ = self.run_main({'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_REF': 'refs/heads/x'},
                                          self.fail)
        self.assertEqual((values['run'], record), ('false', None))


class WorkflowTests(unittest.TestCase):
    def frontmatter(self):
        return WORKFLOW.split('\n---\n', 1)[0]

    def test_budget_tools_and_output_limits(self):
        head = self.frontmatter()
        for text in ('model: sonnet', 'args: ["--max-budget-usd", "0.50"]', 'max-turns: 24',
                     'timeout-minutes: 20', 'max-ai-credits: 50', 'bash: false', 'edit: false',
                     'title-prefix: "[Chapter review] "', 'labels: [chapter review]', 'max: 1',
                     'run: python3 scripts/review_capacity.py chapter-review',
                     "if: needs.pre_activation.outputs.eligible == 'true'"):
            self.assertIn(text, head)
        self.assertNotIn('create-pull-request', head)
        self.assertNotIn('add-comment', head)
        self.assertNotIn('<!--', WORKFLOW)
        self.assertIn('#chapter-review-${{ needs.pre_activation.outputs.key }}', WORKFLOW)
        # The artifact name is the key the intake looks up.
        self.assertIn('name: ' + intake.ARTIFACT_PREFIX + '${{ steps.intake.outputs.key }}', head)

    def test_schedule_slots_share_the_rotation_week_and_push_paths_match_the_intake(self):
        slots = re.findall(r'- cron: "(\d+) (\d+) \* \* (\d)"', self.frontmatter())
        self.assertGreaterEqual(len(slots), 3)
        self.assertTrue(all(1 <= int(day) <= 2 for _, _, day in slots), 'Monday or Tuesday, before the deadline week ends')
        paths = re.search(r'paths:\n((?:      - .+\n)+)', self.frontmatter())[1].split()
        paths = [p for p in paths if p != '-']
        samples = {'verso/ToyJaxBook/Ch*.lean': 'verso/ToyJaxBook/Ch03.lean',
                   'verso/ToyJaxBook/Translations/Ch*.lean': 'verso/ToyJaxBook/Translations/Ch03.lean',
                   'pilot/exercises/**': 'pilot/exercises/03/C03-WRAP.lean',
                   'pilot/checks/**': 'pilot/checks/03/C03-WRAP.lean',
                   'pilot/Chapter*.lean': 'pilot/Chapter03.lean',
                   'pilot/Chapter*/**': 'pilot/Chapter03/Core.lean',
                   'pilot/check_exercise.py': 'pilot/check_exercise.py'}
        self.assertEqual(set(paths), set(samples))
        for sample in samples.values():
            self.assertTrue(intake.CHANGED_PATH.match(sample) or intake.LEARNER_MODULE.match(sample)
                            or sample == intake.SHARED_CHECKER, sample)

    def test_guidance_defines_every_category_and_the_fingerprint_link(self):
        guide = (REPO_ROOT / 'verso/chapter-review.ko.md').read_text()
        for category in intake.CATEGORIES:
            self.assertIn(f'`{category}`', guide)
        self.assertIn('#finding-<', guide)
        self.assertIn('#chapter-review-<', guide)
        self.assertRegex(guide, r'### F1 · ')

    def test_local_queue_uses_reads_only(self):
        calls = []

        def run(cmd, **kwargs):
            calls.append(cmd)
            return subprocess.CompletedProcess(cmd, 0, stdout='[]' if 'issues' in cmd[2] else '{"artifacts": []}')

        with patch.object(intake.subprocess, 'run', side_effect=run), \
                patch('automation_common.subprocess.run', side_effect=run), redirect_stdout(StringIO()) as out:
            intake.queue()
        self.assertTrue(calls)
        self.assertTrue(all(cmd[:2] == ['gh', 'api'] and '--method' not in cmd for cmd in calls))
        self.assertEqual(len(json.loads(out.getvalue())['chapters']), len(intake.CHAPTERS))
