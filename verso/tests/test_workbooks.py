"""Unit tests for the workbook descriptors: revisions follow the learner modules, checks recompute them."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_site  # noqa: E402
import workbooks  # noqa: E402

SETTINGS = {'editor': check_site.WORKBOOK_EDITOR, 'project': check_site.EXPECTED_PROJECT}


def copy_pilot(target, chapters):
    target.mkdir(parents=True)
    shutil.copy(workbooks.PILOT / 'lean-toolchain', target)
    for k in range(chapters + 1):
        shutil.copy(workbooks.PILOT / f'Chapter{k:02}.lean', target)
        shutil.copytree(workbooks.PILOT / f'Chapter{k:02}', target / f'Chapter{k:02}')
    shutil.copytree(workbooks.PILOT / 'exercises' / f'{chapters:02}', target / 'exercises' / f'{chapters:02}')


class RevisionTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.pilot = Path(self.temp.name) / 'pilot'
        copy_pilot(self.pilot, 2)

    def tearDown(self):
        self.temp.cleanup()

    def test_core_change_starts_a_new_revision_for_its_chapter_and_later(self):
        source = 'import Chapter02\n'
        before = [workbooks.revision(n, source, self.pilot) for n in range(3)]
        core = self.pilot / 'Chapter01' / 'Core.lean'
        core.write_text(core.read_text() + '\n-- renamed a declaration\n')
        after = [workbooks.revision(n, source, self.pilot) for n in range(3)]
        self.assertEqual(before[0], after[0])
        self.assertNotEqual(before[1], after[1])
        self.assertNotEqual(before[2], after[2])

    def test_starter_and_toolchain_start_a_new_revision(self):
        base = workbooks.revision(1, 'import Chapter01\n', self.pilot)
        self.assertNotEqual(base, workbooks.revision(1, 'import Chapter01\n-- edited\n', self.pilot))
        (self.pilot / 'lean-toolchain').write_text('leanprover/lean4:v4.37.0\n')
        self.assertNotEqual(base, workbooks.revision(1, 'import Chapter01\n', self.pilot))

    def test_fallback_project_follows_the_toolchain(self):
        self.assertEqual(workbooks.fallback_project('leanprover/lean4:v4.36.0'), 'lean-v4.36.0')
        with self.assertRaises(ValueError):
            workbooks.fallback_project('leanprover/lean4:nightly-2026-01-01')

    def test_check_recomputes_like_the_build(self):
        for n in range(3):
            source = f'import Chapter{n:02}\n'
            self.assertEqual(check_site.workbook_revision(self.pilot, n, source),
                             workbooks.revision(n, source, self.pilot))


class CheckWorkbooksTest(unittest.TestCase):
    """The review's mutations of a built chapter: each must fail the site check."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.site = Path(self.temp.name) / 'site'
        copy_pilot(self.site / 'pilot', 1)
        workbooks.write_workbooks(self.site, [1], SETTINGS)
        self.names = [name for name, _ in workbooks.starters(1)]
        sections = ''.join(f'<section><h3 id="{name}">{name}</h3><pre>cp -n exercises/01/{name}.lean .</pre>'
                           '</section>' for name in self.names)
        self.pages = {edition: workbooks.add_workbook_views(
            f'<html><head></head><body>{sections}</body></html>', 1, edition) for edition in ('en', 'ko')}

    def tearDown(self):
        self.temp.cleanup()

    def check(self):
        check_site.check_workbooks(self.site, 1, self.pages['en'], False, 'chapter-01', self.names)
        check_site.check_workbooks(self.site, 1, self.pages['ko'], True, 'ko/chapter-01', self.names)

    def edit(self, **changes):
        for edition in ('en', 'ko'):
            path = self.site / 'workbooks' / 'chapter-01' / f'C01-CALC.{edition}.json'
            path.write_text(json.dumps({**json.loads(path.read_text()), **changes}))

    def test_built_descriptors_pass(self):
        self.check()

    def test_made_up_revision_in_both_editions_fails(self):
        self.edit(revision='0000000000000000')
        with self.assertRaisesRegex(AssertionError, 'revision'):
            self.check()

    def test_other_lean_release_in_both_editions_fails(self):
        self.edit(fallbackProject='lean-v4.0.0')
        with self.assertRaisesRegex(AssertionError, 'lean-v4.0.0'):
            self.check()

    def test_descriptor_older_than_the_published_core_fails(self):
        core = self.site / 'pilot' / 'Chapter01' / 'Core.lean'
        core.write_text(core.read_text() + '\n-- removed a declaration\n')
        with self.assertRaisesRegex(AssertionError, 'revision'):
            self.check()


class StandaloneTest(unittest.TestCase):
    def test_blank_lines_after_the_imports_stay_in_the_checked_suffix(self):
        with tempfile.TemporaryDirectory() as temp:
            starter = Path(temp) / 'C01-CALC.lean'
            text = 'import Chapter01\n\n\n-- first line\ndef x := 1\n'
            starter.write_text(text)
            result = workbooks.standalone(1, starter)
        self.assertNotRegex(result, r'(?m)^import ')
        self.assertTrue(result.endswith('\n\n-- first line\ndef x := 1\n'))
        self.assertTrue(result.endswith(workbooks.LEADING_IMPORTS.sub('', text)))


if __name__ == '__main__':
    unittest.main()
