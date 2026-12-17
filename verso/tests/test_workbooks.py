"""Unit tests for the workbook descriptors and their site check."""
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


class FallbackProjectTest(unittest.TestCase):
    def test_fallback_project_follows_the_toolchain(self):
        self.assertEqual(workbooks.fallback_project('leanprover/lean4:v4.36.0'), 'lean-v4.36.0')
        with self.assertRaises(ValueError):
            workbooks.fallback_project('leanprover/lean4:nightly-2026-01-01')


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

    def test_other_lean_release_in_both_editions_fails(self):
        self.edit(fallbackProject='lean-v4.0.0')
        with self.assertRaisesRegex(AssertionError, 'lean-v4.0.0'):
            self.check()


if __name__ == '__main__':
    unittest.main()
