"""Unit tests for the site build helpers: practice files, feedback panel, intake and links."""
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
import unittest.mock
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_site  # noqa: E402
import check_site  # noqa: E402
import korean_site  # noqa: E402
from passages import address_passages  # noqa: E402

COMMIT = 'a' * 40
NAMES = ['pilot/lakefile.toml', 'pilot/Chapter01.lean', 'pilot/Chapter01/Core.lean',
         'pilot/exercises/01/C01-CALC.lean', 'pilot/checks/02/C02-PROBE.lean']


class PracticeTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.source = self.root / 'source'
        for i, name in enumerate(NAMES):
            (self.source / name).parent.mkdir(parents=True, exist_ok=True)
            (self.source / name).write_text(f'-- file {i}\n')

    def tearDown(self):
        self.temp.cleanup()

    def test_archive_is_deterministic_with_fixed_metadata(self):
        site = self.root / 'site'
        build_site.copy_practice(site, NAMES, source=self.source)
        first = build_site.practice_archive(site, NAMES)
        os.utime(site / NAMES[0], (0, 0))
        self.assertEqual(first, build_site.practice_archive(site, NAMES))
        self.assertEqual(first, check_site.practice_archive(site, NAMES))
        (site / 'practice.zip').write_bytes(first)
        with zipfile.ZipFile(site / 'practice.zip') as archive:
            self.assertEqual(archive.namelist(), NAMES)
            for info in archive.infolist():
                self.assertEqual(info.date_time, (1980, 1, 1, 0, 0, 0))
                self.assertEqual(info.external_attr, 0o100644 << 16)
                self.assertEqual(info.create_system, 3)

    def test_linked_practice_input_is_refused(self):
        (self.source / 'link.lean').symlink_to(self.source / NAMES[0])
        with self.assertRaisesRegex(ValueError, 'linked practice input'):
            build_site.copy_practice(self.root / 'site', ['link.lean'], source=self.source)

    def test_practice_page_lists_every_file_by_chapter(self):
        titles = {1: 'Values', 2: 'Constructors'}
        for ko in (False, True):
            body = build_site.practice_body(NAMES, ko, titles)
            links = re.findall(r'href="([^"]+)"', body)
            self.assertIn('practice.zip', links)
            self.assertTrue(set(NAMES) <= set(links))
            chapter = 'ko/chapter-01/index.html' if ko else 'chapter-01/index.html'
            self.assertIn(chapter, links)
        groups = build_site.practice_groups(NAMES)
        self.assertEqual(groups[0], ['pilot/lakefile.toml'])
        self.assertEqual(groups[2], ['pilot/checks/02/C02-PROBE.lean'])


class FeedbackTest(unittest.TestCase):
    def attributes(self, html):
        return dict(re.findall(r' (data-[\w-]+)="([^"]*)"', html.split('>', 1)[0]))

    def test_private_build_links_the_issue_form(self):
        panel = build_site.feedback_panel(3, False, COMMIT, 'issue')
        data = self.attributes(panel)
        self.assertEqual(data['data-chapter'], '03')
        self.assertEqual(data['data-edition'], 'en')
        self.assertEqual(data['data-revision'], COMMIT)
        self.assertEqual(data['data-destination'], 'issue')
        self.assertIn('lean4-compiler-verification/issues/new?template=correction.md', data['data-issue-url'])
        self.assertNotIn('data-intake-endpoint', data)

    def test_public_build_keeps_a_local_draft(self):
        panel = build_site.feedback_panel(1, True, COMMIT, 'copy')
        data = self.attributes(panel)
        self.assertEqual(data['data-destination'], 'copy')
        self.assertEqual(data['data-issue-url'], '')
        self.assertEqual(data['data-edition'], 'ko')
        self.assertNotIn('issues/new', panel)
        self.assertIn('질문과 의견', panel)

    def test_intake_settings_are_exposed(self):
        intake = {'endpoint': 'https://pl-reader-intake.acct.workers.dev/submit', 'sitekey': '0x4AAAAAAAabc'}
        data = self.attributes(build_site.feedback_panel(1, False, COMMIT, 'copy', intake=intake))
        self.assertEqual(data['data-intake-endpoint'], intake['endpoint'])
        self.assertEqual(data['data-intake-sitekey'], intake['sitekey'])

    def test_unknown_destination_is_refused(self):
        with self.assertRaises(ValueError):
            build_site.feedback_panel(1, False, COMMIT, 'mail')

    def test_intake_environment(self):
        endpoint = 'https://pl-reader-intake.acct-1.workers.dev/submit'
        self.assertIsNone(build_site.intake_settings({}))
        self.assertIsNone(build_site.intake_settings({'READER_INTAKE_ENDPOINT': endpoint}))
        self.assertEqual(build_site.intake_settings(
            {'READER_INTAKE_ENDPOINT': endpoint, 'READER_INTAKE_SITEKEY': '0x4AAAAAAAabc'}),
            {'endpoint': endpoint, 'sitekey': '0x4AAAAAAAabc'})
        for bad in ({'READER_INTAKE_ENDPOINT': 'https://lean4-compiler-reader-intake.acct.workers.dev/submit',
                     'READER_INTAKE_SITEKEY': '0x4AAAAAAAabc'},
                    {'READER_INTAKE_ENDPOINT': endpoint, 'READER_INTAKE_SITEKEY': 'short'}):
            with self.assertRaises(ValueError):
                build_site.intake_settings(bad)

    DISCUSSIONS = {'DISCUSSIONS_REPO_ID': 'R_kgDOWHi2eA', 'DISCUSSIONS_CATEGORY_ID': 'DIC_kwDOQA',
                   'DISCUSSIONS_CHAPTER_CATEGORY_ID': 'DIC_kwDOGE'}

    def test_discussions_environment(self):
        settings = build_site.discussions_settings(self.DISCUSSIONS)
        self.assertEqual(settings, {'repo_id': 'R_kgDOWHi2eA', 'question_category_id': 'DIC_kwDOQA',
                                    'chapter_category_id': 'DIC_kwDOGE'})
        self.assertIsNone(build_site.discussions_settings({}))
        # A partial setting keeps the panel off instead of publishing a broken thread.
        partial = dict(self.DISCUSSIONS, DISCUSSIONS_CHAPTER_CATEGORY_ID='')
        with unittest.mock.patch('sys.stderr'):
            self.assertIsNone(build_site.discussions_settings(partial))
        for name, value in (('DISCUSSIONS_REPO_ID', 'DIC_kwDOQA'), ('DISCUSSIONS_CATEGORY_ID', 'R_kgDOWHi2eA'),
                            ('DISCUSSIONS_CHAPTER_CATEGORY_ID', 'DIC_"x"')):
            with self.subTest(name=name), self.assertRaises(ValueError):
                build_site.discussions_settings(dict(self.DISCUSSIONS, **{name: value}))

    def test_discussions_panel(self):
        settings = build_site.discussions_settings(self.DISCUSSIONS)
        for ko in (False, True):
            panel = build_site.feedback_panel(3, ko, COMMIT, 'copy', discussions=settings, title='Structural induction')
            data = self.attributes(panel)
            self.assertEqual(data['data-repo'], 'https://github.com/Maokami/lean4-compiler-verification')
            self.assertEqual(data['data-english-title'], 'Structural induction')
            self.assertEqual(data['data-discussion-repo-id'], 'R_kgDOWHi2eA')
            self.assertEqual(data['data-question-category-id'], 'DIC_kwDOQA')
            self.assertEqual(data['data-discussion-category'], 'General')
            self.assertEqual(data['data-discussion-category-id'], 'DIC_kwDOGE')
            self.assertEqual(panel.count('class="giscus"'), 1)
            self.assertIn('<script defer src="static/discussion.js">', panel)
            self.assertIn('discussions/new?category=q-a&amp;title=%5BChapter+03%5D+', panel)
            # Corrections keep their own path; only Discussions point at the repository.
            self.assertEqual(re.findall(r'lean4-compiler-verification/(\w+)', panel),
                             ['discussions'] * 4)
        plain = build_site.feedback_panel(3, False, COMMIT, 'copy')
        self.assertNotIn('discussion', plain)

    def test_site_check_requires_the_whole_discussions_panel(self):
        settings = build_site.discussions_settings(self.DISCUSSIONS)
        for discussions in (settings, None):
            html = build_site.feedback_panel(3, False, COMMIT, 'copy', discussions=discussions, title='T')
            page = check_site.Page(html)
            check_site.check_discussions(page.feedback[0], html, page, 'chapter-03')
        html = build_site.feedback_panel(3, False, COMMIT, 'copy', discussions=settings, title='T')
        for broken in (html.replace(' data-discussion-repo-id="R_kgDOWHi2eA"', ''),
                       html.replace('<div class="giscus"></div>', ''),
                       html.replace('<script defer src="static/discussion.js"></script>', ''),
                       html.replace('data-discussion-category="General"', 'data-discussion-category="Ideas"')):
            page = check_site.Page(broken)
            with self.assertRaises(AssertionError):
                check_site.check_discussions(page.feedback[0], broken, page, 'chapter-03')

    def test_panel_follows_the_last_navigation(self):
        page = '<main><nav class="prev-next-buttons">a</nav><section></section><nav class="prev-next-buttons">b</nav></main>'
        result = build_site.add_feedback(page, '<aside>panel</aside>')
        self.assertTrue(result.endswith('b</nav><aside>panel</aside></main>'))


PAGE = ('<html><main><div class="content-wrapper"><section><h1 id="ch01">1. Title</h1>'
        '<p>First paragraph.</p><section><h2 id="ch01-s1">Section</h2><p>Same text.</p><p>Same text.</p>'
        '<pre>lake build\n</pre><section><h3 id="C01-CALC">C01-CALC</h3><p></p></section></section>'
        '</section></div></main></html>')


class PassageTest(unittest.TestCase):
    def test_passages_have_stable_unique_ids(self):
        page = address_passages(PAGE)
        ids = re.findall(r'id="([^"]+)" data-passage', page)
        self.assertEqual(len(ids), 4)
        self.assertEqual(len(set(ids)), 4)
        self.assertTrue(ids[0].startswith('ch01-p-'))
        self.assertEqual(ids[2], ids[1] + '-2')
        self.assertEqual(page, address_passages(PAGE))

    def test_reader_location_lists_headings_and_passages(self):
        location = build_site.reader_location(address_passages(PAGE), COMMIT)
        self.assertEqual(location['revision'], COMMIT)
        self.assertEqual(location['anchors'][:4], ['ch01', 'ch01-s1', 'C01-CALC', location['anchors'][3]])
        self.assertEqual(len(location['anchors']), 7)
        self.assertTrue(json.dumps(location))


class LinkTest(unittest.TestCase):
    def test_resolve_uses_the_base_href(self):
        self.assertEqual(check_site.resolve('ko/chapter-01/index.html', '../../', 'chapter-02/index.html#ch02'),
                         ('chapter-02/index.html', 'ch02'))
        self.assertEqual(check_site.resolve('chapter-01/index.html', './../', 'chapter-01/#x'),
                         ('chapter-01/index.html', 'x'))
        self.assertEqual(check_site.resolve('index.html', './', '#top'), ('index.html', 'top'))

    def test_korean_links_point_to_published_chapters(self):
        page = '<a href="chapter-01/index.html#a"><a href="chapter-02/index.html"><a href="practice/index.html">'
        result = korean_site.korean_links(page, {1})
        self.assertIn('href="ko/chapter-01/index.html#a"', result)
        self.assertIn('href="chapter-02/index.html"', result)
        self.assertIn('href="ko/practice/index.html"', result)

    def test_waiting_page_returns_to_the_same_place(self):
        for status, title in (('stale', '번역 갱신 대기'), ('missing', '번역 대기')):
            page = korean_site.waiting_page('chapter-03', status)
            self.assertIn(f'<title>{title}</title>', page)
            self.assertIn('href="../../chapter-03/index.html"', page)
            self.assertIn('location.hash', page)

    def test_edition_switch_follows_the_heading(self):
        page = '<main><section><h1 id="ch01">Title</h1><p>x</p></section></main>'
        result = korean_site.edition_link(page, 'ko/chapter-01/index.html', '한국어', 'ko')
        self.assertIn('</h1><nav class="edition-switch" aria-label="Reading language">', result)
        self.assertIn('href="ko/chapter-01/index.html">한국어</a>', result)



class StaticAssetTest(unittest.TestCase):
    def test_every_static_file_is_published_or_held_back(self):
        # verso/Main.lean copies verso/static whole. The public inventory allows only
        # check_site.STATIC, so a template-managed file that no page uses yet is removed
        # after rendering (template v0.5.0; the adoption is a later step, PM item 213).
        static = Path(__file__).resolve().parents[1] / 'static'
        names = {p.name for p in static.iterdir() if p.is_file()}
        self.assertEqual(names, set(check_site.STATIC) | set(build_site.UNADOPTED_TEMPLATE_ASSETS))
        self.assertFalse(set(check_site.STATIC) & set(build_site.UNADOPTED_TEMPLATE_ASSETS))
        drift = (Path(__file__).resolve().parents[2] / '.github/check_template_drift.py').read_text()
        for name in build_site.UNADOPTED_TEMPLATE_ASSETS:
            self.assertIn(f'"verso/static/{name}"', drift)


if __name__ == '__main__':
    unittest.main()
