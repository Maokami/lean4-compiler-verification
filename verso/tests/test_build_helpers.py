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
import lean_playground  # noqa: E402
import lean_sources  # noqa: E402
from passages import address_passages  # noqa: E402
import polish  # noqa: E402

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
        # Files of no chapter come first, under None: chapter 0 is a chapter.
        self.assertEqual(next(iter(groups)), None)
        self.assertEqual(groups[None], ['pilot/lakefile.toml'])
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



class MovedAnchorTest(unittest.TestCase):
    PAGE = '<html><body><main><h1 id="{}">x</h1></main></body></html>'

    def site(self, root, waiting):
        for edition in ('', 'ko'):
            for n, tag in ((1, 'kept'), (2, 'moved-here')):
                page = root / edition / f'chapter-0{n}' / 'index.html'
                page.parent.mkdir(parents=True, exist_ok=True)
                page.write_text(korean_site.waiting_page(f'chapter-0{n}', 'stale')
                                if edition and n in waiting else self.PAGE.format(tag))
        mapping = root / 'moved.json'
        mapping.write_text(json.dumps({'chapter-01': {'old-tag': 'chapter-02/#moved-here'}}))
        return mapping

    def scripts(self, root):
        return {edition: 'data-textbook-moved-anchors' in (root / edition / 'chapter-01/index.html').read_text()
                for edition in ('', 'ko')}

    def test_both_editions_redirect_when_the_translation_is_current(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            build_site.install_moved_anchors(root, self.site(root, waiting=()), {1, 2})
            self.assertEqual(self.scripts(root), {'': True, 'ko': True})

    def test_a_waiting_korean_target_keeps_the_english_redirect(self):
        # The template would refuse the whole table: the waiting page has no target and no body.
        for waiting in ({2}, {1}, {1, 2}):
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                mapping = self.site(root, waiting)
                with self.assertRaises(ValueError):
                    polish.apply_moved_anchors(root, mapping)
                available = {1, 2} - waiting
                build_site.install_moved_anchors(root, mapping, available)
                self.assertEqual(self.scripts(root), {'': True, 'ko': False}, waiting)

    def test_an_edited_target_passage_opens_its_section(self):
        # Editing a passage changes the hash in its ID; the old address still reaches its section.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            mapping = self.site(root, waiting=())
            mapping.write_text(json.dumps({'chapter-01': {'old-p-aaaaaaaaaaaa': 'chapter-02/#moved-here-p-bbbbbbbbbbbb'}}))
            with self.assertRaises(ValueError):
                polish.apply_moved_anchors(root, mapping)
            build_site.install_moved_anchors(root, mapping, {1, 2})
            for edition in ('', 'ko'):
                page = (root / edition / 'chapter-01/index.html').read_text()
                self.assertIn('chapter-02/#moved-here', page)
                self.assertNotIn('bbbbbbbbbbbb', page)

    def test_a_korean_page_keeps_the_redirects_to_published_targets(self):
        # One Korean source page with a published target and a waiting one.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            mapping = self.site(root, waiting={2})
            mapping.write_text(json.dumps({'chapter-01': {'old-tag': 'chapter-02/#moved-here',
                                                          'old-here': 'chapter-01/#kept'}}))
            build_site.install_moved_anchors(root, mapping, {1})
            english, korean = ((root / e / 'chapter-01/index.html').read_text() for e in ('', 'ko'))
            self.assertIn('old-tag', english)
            self.assertIn('old-here', english)
            self.assertIn('old-here', korean)
            self.assertNotIn('old-tag', korean)
            self.assertEqual(english.count('data-textbook-moved-anchors'), 1)


    def test_published_anchors_lead_somewhere(self):
        # An edited passage falls back to its section; a lost tag needs a moved-anchors entry.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            mapping = self.site(root, waiting=())
            published = root / 'published.json'
            published.write_text(json.dumps({'chapter-01': ['kept', 'kept-p-aaaaaaaaaaaa']}))
            build_site.install_moved_anchors(root, mapping, {1, 2}, published)
            for edition in ('', 'ko'):
                self.assertIn('kept-p-aaaaaaaaaaaa', (root / edition / 'chapter-01/index.html').read_text())
            check_site.check_published_anchors(root, mapping, published)
            published.write_text(json.dumps({'chapter-01': ['kept', 'kept-p-aaaaaaaaaaaa', 'gone-tag']}))
            with self.assertRaisesRegex(AssertionError, r'(?s)chapter-01/#gone-tag.*ko/chapter-01/#gone-tag'):
                check_site.check_published_anchors(root, mapping, published)


class MovedLeanAnchorTest(unittest.TestCase):
    def test_moved_declarations_redirect_to_their_new_module(self):
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            (stage / 'lean').mkdir()
            page = '<html><body><main><span id="{}">x</span></main></body></html>'
            (stage / 'lean/Ch03.html').write_text(page.format('evaluates_iff'))
            (stage / 'lean/Ch05.html').write_text(page.format('opt_equiv'))
            mapping = stage / 'moved.json'
            mapping.write_text(json.dumps({'Ch03': {'opt_equiv': 'Ch05.html#opt_equiv'}}))
            build_site.install_moved_lean_anchors(stage, mapping)
            self.assertIn('data-textbook-moved-anchors', (stage / 'lean/Ch03.html').read_text())
            check_site.check_moved_lean(stage, mapping)
            for wrong in ({'Ch03': {'opt_equiv': 'Ch05.html#missing'}},
                          {'Ch03': {'evaluates_iff': 'Ch05.html#opt_equiv'}}):
                (stage / 'lean/Ch03.html').write_text(page.format('evaluates_iff'))
                mapping.write_text(json.dumps(wrong))
                with self.assertRaises(ValueError):
                    build_site.install_moved_lean_anchors(stage, mapping)


class MovedPassageTest(unittest.TestCase):
    def test_a_passage_key_leads_to_the_passage_with_its_hash(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory)
            for slug, body in (('chapter-02', '<h1 id="sec">x</h1><p id="sec-p-aaaaaaaaaaaa">a</p>'),
                               ('chapter-03', '<h1 id="other">y</h1><p id="other-p-dddddddddddd">d</p>')):
                (site / slug).mkdir()
                (site / slug / 'index.html').write_text(body)
            mapping = site / 'moved.json'
            # Text that changed (no page has its hash) may fall back to a section.
            mapping.write_text(json.dumps({'chapter-02': {'old-p-bbbbbbbbbbbb': 'chapter-03/#other'}}))
            check_site.check_moved_passages(site, mapping)
            mapping.write_text(json.dumps({'chapter-02': {'old-p-aaaaaaaaaaaa': 'chapter-02/#sec-p-aaaaaaaaaaaa'}}))
            check_site.check_moved_passages(site, mapping)
            for wrong in ('chapter-02/#sec', 'chapter-03/#other'):
                mapping.write_text(json.dumps({'chapter-02': {'old-p-aaaaaaaaaaaa-2': wrong}}))
                with self.assertRaisesRegex(AssertionError, 'lead elsewhere'):
                    check_site.check_moved_passages(site, mapping)
            # Text in several places (a table cell, a solution link) does not say where the
            # reader was, so its key may lead to its new place in the source chapter.
            (site / 'chapter-03/index.html').write_text('<h1 id="other">y</h1><p id="other-p-aaaaaaaaaaaa">a</p>')
            check_site.check_moved_passages(site, mapping)

    def test_a_table_cell_is_not_followed_to_another_chapter(self):
        # Chapter 5 dropped its induction table; the cell `l+r` stays only in chapter 7's
        # table, which is not where a chapter 5 reader was.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory)
            for slug, body in (
                    ('chapter-05', '<h2 id="local-law">x</h2><p id="local-law-p-aaaaaaaaaaaa">a</p>'),
                    ('chapter-07', '<h2 id="compile-stack">y</h2><table><tr>'
                                   '<td><p id="compile-stack-p-6f362c1e6496" data-passage>l+r</p></td>'
                                   '</tr></table>')):
                (site / slug).mkdir()
                (site / slug / 'index.html').write_text(body)
            mapping = site / 'moved.json'
            mapping.write_text(json.dumps(
                {'chapter-05': {'opt-traversal-p-6f362c1e6496': 'chapter-05/#local-law-p-aaaaaaaaaaaa'}}))
            check_site.check_moved_passages(site, mapping)
            # The same text in a paragraph of its own is still followed.
            (site / 'chapter-07/index.html').write_text(
                '<h2 id="compile-stack">y</h2><p id="compile-stack-p-6f362c1e6496">l+r</p>')
            with self.assertRaisesRegex(AssertionError, 'lead elsewhere'):
                check_site.check_moved_passages(site, mapping)

    def test_a_table_cell_in_the_same_chapter_is_followed(self):
        # The review's case: the cell `unchanged, walk T` moved from no-pair to
        # two-properties within chapter 5, so a key sending it elsewhere in chapter 5 is wrong.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory)
            (site / 'chapter-05').mkdir()
            (site / 'chapter-05/index.html').write_text(
                '<h2 id="two-properties">x</h2><table><tr>'
                '<td><p id="two-properties-p-960912a28d68" data-passage>unchanged</p></td>'
                '</tr></table><h2 id="ch05-going-further">y</h2>')
            mapping = site / 'moved.json'
            mapping.write_text(json.dumps(
                {'chapter-05': {'no-pair-p-960912a28d68': 'chapter-05/#ch05-going-further'}}))
            with self.assertRaisesRegex(AssertionError, 'lead elsewhere'):
                check_site.check_moved_passages(site, mapping)
            mapping.write_text(json.dumps(
                {'chapter-05': {'no-pair-p-960912a28d68': 'chapter-05/#two-properties-p-960912a28d68'}}))
            check_site.check_moved_passages(site, mapping)

    def test_an_edited_target_may_keep_its_old_text_in_other_sections(self):
        # The review's edit: the chapter 2 table cell `x+⟨B⟩` became `x + ⟨B⟩`, so the
        # addition-by-hand passage got a new hash while the same cell text stayed in
        # chapters 4 and 5. The redirect then opens addition-by-hand, which is right.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory)
            for slug, body in (
                    ('chapter-02', '<h2 id="addition-by-hand">x</h2><p id="addition-by-hand-p-cccccccccccc">x + B</p>'),
                    ('chapter-04', '<h2 id="equivalence-prerequisites">y</h2>'
                                   '<p id="equivalence-prerequisites-p-06dbc2ae3de4">x+B</p>'),
                    ('chapter-05', '<h2 id="opt-traversal">z</h2><p id="opt-traversal-p-06dbc2ae3de4">x+B</p>')):
                (site / slug).mkdir()
                (site / slug / 'index.html').write_text(body)
            mapping = site / 'moved.json'
            moved = {'chapter-02': {'ch02-s1-p-06dbc2ae3de4': 'chapter-02/#addition-by-hand-p-06dbc2ae3de4'},
                     'chapter-03': {'ch03-prev-p-06dbc2ae3de4': 'chapter-04/#equivalence-prerequisites-p-06dbc2ae3de4',
                                    'ch03-s5-p-06dbc2ae3de4': 'chapter-05/#opt-traversal-p-06dbc2ae3de4'}}
            mapping.write_text(json.dumps(moved))
            check_site.check_moved_passages(site, mapping)
            # A target whose section is gone too has nothing to fall back to.
            moved['chapter-02']['ch02-s1-p-06dbc2ae3de4'] = 'chapter-02/#removed-p-06dbc2ae3de4'
            mapping.write_text(json.dumps(moved))
            with self.assertRaisesRegex(AssertionError, 'gone with its section'):
                check_site.check_moved_passages(site, mapping)


class StaticAssetTest(unittest.TestCase):
    def test_every_static_file_is_published(self):
        static = Path(__file__).resolve().parents[1] / 'static'
        names = {p.name for p in static.iterdir() if p.is_file()}
        self.assertEqual(names, set(check_site.STATIC))
        self.assertEqual(build_site.UNADOPTED_TEMPLATE_ASSETS, ())


class UiPlaygroundTest(unittest.TestCase):
    def test_polish_page_handles_guide_meta_details_math_and_tables(self):
        sample = (
            '<!doctype html><html lang="en"><body><main>'
            '<h1 id="ch01">Matrix Expressions</h1>'
            '<nav class="edition-switch"><span lang="en" aria-current="true">English</span></nav>'
            '<aside class="chapter-guide"><p><strong>In this chapter.</strong> Scope.</p></aside>'
            '<p id="ch01-p-1" data-passage><strong>Lean 4</strong> · <a href="lean/Ch01.html">ToyJaxBook.Core.Ch01</a></p>'
            '<p><strong>Definition 1.1 (Expressions).</strong> Matrix expressions.</p>'
            '<p><strong>Theorem 1.3 (Double transposition).</strong> Two transposes cancel.</p>'
            '<p><code class="math display">\\tau(\\tau(m)) = m</code></p>'
            '<p><strong>Example 1.1.</strong> Sample run.</p>'
            '<details class="reading-detail"><summary>Lean 4 formalization · <code>Chapter01.value_trans_trans</code></summary>'
            '<p>See <a href="lean/Ch01.html#value_trans_trans">View full proof</a>.</p></details>'
            '<table class="tabular"><thead><tr><th>A</th><th>B</th></tr></thead><tbody><tr><td>1</td><td>2</td></tr></tbody></table>'
            '</main></body></html>'
        )
        polished = polish.polish_page(sample, is_chapter=True)
        self.assertIn('class="lean-meta"', polished)
        self.assertIn('data-detail-kind="lean"', polished)
        self.assertIn('<div class="math-block math-block--definition">', polished)
        self.assertIn('<div class="math-block math-block--theorem">', polished)
        self.assertIn('<div class="math-block math-block--example">', polished)
        self.assertIn('<div class="table-scroll"><table class="tabular">', polished)
        self.assertEqual(polish.check_redundant_lean_labels(polished), [])

    def test_redundant_lean_label_checker_catches_en_and_ko(self):
        en = '<main><p><strong>Theorem 1.3</strong> (Checked in Lean).</p></main>'
        ko = '<main><p><strong>정리 1.3</strong> (Lean으로 검사됨).</p></main>'
        self.assertEqual(polish.check_redundant_lean_labels(en), ['(Checked in Lean)'])
        self.assertEqual(polish.check_redundant_lean_labels(ko), ['(Lean으로 검사됨)'])

    def test_fold_appendices_opens_exercises_and_homework_and_folds_solutions(self):
        page = (
            '<main><section><h2 id="ch01-exercises">Exercises</h2><p>E</p></section>'
            '<section><h2 id="ch01-homework">Homework</h2><p>H</p></section>'
            '<section><h2 id="ch01-solutions">Solutions</h2><p>S</p></section></main>'
        )
        folded = build_site.fold_appendices(page, 1)
        self.assertEqual(folded.count('<details class="chapter-appendix" data-kind="exercises" open>'), 2)
        self.assertEqual(folded.count('<details class="chapter-appendix" data-kind="solutions">'), 1)
        self.assertNotIn('data-kind="solutions" open', folded)

    def test_parse_playground_fragment_keeps_keys_undecoded(self):
        base = 'https://plbook-lean.duckdns.org'
        params = check_site.parse_playground_fragment(
            f'{base}/#project=ToyJaxBook&url=https%3A%2F%2Fraw.githubusercontent.com%2FMaokami%2Flean4-compiler-verification%2Fmain%2Fverso%2FToyJaxBook%2FCore%2FCh01.lean',
            base,
        )
        self.assertEqual(params['project'], 'ToyJaxBook')
        self.assertTrue(params['url'].endswith('/verso/ToyJaxBook/Core/Ch01.lean'))
        # Percent-encoded key must NOT be accepted as "project" (lean4web parseArgs compares raw keys).
        encoded_key_href = f'{base}/#%70roject=ToyJaxBook&url=https%3A%2F%2Fraw.githubusercontent.com%2FMaokami%2Flean4-compiler-verification%2Fmain%2Fverso%2FToyJaxBook%2FCore%2FCh01.lean'
        with self.assertRaises(AssertionError):
            check_site.assert_playground_module_url(encoded_key_href, base, 'ToyJaxBook', 'Core/Ch01.lean')

    def test_lean_sources_playground_and_cards_end_to_end_and_mutations(self):
        for playground_url in ('', 'https://plbook-lean.duckdns.org'):
            with self.subTest(playground_url=playground_url), tempfile.TemporaryDirectory() as tmp:
                site = Path(tmp)
                (site / 'index.html').write_text(
                    '<!doctype html><html lang="en"><head></head><body><main>'
                    '<div class="titlepage"><h1>Book</h1></div><h2>Contents</h2><div class="course-toc"></div>'
                    '</main></body></html>',
                    encoding='utf-8',
                )
                (site / 'ko').mkdir()
                (site / 'ko/index.html').write_text(
                    '<!doctype html><html lang="ko"><head></head><body><main>'
                    '<div class="titlepage"><h1>책</h1></div><h2>차례</h2><div class="course-toc"></div>'
                    '</main></body></html>',
                    encoding='utf-8',
                )
                ch1_en_raw = (
                    '<!doctype html><html lang="en"><head></head><body><main>'
                    '<details class="reading-detail">'
                    '<summary>Lean 4 formalization · <code>Chapter01.value_trans_trans</code></summary>'
                    '<p>Proof. <a href="lean/Ch01.html#value_trans_trans">View full proof</a>.</p>'
                    '</details></main></body></html>'
                )
                ch1_ko_raw = (
                    '<!doctype html><html lang="ko"><head></head><body><main>'
                    '<details class="reading-detail">'
                    '<summary>Lean 4 형식화 · <code>Chapter01.value_trans_trans</code></summary>'
                    '<p>증명. <a href="lean/Ch01.html#value_trans_trans">전체 증명 보기</a>.</p>'
                    '</details></main></body></html>'
                )
                (site / 'chapter-01').mkdir()
                (site / 'ko/chapter-01').mkdir(parents=True)
                (site / 'chapter-01/index.html').write_text(polish.polish_page(ch1_en_raw, is_chapter=True), encoding='utf-8')
                (site / 'ko/chapter-01/index.html').write_text(polish.polish_page(ch1_ko_raw, is_chapter=True), encoding='utf-8')

                lean_sources.write_lean_sources(site)
                # The book's chapter 1 has no card now; the fixture gives it one to exercise the checks.
                with unittest.mock.patch.dict(os.environ, {'LEAN_PLAYGROUND_URL': playground_url}, clear=False), \
                        unittest.mock.patch.dict(check_site.EXPECTED_LEAN_CARDS, {1: (('Ch01', 'value_trans_trans'),)}):
                    lean_playground.enhance_lean_playground(site)
                    build_site.settle_home_banner(site)
                    # As the build does: the start buttons carry the home's one Playground entry.
                    import editions
                    for rel, ko in (('index.html', False), ('ko/index.html', True)):
                        home = site / rel
                        home.write_text(editions.insert_home_start(
                            home.read_text(encoding='utf-8'),
                            editions.home_start(ko, playground=editions.playground_home())), encoding='utf-8')
                    check_site.check_lean_sources_and_playground(site)
                    en_html = (site / 'chapter-01/index.html').read_text(encoding='utf-8')
                    ko_html = (site / 'ko/chapter-01/index.html').read_text(encoding='utf-8')
                    check_site.check_lean_formalization_cards(1, en_html, False, site)
                    check_site.check_lean_formalization_cards(1, ko_html, True, site)

                    # Removing data-detail-kind="lean" must fail in both modes.
                    with self.assertRaises(AssertionError):
                        check_site.check_lean_formalization_cards(
                            1, en_html.replace(' data-detail-kind="lean"', '', 1), False, site
                        )

                    # Opening a Lean card by default must fail.
                    with self.assertRaises(AssertionError):
                        check_site.check_lean_formalization_cards(
                            1, en_html.replace('<details class="reading-detail"', '<details open class="reading-detail"', 1),
                            False, site,
                        )

                    # Pointing to a nonexistent declaration anchor must fail.
                    with self.assertRaises(AssertionError):
                        check_site.check_lean_formalization_cards(
                            1, en_html.replace('#value_trans_trans', '#nonexistent_decl', 1), False, site
                        )

                    if playground_url:
                        # Removing the Playground action bar must fail when active.
                        stripped = en_html.split('<div class="lean-card-actions">', 1)[0] + '</details></main></body></html>'
                        with self.assertRaises(AssertionError):
                            check_site.check_lean_formalization_cards(1, stripped, False, site)

                        # Wrong project in fragment must fail independent decoding.
                        with self.assertRaises(AssertionError):
                            check_site.check_lean_formalization_cards(
                                1, en_html.replace('#project=ToyJaxBook', '#project=DTBook', 1), False, site
                            )

                        # Wrong file path in raw URL must fail independent decoding.
                        with self.assertRaises(AssertionError):
                            check_site.check_lean_formalization_cards(
                                1, en_html.replace('Core%2FCh01.lean', 'Core%2FCh02.lean', 1), False, site
                            )
                    else:
                        # Injecting a Playground link when disabled must fail.
                        with self.assertRaises(AssertionError):
                            check_site.check_lean_formalization_cards(
                                1,
                                en_html.replace(
                                    '</details>',
                                    '<a class="lean-playground-btn" href="https://plbook-lean.duckdns.org/#project=ToyJaxBook">Run</a></details>',
                                    1,
                                ),
                                False,
                                site,
                            )


if __name__ == '__main__':
    unittest.main()
