"""Checks of tools/release_site.py, the gate between a build and the public site.

InventoryTest uses a small stand-in site and needs no Lean. PublicEditionTest
mutates a copy of a real public build; tools/verify.sh builds one and passes it
in TOYJAX_TEST_SITE. Without that variable those tests are skipped.
"""
import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from public_site import ROOT, seal, write_site
import public_pages as pages
import release_site as release
import site_states

COMMIT = "c" * 40
SITE_URL = "https://maokami.github.io/lean4-compiler-verification/"
CHAPTERS = release.check_site.CHAPTERS
BUILT = os.environ.get("TOYJAX_TEST_SITE")


class InventoryTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.site = write_site(Path(temp.name) / "site", COMMIT)
        patcher = patch.object(release, "check_structure")
        patcher.start()
        self.addCleanup(patcher.stop)

    def verify(self):
        release.verify(self.site, COMMIT)

    def test_stand_in_passes(self):
        self.verify()

    def test_unlisted_files(self):
        for name in (".env", "chapter-01/.draft", "notes.txt", "chapter-01/extra.html",
                     "static/extra.js", "pilot/answers.lean", "ko/chapter-01/draft/index.html",
                     # Editorial files in generated directories, even when sealed into release.json.
                     "ko/editorial-note.txt", "glossary/notes.md", "practice/todo.txt",
                     "-verso-search/extra.js", "-verso-data/notes.txt", "chapter-10/index.html"):
            with self.subTest(name=name):
                path = self.site / name
                created = not path.parent.exists()
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("x")
                seal(self.site, COMMIT)
                with self.assertRaisesRegex(ValueError, "inventory"):
                    self.verify()
                path.unlink()
                if created:
                    path.parent.rmdir()
        seal(self.site, COMMIT)
        self.verify()

    def test_missing_practice_file(self):
        (self.site / release.PRACTICE[0]).unlink()
        seal(self.site, COMMIT)
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            self.verify()

    def test_invalid_entries(self):
        entry = self.site / "unexpected"
        for create, remove in [
            (entry.mkdir, entry.rmdir),
            (lambda: os.mkfifo(entry), entry.unlink),
            (lambda: entry.symlink_to(self.site / "index.html"), entry.unlink),
        ]:
            create()
            with self.assertRaisesRegex(ValueError, "inventory"):
                self.verify()
            remove()
        self.verify()

    def test_symlink_at_allowed_name(self):
        path = self.site / "chapter-01/index.html"
        copy = self.site.parent / "index-copy.html"
        path.rename(copy)
        path.symlink_to(copy)
        with self.assertRaisesRegex(ValueError, "inventory.*chapter-01/index.html"):
            self.verify()

    def test_changed_file(self):
        with (self.site / "chapter-01/index.html").open("a") as stream:
            stream.write(" ")
        with self.assertRaisesRegex(ValueError, "manifest mismatch: chapter-01/index.html"):
            self.verify()

    def test_file_missing_from_manifest(self):
        manifest = json.loads((self.site / "release.json").read_text())
        del manifest["sha256"]["ko/index.html"]
        (self.site / "release.json").write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, "inventory mismatch.*ko/index.html"):
            self.verify()

    def test_wrong_source_commit_with_unchanged_files(self):
        with self.assertRaisesRegex(ValueError, "manifest mismatch: source_commit"):
            release.verify(self.site, "0" * 40)

    def test_verify_defaults_to_the_checkout_commit(self):
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        self.assertEqual(release.source_commit(), head)
        seal(self.site, head)
        release.verify(self.site)

    def test_wrong_lean_version(self):
        manifest = json.loads((self.site / "release.json").read_text())
        manifest["lean_version"] = "leanprover/lean4:v4.0.0"
        (self.site / "release.json").write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, "lean_version"):
            self.verify()

    def test_build_refuses_an_existing_directory(self):
        before = (self.site / "release.json").read_bytes()
        with self.assertRaisesRegex(ValueError, "fresh directory"):
            release.build(self.site)
        self.assertEqual((self.site / "release.json").read_bytes(), before)
        self.verify()


class PublicPagesPlaygroundTest(unittest.TestCase):
    def test_public_pages_check_requires_matching_playground_url(self):
        pg_url = "https://plbook-lean.duckdns.org"
        head = release.source_commit()
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp) / "site"
            write_site(site, head)
            (site / "index.html").write_text(
                (site / "index.html").read_text() + f'<a href="{pg_url}/#project=ToyJaxBook">Run</a>'
            )
            seal(site, head)
            digest = release.hashlib.sha256((site / "release.json").read_bytes()).hexdigest()
            with patch.object(release, "check_starters"), patch.object(release.check_site, "check"):
                with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": ""}, clear=False):
                    with self.assertRaisesRegex(ValueError, "unapproved external link"):
                        pages.check(site, digest)
                with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": pg_url}, clear=False):
                    pages.check(site, digest)


class ReaderEntryTest(unittest.TestCase):
    """README and the pilot guide send readers to pages that every build contains."""
    ROUTES = {"index.html", "ko/index.html", "practice/index.html", "ko/practice/index.html",
              "practice.zip", "lean/index.html", "glossary/index.html", "licenses/index.html",
              *(f"{edition}chapter-{n:02}/index.html" for edition in ("", "ko/") for n in CHAPTERS)}

    def links(self, path):
        return re.findall(re.escape(SITE_URL) + r'([^)\s"<>]*)', (ROOT / path).read_text())

    def test_readme_starts_on_the_site(self):
        links = self.links("README.md")
        for route in ("", "ko/", "chapter-01/index.html", "ko/chapter-01/index.html",
                      "practice/index.html", "ko/practice/index.html", "practice.zip"):
            with self.subTest(route=route):
                self.assertIn(route, links)

    def test_pilot_guide_links_every_chapter_in_both_editions(self):
        links = self.links("pilot/README.md")
        for n in CHAPTERS:
            for edition in ("", "ko/"):
                self.assertIn(f"{edition}chapter-{n:02}/index.html", links)

    def test_reader_links_resolve_to_built_routes(self):
        for path in ("README.md", "pilot/README.md", "docs/contributing.md"):
            for link in self.links(path):
                target = link.split("#", 1)[0]
                target = target + "index.html" if target.endswith("/") or not target else target
                with self.subTest(path=path, link=link):
                    self.assertIn(target, self.ROUTES)

    def test_old_routes_are_gone(self):
        old = re.compile(r"(?:chapter|hints|solutions)\d\d-(?:ko|en)\.html|(?:index|practice)-(?:ko|en)\.html")
        for path in ("README.md", "pilot/README.md", "docs/contributing.md"):
            text = (ROOT / path).read_text()
            for match in old.finditer(text):
                # A retired URL may only be named in the sentence that says it is retired.
                line = text[text.rfind("\n", 0, match.start()) + 1:text.find("\n", match.end())]
                with self.subTest(path=path, url=match[0]):
                    self.assertTrue("더 이상" in line or "no longer" in line, line)


@unittest.skipUnless(BUILT, "set TOYJAX_TEST_SITE to a public build (tools/verify.sh does)")
class PublicEditionTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.site = Path(temp.name) / "site"
        shutil.copytree(BUILT, self.site, symlinks=True)
        self.commit = json.loads((self.site / "release.json").read_text())["source_commit"]

    def edit(self, name, old, new, *, reseal=True):
        path = self.site / name
        text = path.read_text()
        self.assertIn(old, text)
        path.write_text(text.replace(old, new))
        if reseal:
            seal(self.site, self.commit)

    def verify(self):
        release.verify(self.site, self.commit)

    def current_korean(self):
        """Korean chapters published in full; a stale one is a waiting page that links to English.
        After a terminology change every chapter may wait, so this list can be empty. The pages
        must first agree with the manuscript the site was built from (site_states.py)."""
        return [f"ko/chapter-{n:02}/index.html" for n in site_states.current_chapters(BUILT)]

    def test_korean_pages_must_agree_with_the_manuscript(self):
        # A renderer that published a current chapter as a waiting page (or the reverse)
        # must not pass by skipping the checks that need a current Korean chapter.
        site_states.sidecar(self.site).write_text(
            json.dumps({str(n): state for n, state in site_states.manuscript(BUILT).items()}))
        self.addCleanup(site_states.sidecar(self.site).unlink)
        self.assertEqual(site_states.current_chapters(self.site), site_states.current_chapters(BUILT))
        name = "ko/chapter-01/index.html"
        text = (self.site / name).read_text()
        if 'id="original"' in text:
            (self.site / name).write_text(text.replace('id="original"', 'id="was-original"'))
        else:
            (self.site / name).write_text(text.replace("</footer>", '<a id="original" href="#">x</a></footer>'))
        with self.assertRaisesRegex(ValueError, r"chapters \[1\] disagree with the manuscript"):
            site_states.current_chapters(self.site)

    def test_stale_chapters_are_waiting_pages_that_keep_the_place(self):
        current = self.current_korean()
        for n in CHAPTERS:
            name = f"ko/chapter-{n:02}/index.html"
            if name in current:
                continue
            text = (self.site / name).read_text()
            with self.subTest(chapter=n):
                self.assertIn(f'href="../../chapter-{n:02}/index.html"', text)
                self.assertIn("location.hash", text)
                english = (self.site / f"chapter-{n:02}/index.html").read_text()
                self.assertIn(f'href="ko/chapter-{n:02}/index.html"', english)

    def test_public_build_passes(self):
        self.verify()

    def test_public_feedback_keeps_a_local_draft(self):
        # A waiting page has no feedback panel; the Korean case needs a current chapter.
        for name in ["chapter-01/index.html", *self.current_korean()[:1]]:
            text = (self.site / name).read_text()
            self.assertIn('data-destination="copy"', text)
            self.assertNotIn("lean4-compiler-verification/issues", text)
        self.edit("chapter-02/index.html", 'data-destination="copy"', 'data-destination="issue"')
        with self.assertRaisesRegex(ValueError, "copy-only"):
            self.verify()

    def test_source_repository_link_outside_discussions(self):
        # Any Korean page, current or waiting, links the source repository only for its Discussions.
        self.edit((self.current_korean() or [f"ko/chapter-{CHAPTERS[-1]:02}/index.html"])[-1], "</footer>",
                  '<a href="https://github.com/Maokami/lean4-compiler-verification/issues">x</a></footer>')
        with self.assertRaisesRegex(ValueError, "source repository link outside Discussions"):
            self.verify()

    def test_discussions_link_is_allowed(self):
        self.edit("chapter-01/index.html", "</footer>",
                  '<a href="https://github.com/Maokami/lean4-compiler-verification/discussions?discussions_q=x">q</a>'
                  '</footer>')
        self.verify()

    def test_unapproved_external_link(self):
        self.edit("chapter-01/index.html", "https://lean-lang.org/theorem_proving_in_lean4/",
                  "https://example.org/theorem_proving_in_lean4/")
        with self.assertRaisesRegex(ValueError, "unapproved external link.*example.org"):
            self.verify()

    def test_solution_anchor_in_one_edition(self):
        if not self.current_korean():
            self.skipTest("every Korean chapter waits; the current-chapter sites cover this check")
        name = self.current_korean()[0]
        n = name.split("chapter-")[1][:2]
        exercise = re.search(rf'id="sol-(C{n}-[A-Z]+)"', (self.site / name).read_text())[1]
        self.edit(name, f'id="sol-{exercise}"', 'id="lost"')
        with self.assertRaisesRegex(ValueError, f"ko/chapter-{n}.*{exercise}"):
            self.verify()

    def test_missing_practice_link(self):
        self.edit("practice/index.html", 'href="pilot/exercises/01/C01-CALC.lean"', 'href="index.html"')
        with self.assertRaisesRegex(ValueError, "structure"):
            self.verify()

    def test_starter_inventory_disagrees_with_chapter(self):
        # The practice list still publishes a starter that the chapter no longer offers.
        self.edit("chapter-01/index.html", '<h3 id="C01-CALC">', '<h3 id="retired">')
        with self.assertRaisesRegex(ValueError, "incomplete practice files for chapter-01"):
            self.verify()

    def test_practice_archive_with_extra_member(self):
        with zipfile.ZipFile(self.site / "practice.zip", "a") as archive:
            archive.writestr("verso/ToyJaxBook/Ch01.lean", b"hidden")
        seal(self.site, self.commit)
        with self.assertRaisesRegex(ValueError, "practice.zip"):
            self.verify()

    def test_broken_internal_link(self):
        self.edit("chapter-04/index.html", 'href="chapter-05/index.html"', 'href="chapter-05/missing.html"')
        with self.assertRaisesRegex(ValueError, "missing.html"):
            self.verify()

    def test_reader_entry_routes_exist(self):
        for route in ReaderEntryTest.ROUTES:
            with self.subTest(route=route):
                self.assertTrue((self.site / route).is_file())


if __name__ == "__main__":
    unittest.main()
