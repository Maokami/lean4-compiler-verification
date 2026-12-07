import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

from render_pages import render_pages

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import release_site as release


class ReleaseTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.site = Path(temp.name) / "book"
        self.render_site()

    def render_site(self):
        self.site.mkdir()
        # Full builds exercise the same renderer with the Lean audit enabled.
        render_pages(self.site, release.public_feedback)
        release.finish(self.site)

    def test_routes_and_manifest(self):
        release.verify(self.site)
        self.assertIn("index-en.html", (self.site / "index.html").read_text())
        self.assertIn(
            "pilot/exercises/01/C01-CALC.lean",
            (self.site / "practice-ko.html").read_text(),
        )

    def test_quoted_lean_string_displays_literal_markup(self):
        book = release.build_book
        snippets, theorems = book.sources("01")
        literal = '#eval "<em>Lean</em> &amp;"'
        snippets["firstTerms"] = literal
        with patch.object(book, "sources", return_value=(snippets, theorems)), patch.object(book, "audit"):
            book.render_chapter(self.site, "01", *book.CHAPTERS["01"])
        for lang in release.LANGS:
            page = (self.site / f"chapter01-{lang}.html").read_text()
            code = re.search(r"<code>#eval [^\n]*?</code>", page)[0]
            self.assertEqual("".join(ElementTree.fromstring(code).itertext()), literal)

    def test_practice_download(self):
        bundle = self.site / "practice.zip"
        with zipfile.ZipFile(bundle) as archive:
            self.assertEqual(archive.namelist(), release.PRACTICE)
            for name in release.PRACTICE:
                self.assertEqual(archive.getinfo(name).external_attr >> 16, 0o100644, name)
                self.assertEqual(archive.read(name), (ROOT / name).read_bytes())
        for lang in release.LANGS:
            self.assertIn("practice.zip", release.Page(self.site / f"practice-{lang}.html").links)
        with zipfile.ZipFile(bundle, "a") as archive:
            archive.writestr("book/answers/private.lean", b"hidden")
        (self.site / "release.json").write_text(json.dumps(release.manifest(self.site)))
        with self.assertRaisesRegex(ValueError, "practice archive"):
            release.verify(self.site)

    def test_readme_starts_on_pages(self):
        base = "https://maokami.github.io/lean4-compiler-verification-public/"
        readme = (ROOT / "README.md").read_text()
        for name in ("index-ko.html", "index-en.html", "chapter01-ko.html",
                     "chapter01-en.html", "practice.zip"):
            with self.subTest(route=name):
                self.assertIn(f"({base}{name})", readme)
                self.assertTrue((self.site / name).is_file())

    def test_reading_pages_link_the_matching_translation(self):
        for name in release.PAGES:
            page, language = name.split("-")
            other = "ko" if language == "en.html" else "en"
            with self.subTest(page=name):
                self.assertIn(f"{page}-{other}.html", release.Page(self.site / name).links)

    def test_unlisted_file(self):
        (self.site / ".env").touch()
        with self.assertRaisesRegex(ValueError, "inventory"):
            release.verify(self.site)

    def test_one_language_fragment(self):
        path = self.site / "hints01-en.html"
        path.write_text(path.read_text().replace('id="hint-C01-CALC"', 'id="lost"'))
        with self.assertRaisesRegex(ValueError, "hint-C01-CALC"):
            release.verify(self.site)

    def test_digest(self):
        with (self.site / "index.html").open("a") as stream:
            stream.write(" ")
        with self.assertRaisesRegex(ValueError, "manifest"):
            release.verify(self.site)

    def test_missing_practice_link(self):
        path = self.site / "practice-en.html"
        path.write_text(
            path.read_text().replace(
                'href="pilot/exercises/01/C01-CALC.lean"', 'href="index.html"'
            )
        )
        with self.assertRaisesRegex(ValueError, "incomplete practice files"):
            release.verify(self.site)

    def test_invalid_entries(self):
        entry = self.site / "unexpected"
        for create, remove in [
            (entry.mkdir, entry.rmdir),
            (lambda: os.mkfifo(entry), entry.unlink),
            (lambda: entry.symlink_to(self.site / "index.html"), entry.unlink),
        ]:
            create()
            with self.assertRaisesRegex(ValueError, "inventory"):
                release.verify(self.site)
            remove()

    def test_build_preserves_existing_site(self):
        with self.assertRaisesRegex(ValueError, "fresh directory"):
            release.build(self.site)
        release.verify(self.site)

    def test_linked_practice_input(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "linked").symlink_to(ROOT / "pilot/lean-toolchain")
            with (
                patch.object(release, "ROOT", root),
                patch.object(release, "PRACTICE", ["linked"]),
            ):
                with self.assertRaisesRegex(ValueError, "linked practice input"):
                    release.finish(self.site)

    def test_public_reader_routes(self):
        preview = self.site.parent / "private-preview"
        preview.mkdir()
        render_pages(preview)
        private_issues = (
            "https://github.com/Maokami/lean4-compiler-verification/issues"
        )
        for lang in ("ko", "en"):
            for number in range(1, 7):
                name = f"chapter{number:02}-{lang}.html"
                with self.subTest(page=name):
                    private_path = preview / name
                    private = release.Page(private_path)
                    _, panel = release.feedback_panel(name, lang)
                    self.assertIn(panel, private_path.read_text())
                    self.assertEqual(
                        sum(url.startswith(private_issues) for url in private.links), 2
                    )
                    public = release.Page(self.site / name)
                    self.assertFalse(
                        any(url.startswith(private_issues) for url in public.links)
                    )
                    self.assertIn("feedback-form", public.ids)
            with self.subTest(setup=lang):
                text = (self.site / f"chapter01-{lang}.html").read_text()
                setup = text.split("<h2>", 1)[1].split("cd pilot", 1)[0]
                self.assertIn(f'href="practice-{lang}.html"', setup)
                self.assertNotIn(
                    "repository folder" if lang == "en" else "저장소 폴더", setup
                )
                practice = release.Page(self.site / f"practice-{lang}.html")
                self.assertIn("pilot/Chapter01/First.lean", practice.links)

    def test_symlink_at_allowed_name(self):
        path = self.site / "index-en.html"
        copy = self.site.parent / "index-en.html"
        path.rename(copy)
        path.symlink_to(copy)
        with self.assertRaisesRegex(ValueError, "inventory.*index-en"):
            release.verify(self.site)

    def test_starter_inventory_disagrees_with_chapter(self):
        path = self.site / "chapter01-en.html"
        # The allowlist and practice index still contain a starter the chapter no longer offers.
        path.write_text(path.read_text().replace('id="C01-CALC"', 'id="retired"'))
        (self.site / "release.json").write_text(json.dumps(release.manifest(self.site)))
        with self.assertRaisesRegex(
            ValueError, "incomplete practice files for chapter01-en"
        ):
            release.verify(self.site)

    def test_unapproved_external_link(self):
        path = self.site / "chapter01-en.html"
        path.write_text(
            path.read_text().replace(
                "https://lean-lang.org/install/", "https://example.org/"
            )
        )
        with self.assertRaisesRegex(ValueError, "broken link.*example.org"):
            release.verify(self.site)

    def test_wrong_source_commit_with_unchanged_files(self):
        path = self.site / "release.json"
        metadata = json.loads(path.read_text())
        head = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip()
        self.assertEqual(metadata["source_commit"], head)
        metadata["source_commit"] = "0" * 40
        path.write_text(json.dumps(metadata))
        with self.assertRaisesRegex(ValueError, "manifest mismatch"):
            release.verify(self.site)

    def test_configured_public_feedback_destination(self):
        destination = "https://example.org/feedback"
        with patch.object(release, "PUBLIC_FEEDBACK_URL", destination):
            self.site = self.site.parent / "configured"
            self.render_site()
            release.verify(self.site)
            for lang in ("ko", "en"):
                page = release.Page(self.site / f"chapter01-{lang}.html")
                self.assertEqual(page.links.count(destination), 1)
