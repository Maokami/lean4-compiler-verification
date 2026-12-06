import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import release_site as release


class ReleaseTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.site = Path(temp.name) / "book"
        shutil.copytree(ROOT / "pilot/render", self.site)
        release.finish(self.site)

    def test_routes_and_manifest(self):
        release.verify(self.site)
        self.assertIn("index-en.html", (self.site / "index.html").read_text())
        self.assertIn(
            "pilot/exercises/01/C01-CALC.lean",
            (self.site / "practice-ko.html").read_text(),
        )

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
