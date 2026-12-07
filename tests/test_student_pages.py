"""Check the reading route that a first-time learner sees in the checkout."""
import re
import tempfile
import unittest
from html import unescape
from pathlib import Path

from render_pages import render_pages

PILOT = Path(__file__).resolve().parents[1] / "pilot"


class StudentPagesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.preview = Path(temp.name)
        render_pages(cls.preview)

    def test_parcel_solution_tactics_stay_in_the_solution(self):
        solution = (PILOT.parent / "book/answers/02/C02-WORKSHOP.lean").read_text()
        proof = solution.split(":= by", 1)[1].strip()
        for lang in ("ko", "en"):
            with self.subTest(lang=lang):
                student = unescape((self.preview / f"chapter02-{lang}.html").read_text())
                explanation = unescape((self.preview / f"solutions02-{lang}.html").read_text())
                self.assertNotIn(proof, student)
                self.assertIn(proof, explanation)

    def test_reading_route(self):
        index = (PILOT / "README.md").read_text()
        for chapter in range(1, 7):
            number = f"{chapter:02}"
            for lang in ("ko", "en"):
                path = self.preview / f"chapter{number}-{lang}.html"
                with self.subTest(page=path.name):
                    self.assertIn(f"(https://maokami.github.io/lean4-compiler-verification-public/{path.name})", index)
                    body = unescape(path.read_text())
                    for answer in sorted((PILOT.parent / "book/answers" / number).glob("*.lean")):
                        exercise = answer.stem
                        self.assertNotIn(answer.read_text().strip(), body)
                        self.assertNotIn(f'id="hint-{exercise}"', body)
                        self.assertIn(f"cp -n exercises/{number}/{exercise}.lean ", body)
                    for link in re.findall(r' href="([^"]+)"', body):
                        if link.startswith("https://"):
                            continue
                        filename, _, anchor = link.partition("#")
                        destination = (path.parent / filename).read_text() if filename else body
                        if anchor:
                            self.assertIn(f'id="{anchor}"', destination)
