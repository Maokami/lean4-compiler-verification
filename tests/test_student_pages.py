"""Check the reading route that a first-time learner sees in the checkout."""
from html import unescape
from pathlib import Path
import re
import unittest

PILOT = Path(__file__).resolve().parents[1] / "pilot"


class StudentPagesTest(unittest.TestCase):
    def test_reading_route(self):
        index = (PILOT / "README.md").read_text()
        for chapter in range(1, 7):
            number = f"{chapter:02}"
            for lang in ("ko", "en"):
                path = PILOT / f"render/chapter{number}-{lang}.html"
                with self.subTest(page=path.name):
                    self.assertIn(f"({path.relative_to(PILOT)})", index)
                    body = unescape(path.read_text())
                    for answer in sorted((PILOT / "answers" / number).glob("*.lean")):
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
