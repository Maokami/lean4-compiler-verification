import io
import json
import unittest
from unittest.mock import patch

from tools.review_chapter import chapter_sources, main, review


def completion(findings, reason="stop"):
    message = {"content": json.dumps({"findings": findings})}
    return io.BytesIO(json.dumps({"choices": [{"finish_reason": reason,
                                               "message": message}]}).encode())


class ChapterReviewTest(unittest.TestCase):
    def test_scope(self):
        for number in range(1, 7):
            chapter = f"{number:02}"
            paths = {p for p, _, _ in chapter_sources(chapter)}
            self.assertIn(f"pilot/Chapter{chapter}/Core.lean", paths)
            for language in ("ko", "en"):
                self.assertIn(f"pilot/book/{chapter}/{language}.html", paths)
                self.assertIn(f"pilot/hints/{chapter}/{language}.html", paths)
            self.assertFalse(any("17" in path for path in paths))

    def test_citations(self):
        lines = [("pilot/book/01/en.html", 8, "text"), ("pilot/book/01/ko.html", 9, "원고")]
        for index in (0, 1, 2, 3):
            item = {"evidence": index, "corroboration": 1, "proposal": "fix", "verification": "check"}
            with self.subTest(index=index), patch("tools.review_chapter.urlopen",
                                                  return_value=completion([item])):
                if index in (0, 3):
                    with self.assertRaisesRegex(ValueError, "outside chapter"):
                        review(lines)
                else:
                    path, number, quote = lines[index - 1]
                    self.assertEqual(review(lines)[0]["evidence"],
                                     {"path": path, "line": number, "quote": quote})

    def test_report_records_key_and_revision(self):
        with (patch("sys.argv", ["review", "--chapter", "06", "--key"]),
              patch("sys.stdout", new_callable=io.StringIO) as output):
            main()
            key = output.getvalue().strip()
        with (patch("sys.argv", ["review", "--chapter", "06"]),
              patch("tools.review_chapter.review", return_value=[]),
              patch("sys.stdout", new_callable=io.StringIO) as output):
            main()
            report = json.loads(output.getvalue())
        self.assertEqual(report["key"], key)
        self.assertEqual(report["chapter"], "06")
        self.assertRegex(report["sha"], r"^[a-f0-9]{40}$")
        self.assertEqual(report["findings"], [])

    def test_empty_and_truncated(self):
        with patch("tools.review_chapter.urlopen", return_value=completion([])):
            self.assertEqual(review([]), [])
        with (patch("tools.review_chapter.urlopen", return_value=completion([], "length")),
              self.assertRaisesRegex(ValueError, "incomplete inference")):
            review([])
