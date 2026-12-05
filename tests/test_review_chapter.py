import io
import json
import unittest
from contextlib import redirect_stderr
from datetime import date, timedelta
from pathlib import Path
from unittest.mock import patch

from tools.review_chapter import (
    chapter_sources,
    edit_options,
    exercise_packet,
    main,
    review,
)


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
            expected = {str(p) for folder in ("checks", "exercises", "answers")
                        for p in Path("pilot", folder, chapter).glob("*.lean")}
            self.assertEqual({p for p in paths if p.split("/")[1] in ("checks", "exercises", "answers")}, expected)
            self.assertFalse(any("17" in path for path in paths))

    def test_citations(self):
        lines = [("pilot/book/01/en.html", 8, "<p>text</p>"), ("pilot/book/01/ko.html", 9, "<p>원고</p>")]
        valid = {"evidence": 1, "corroboration": 2, "before": "text",
                 "proposal": "원고", "verification": "compare the two titles"}
        for changes in ({"evidence": 0}, {"evidence": 3}, {"corroboration": 1},
                        {"verification": " "}, {"proposal": "\t"}, {"before": "missing"},
                        {"proposal": "unsupported"}, {"before": "text", "proposal": "text"}):
            with (self.subTest(changes=changes),
                  patch("tools.review_chapter.urlopen", return_value=completion([valid | changes])),
                  self.assertRaises(ValueError)):
                review(lines)
        with patch("tools.review_chapter.urlopen", return_value=completion([valid])):
            self.assertEqual(review(lines)[0]["evidence"],
                             {"path": lines[0][0], "line": 8, "quote": "<p>text</p>"})

    def test_matching_lines_in_different_files_are_not_a_discrepancy(self):
        lines = [("pilot/book/01/en.html", 8, "<p>copy A B</p>"), ("pilot/book/01/ko.html", 9, "<p>copy A B</p>")]
        item = {"evidence": 1, "corroboration": 2, "before": "A", "proposal": "B",
                "verification": "compare the paths"}
        with (patch("tools.review_chapter.urlopen", return_value=completion([item])),
              self.assertRaises(ValueError)):
            review(lines)

    def test_packets_by_exercise(self):
        for number in range(1, 7):
            chapter = f"{number:02}"
            corpus = chapter_sources(chapter)
            for check in Path("pilot/checks", chapter).glob("*.lean"):
                packet = exercise_packet(corpus, check.stem)
                expected = {f"pilot/{folder}/{chapter}/{check.name}"
                            for folder in ("checks", "exercises", "answers")}
                for language in ("ko", "en"):
                    for folder in ("book", "hints"):
                        expected.add(f"pilot/{folder}/{chapter}/{language}.html")
                self.assertEqual({p for p, _, _ in packet}, expected)
                for path, number, text in packet:
                    self.assertEqual(Path(path).read_text().splitlines()[number - 1], text)

    def test_original_run_time_selects_same_key(self):
        start = date(2026, 12, 7)
        seen = set()
        rounds = max(len(list(folder.glob("*.lean"))) for folder in Path("pilot/exercises").iterdir())
        for week in range(6 * rounds):
            day = start + timedelta(weeks=week)
            args = ["review", "--scheduled-at", day.isoformat() + "T01:17:00Z", "--selection"]
            with (patch("sys.argv", args), patch("sys.stdout", new_callable=io.StringIO) as out):
                main()
                selection = dict(line.split("=", 1) for line in out.getvalue().splitlines())
            self.assertEqual(selection["chapter"], f"{week % 6 + 1:02}")
            manual = ["review", "--chapter", selection["chapter"], "--exercise", selection["exercise"], "--key"]
            with (patch("sys.argv", manual), patch("sys.stdout", new_callable=io.StringIO) as out):
                main()
                self.assertEqual(out.getvalue().strip(), selection["key"])
            seen.add(selection["exercise"])
        self.assertEqual(seen, {p.stem for p in Path("pilot/exercises").glob("*/*.lean")})

    def test_invalid_manual_exercise(self):
        for args in (["--chapter", "01", "--exercise", "C06-RESUME"],
                     ["--scheduled-at", "2026-12-07T01:17:00Z", "--exercise", "C01-CALC"]):
            with (patch("sys.argv", ["review", *args]), redirect_stderr(io.StringIO()),
                  self.assertRaises(SystemExit)):
                main()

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
        self.assertEqual(report["status"], "no_findings")

    def test_bilingual_correction_through_cli(self):
        lines = chapter_sources("05")
        path = "pilot/book/05/en.html"
        correct, incorrect = "exercises/05/C05-PROBE.lean", "exercises/05/C05-BROKEN.lean"
        damaged = [(p, n, text.replace(correct, incorrect) if p == path else text) for p, n, text in lines]
        packet = exercise_packet(damaged, "C05-PROBE")
        quotes = [(i, p) for i, (p, _, text) in enumerate(packet, 1) if "cp -n exercises" in text]
        (target, target_path), (witness, _) = quotes
        self.assertEqual(target_path, path)
        item = {"evidence": target, "corroboration": witness, "before": incorrect, "proposal": correct,
                "verification": "copy the named exercise in pilot/"}
        with (patch("tools.review_chapter.chapter_sources", return_value=damaged),
              patch("tools.review_chapter.urlopen", return_value=completion([item])),
              patch("sys.argv", ["review", "--chapter", "05", "--exercise", "C05-PROBE"]),
              patch("sys.stdout", new_callable=io.StringIO) as output):
            main()
            report = json.loads(output.getvalue())
        self.assertEqual(report["status"], "needs_human_review")
        self.assertEqual(report["findings"][0]["basis"], "starter_path_check")
        with (patch("tools.review_chapter.urlopen", return_value=completion([])),
              self.assertRaisesRegex(ValueError, "omitted verified")):
            review(packet)
        self.assertIn(incorrect, report["findings"][0]["evidence"]["quote"])
        with (patch("tools.review_chapter.urlopen", return_value=completion([item])),
              self.assertRaises(ValueError)):
            review(exercise_packet(lines, "C05-PROBE"))

    def test_proof_and_translation_options(self):
        starter = ("pilot/exercises/03/C03-WRAP.lean", 1, "theorem wraap : P := by")
        answer = ("pilot/answers/03/C03-WRAP.lean", 1, "theorem wrap : P := by")
        check = ("pilot/checks/03/C03-WRAP.lean", 1, "example : P := wrap")
        self.assertEqual(edit_options([starter, answer, check]), [(1, 2, "wraap", "wrap")])
        self.assertEqual(edit_options([starter, answer]), [])
        en = ("pilot/book/01/en.html", 1, "<p>Result: 2×3</p>")
        ko = ("pilot/book/01/ko.html", 1, "<p>결과: 3×2</p>")
        self.assertEqual(edit_options([en, ko]), [(1, 2, "2×3", "3×2"), (2, 1, "3×2", "2×3")])
        self.assertEqual(edit_options([en, ko, (ko[0], 2, "<p>추가 문단</p>")]), [])
        self.assertEqual(edit_options([en, (ko[0], 1, "<li>결과: 3×2</li>")]), [])
        self.assertEqual(edit_options([starter, answer, answer, check]), [])
        item = {"evidence": 2, "corroboration": 1, "before": "3×2", "proposal": "2×3",
                "verification": "Compare the result with the evaluated shape."}
        with patch("tools.review_chapter.urlopen", return_value=completion([item])):
            self.assertEqual(review([en, ko])[0]["proposal"], "2×3")
        with (patch("tools.review_chapter.urlopen", return_value=completion([item | {"before": "2"}])),
              self.assertRaises(ValueError)):
            review([en, ko])

    def test_empty_and_truncated(self):
        for invalid in ({}, [1, 2]):
            with (patch("tools.review_chapter.urlopen", return_value=completion(invalid)),
                  self.assertRaises(ValueError)):
                review([])
        with patch("tools.review_chapter.urlopen", return_value=completion([])):
            self.assertEqual(review([]), [])
        with (patch("tools.review_chapter.urlopen", return_value=completion([], "length")),
              self.assertRaisesRegex(ValueError, "incomplete inference")):
            review([])
