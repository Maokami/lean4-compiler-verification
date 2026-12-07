import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import redesign


class RenderTest(unittest.TestCase):
    def test_quotes_resolve_and_page_is_complete(self):
        with tempfile.TemporaryDirectory() as work:
            out = redesign.render(Path(work) / "pages")
            page = (out / "redesign-chapter03-ko.html").read_text()
            for leftover in ("{{", "[[rule", "$"):
                self.assertNotIn(leftover, page)
            self.assertIn("def Equiv", page)
            self.assertIn('href="sheets/Exercise.html"', page)
            for kind in ("sheets", "answers"):
                for name in redesign.SHEETS:
                    self.assertTrue((out / kind / f"{name}.html").exists())

    def test_unknown_quote_is_rejected(self):
        with self.assertRaises(redesign.RedesignError):
            redesign.render_body("<p>{{missing}}</p>", {"present": "x"})

    def test_numbers_match_manuscript(self):
        source = (redesign.CH03 / "ko.html").read_text()
        self.assertGreater(redesign.numbers(source), 10)
        with self.assertRaises(redesign.RedesignError):
            redesign.numbers(source.replace("[−1, 0, 1], [2, 3, 4]", "[−1, 0, 1], [2, 3, 5]"))

    def test_numbering_order(self):
        source = (redesign.CH03 / "ko.html").read_text()
        redesign.check_numbering(source)
        with self.assertRaises(redesign.RedesignError):
            redesign.check_numbering(source.replace("<strong>정리 3.4 ", "<strong>정리 3.5 "))


class SheetTest(unittest.TestCase):
    def read(self, kind, name):
        return (redesign.CH03 / kind / f"{name}.lean").read_text()

    def test_sheets_check(self):
        for name in redesign.SHEETS:
            replaced, slots, _ = redesign.check_sheet(name)
            self.assertEqual(replaced, slots)

    def test_wrong_answer_is_rejected(self):
        answer = self.read("answers", "Exercise").replace(
            "def ex1aAnswer : Expr := .var \"x\"", "def ex1aAnswer : Expr := .var \"y\"")
        with self.assertRaises(redesign.RedesignError):
            redesign.check_sheet("Exercise", answer=answer)

    def test_answer_that_edits_the_statement_is_rejected(self):
        answer = self.read("answers", "Homework").replace(
            "theorem opt_idem (e : Expr) : opt (opt e) = opt e", "theorem opt_idem (e : Expr) : True")
        with self.assertRaises(redesign.RedesignError):
            redesign.check_sheet("Homework", answer=answer)

    def test_answer_with_sorry_is_rejected(self):
        answer = self.read("answers", "Homework").replace("exact ih\n", "sorry\n", 1)
        with self.assertRaises(redesign.RedesignError):
            redesign.check_sheet("Homework", answer=answer)


if __name__ == "__main__":
    unittest.main()
