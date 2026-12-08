import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import redesign

CH3 = redesign.chapter(3)


class RenderTest(unittest.TestCase):
    def test_quotes_resolve_and_page_is_complete(self):
        with tempfile.TemporaryDirectory() as work:
            out = redesign.render(Path(work) / "pages", numbers=[3])
            page = (out / "ch03" / "ko.html").read_text()
            for leftover in ("{{", "[[rule", "$"):
                self.assertNotIn(leftover, page)
            self.assertIn("def Equiv", page)
            self.assertIn("증명은 Redesign03/Companion.lean", page)
            self.assertIn('class="tw"', page)
            self.assertIn('href="sheets/Exercise.html"', page)
            self.assertIn('href="../index.html"', page)
            self.assertIn('href="ch03/ko.html"', (out / "index.html").read_text())
            for kind in ("sheets", "answers"):
                for name in CH3.sheets:
                    self.assertTrue((out / "ch03" / kind / f"{name}.html").exists())

    def test_sheet_pages_wrap_code_and_split_prose(self):
        lean = "/-! ## 문항 1\n\n설명 `x`\n-/\n\ndef a : Nat := 1\n"
        body = redesign.sheet_body(lean)
        self.assertIn("<h2>문항 1</h2>", body)
        self.assertIn("<pre><code>def a : Nat := 1</code></pre>", body)

    def test_statement_quote_elides_the_proof(self):
        body = redesign.render_body("{{t|stmt}}", {"t": "theorem t : P := by\n  long proof"})
        self.assertIn("증명은 Redesign03/Companion.lean", body)
        self.assertNotIn("long proof", body)

    def test_entity_inside_math_is_rejected(self):
        with self.assertRaises(redesign.RedesignError):
            redesign.render_body("<p>$0≤j&lt;r$</p>", {})
        self.assertIn("0≤j&lt;r", redesign.render_body("<p>$0≤j<r$</p>", {}))

    def test_unknown_quote_is_rejected(self):
        with self.assertRaises(redesign.RedesignError):
            redesign.render_body("<p>{{missing}}</p>", {"present": "x"})

    def test_numbers_match_manuscript(self):
        source = CH3.source()
        self.assertGreater(CH3.numbers(source), 10)
        with self.assertRaises(redesign.RedesignError):
            CH3.numbers(source.replace("[−1, 0, 1], [2, 3, 4]", "[−1, 0, 1], [2, 3, 5]"))

    def test_numbering_order(self):
        source = CH3.source()
        redesign.check_numbering(source, CH3)
        with self.assertRaises(redesign.RedesignError):
            redesign.check_numbering(source.replace("<strong>정리 3.4 ", "<strong>정리 3.5 "), CH3)

    def test_declaration_quote_reads_pilot(self):
        body = redesign.render_body("{{decl:pilot/Chapter02/Core.lean#eval}}", {})
        self.assertIn("def eval (ρ : Env) : Expr → Except EvalError Matrix", body)
        self.assertIn("addMatrices left right", body)
        self.assertNotIn("def inputs", body)
        stmt = redesign.render_body("{{decl:pilot/Chapter05/Core.lean#run_append|stmt}}", {})
        self.assertIn("증명은 pilot/Chapter05/Core.lean", stmt)
        with self.assertRaises(redesign.RedesignError):
            redesign.render_body("{{decl:pilot/Chapter02/Core.lean#missing}}", {})

    def test_cross_reference_to_unnumbered_statement_is_rejected(self):
        unresolved = redesign.check_references([CH3])
        self.assertIn("정리 2.2", unresolved)

        class Fake:
            number, numbered = 4, ["정리 4.3"]

            def source(self):
                return "<p>정리 3.9에 따라</p>"
        with self.assertRaises(redesign.RedesignError):
            redesign.check_references([CH3, Fake()])


class SquareShapeTest(unittest.TestCase):
    def test_numbers_cover_the_256_shape_pairs(self):
        # 256 shape pairs: 16 successes, 12 equal errors, 228 different errors (checked inside numbers)
        CH3.numbers(CH3.source())


def lean_built():
    """True when every chapter library has been built (tools/redesign.py verify or lake build in redesign/).

    `sh tools/verify.sh --automation-only` runs the unit tests without any Lean build; the sheet tests
    need Lean and are skipped there. The full verification builds the libraries first.
    """
    build = redesign.ROOT / ".lake" / "build" / "lib" / "lean"
    return all((build / f"{ch.module}.olean").exists() for ch in redesign.chapters())


@unittest.skipUnless(lean_built(), "redesign/ Lean libraries are not built (automation-only run)")
class SheetTest(unittest.TestCase):
    def read(self, kind, name):
        return (CH3.dir / kind / f"{name}.lean").read_text()

    def test_sheets_check(self):
        for name in CH3.sheets:
            replaced, slots, _ = redesign.check_sheet(CH3, name)
            self.assertEqual(replaced, slots)

    def test_wrong_answer_is_rejected(self):
        answer = self.read("answers", "Exercise").replace(
            "def ex1aAnswer : Expr := .var \"x\"", "def ex1aAnswer : Expr := .var \"y\"")
        with self.assertRaises(redesign.RedesignError):
            redesign.check_sheet(CH3, "Exercise", answer=answer)

    def test_answer_that_edits_the_statement_is_rejected(self):
        answer = self.read("answers", "Homework").replace(
            "theorem opt_idem (e : Expr) : opt (opt e) = opt e", "theorem opt_idem (e : Expr) : True")
        with self.assertRaises(redesign.RedesignError):
            redesign.check_sheet(CH3, "Homework", answer=answer)

    def test_answer_with_sorry_is_rejected(self):
        answer = self.read("answers", "Homework").replace("exact ih\n", "sorry\n", 1)
        with self.assertRaises(redesign.RedesignError):
            redesign.check_sheet(CH3, "Homework", answer=answer)


if __name__ == "__main__":
    unittest.main()
