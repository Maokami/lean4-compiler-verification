"""Run the public reviewer and its emitted commands in a copy of the book."""
import json
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

STUB = """
import io, json, urllib.request
from pathlib import Path
def complete(request, **kwargs):
    source = json.loads(request.data)["messages"][1]["content"]
    Path("model-input.txt").write_text(source)
    options = json.loads(source)["options"] if source.startswith("{") else []
    findings = [dict(options[0]["edit"], verification="Check the cited source.")] if options else []
    message = {"content": json.dumps({"findings": findings})}
    return io.BytesIO(json.dumps({"choices": [{"finish_reason": "stop", "message": message}]}).encode())
urllib.request.urlopen = complete
"""
# The working tree, including manuscripts that are not committed yet.
COPIED = ("tools/review_chapter.py", "verso/book_lean.py", "verso/ToyJaxBook",
          "pilot/exercises", "pilot/checks", ".github/workflows/maintenance.yml")


class ReviewVerificationTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "book"
        for path in COPIED:
            source, dest = Path(path), self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            if source.is_dir():
                shutil.copytree(source, dest)
            else:
                shutil.copy(source, dest)
        git = ["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid"]
        subprocess.run([*git, "init", "-q"], cwd=self.root, check=True)
        subprocess.run([*git, "add", "-A"], cwd=self.root, check=True)
        subprocess.run([*git, "commit", "-qm", "fixture"], cwd=self.root, check=True)
        self.stub = Path(temp.name) / "model"
        self.stub.mkdir()
        (self.stub / "sitecustomize.py").write_text(STUB)
        self.en = self.root / "verso/ToyJaxBook/Ch01.lean"
        self.ko = self.root / "verso/ToyJaxBook/Translations/Ch01.lean"
        self.original = self.en.read_text()
        self.witness = self.ko.read_text()
        self.source = "exercises/01/C01-CALC.lean"
        self.starter = self.root / "pilot/exercises/01/C01-GOAL.lean"
        self.checker = self.root / "pilot/checks/01/C01-GOAL.lean"

    def run_cli(self, exercise):
        result = subprocess.run(
            [sys.executable, "tools/review_chapter.py", "--chapter", exercise[1:3], "--exercise", exercise],
            cwd=self.root, env=dict(os.environ, PYTHONPATH=str(self.stub)),
            text=True, capture_output=True, check=True)
        return json.loads(result.stdout)

    def key(self, exercise):
        return subprocess.check_output(
            [sys.executable, "tools/review_chapter.py", "--chapter", exercise[1:3], "--exercise", exercise, "--key"],
            cwd=self.root, text=True).strip()

    def verify(self, finding):
        return subprocess.run(["sh", "-c", finding["verification"]], cwd=self.root, check=False).returncode

    def test_inline_code_citation_and_repair(self):
        code = "`transpose_twice`"
        hint = " applies to every matrix. To which matrix"
        self.assertEqual(self.original.count(code + hint), 1)
        en_text = self.original.replace(code + hint, "`TYPO_TACTIC`" + hint)
        self.en.write_text(en_text)
        report = self.run_cli("C01-GOAL")
        self.assertEqual(report["status"], "needs_human_review")
        option = json.loads((self.root / "model-input.txt").read_text())["options"][0]
        self.assertIn("applies to every matrix", option["target"]["text"])
        finding, = report["findings"]
        self.assertEqual((finding["before"], finding["proposal"]), ("TYPO_TACTIC", "transpose_twice"))
        for field, path, text, literal in (("evidence", self.en, en_text, "`TYPO_TACTIC`" + hint),
                                           ("corroboration", self.ko, self.witness, code + "는 모든 행렬에 쓸")):
            number, quote = next((i, line) for i, line in enumerate(text.splitlines(), 1) if literal in line)
            self.assertEqual(finding[field], {"path": str(path.relative_to(self.root)),
                                              "line": number, "quote": quote})
        self.assertEqual(self.verify(finding), 1)
        self.en.write_text(self.original)
        self.assertEqual(self.verify(finding), 0)
        self.ko.write_text(self.witness.replace(code, "`CHANGED`"))
        self.assertEqual(self.verify(finding), 1)

    def test_edit_changes_code_at_its_cited_position(self):
        # The typo also appears as plain text earlier on the line; only the cited code changes.
        line = "`transpose_twice` applies to every matrix."
        typo = "TYPO is a placeholder. `TYPO` applies to every matrix."
        self.assertEqual(self.original.count(line), 1)
        self.en.write_text(self.original.replace(line, typo))
        finding, = self.run_cli("C01-GOAL")["findings"]
        self.assertEqual((finding["before"], finding["proposal"]), ("TYPO", "transpose_twice"))
        self.en.write_text(self.original.replace(line, typo.replace("TYPO", "transpose_twice", 1)))
        self.assertEqual(self.verify(finding), 1)
        self.en.write_text(self.original.replace(line, typo.replace("`TYPO`", "`transpose_twice`")))
        self.assertEqual(self.verify(finding), 0)

    def test_multiline_code_uses_the_verbatim_range(self):
        wrong, right = "bad\n  tactic", "good tactic"
        hint, korean = "`transpose_twice` applies to every", "`transpose_twice`는 모든 행렬에 쓸"
        self.assertEqual((self.original.count(hint), self.witness.count(korean)), (1, 1))
        source = self.original.replace(hint, f"`{wrong}` applies to every")
        witness = self.witness.replace(korean, f"`{right}`는 모든 행렬에 쓸")
        self.en.write_text(source)
        self.ko.write_text(witness)
        finding, = self.run_cli("C01-GOAL")["findings"]
        self.assertEqual((finding["before"], finding["proposal"]), (wrong, right))
        citation = finding["evidence"]
        self.assertEqual(citation["quote"], "\n".join(source.splitlines()[citation["line"] - 1:citation["end_line"]]))
        self.assertEqual(self.verify(finding), 1)
        self.en.write_text(source.replace(wrong, right))
        self.assertEqual(self.verify(finding), 0)
        self.ko.write_text(witness.replace(right, "good different"))
        self.assertEqual(self.verify(finding), 1)

    def test_command_line_differences_are_cited_verbatim(self):
        command = "python3 check_exercise.py C01-GOAL MyC01Goal.lean"
        self.assertEqual(self.witness.count(command), 1)
        self.ko.write_text(self.witness.replace(command, "python3 check_exercise.py C01-GOAX MyC01Goal.lean"))
        finding, = self.run_cli("C01-GOAL")["findings"]
        self.assertEqual({finding["evidence"]["path"], finding["corroboration"]["path"]},
                         {"verso/ToyJaxBook/Ch01.lean", "verso/ToyJaxBook/Translations/Ch01.lean"})
        self.assertEqual(self.verify(finding), 1)
        fixed = (self.root / finding["evidence"]["path"]).read_text().replace(finding["before"], finding["proposal"])
        (self.root / finding["evidence"]["path"]).write_text(fixed)
        self.assertEqual(self.verify(finding), 0)

    def test_interface_review_reads_hints_commands_and_solution(self):
        self.assertEqual(self.run_cli("C01-GOAL")["status"], "no_findings")
        source = (self.root / "model-input.txt").read_text()
        for text in ("Hint: `transpose_twice` applies to every matrix", "힌트: `transpose_twice`는 모든 행렬에", "cp -n exercises/01/C01-GOAL.lean",
                     "python3 check_exercise.py C01-GOAL", "theorem transpose_three (m : Matrix) :",
                     "pilot/checks/01/C01-GOAL.lean", "The first two transpositions on the left"):
            self.assertIn(text, source)
        for text in ("C01-VALUE", "end Chapter01", "%%%"):
            self.assertNotIn(text, source)

    def test_key_tracks_only_the_selected_sections(self):
        baseline = self.key("C01-CALC")
        for old, new, changed in (
                ("so it has the single row", "so it has one row", True),                     # sol-C01-CALC
                ("What is the shape of its transpose", "What shape has its transpose", True),  # C01-CALC hint
                ("The first two transpositions on the left", "The first two on the left", False),  # sol-C01-GOAL
                ("once to obtain a statement about expressions", "once to get a statement about expressions", False)):  # C01-VALUE
            with self.subTest(old=old):
                self.assertEqual(self.original.count(old), 1)
                self.en.write_text(self.original.replace(old, new))
                self.assertEqual(self.key("C01-CALC") != baseline, changed)
        self.en.write_text(self.original)
        check = self.root / "pilot/checks/01/C01-CALC.lean"
        check.write_text(check.read_text() + "\n#print axioms column\n")
        self.assertNotEqual(self.key("C01-CALC"), baseline)

    def test_copy_source_collides_with_command(self):
        broken = self.original.replace("cp -n " + self.source, "cp -n cp")
        self.en.write_text(broken)
        finding, = self.run_cli("C01-CALC")["findings"]
        before = self.verify(finding)
        self.en.write_text(self.original)
        corrected = self.verify(finding)
        self.en.write_text(broken.replace("cp -n cp", self.source + " -n cp"))
        self.assertEqual((before, corrected, self.verify(finding)), (1, 0, 1))
        for original_line, exit_code in (
                ("cp -n ./" + self.source + " MyC01Calc.lean", 0),
                ("cp -n " + self.source + "/ MyC01Calc.lean", 1),
                ("cp -n " + self.source + " Wrong.lean", 1),
                ("cp -n cp " + self.source, 1)):
            with self.subTest(line=original_line):
                self.en.write_text(broken.replace("cp -n cp MyC01Calc.lean", original_line))
                self.assertEqual(self.verify(finding), exit_code)

    def test_relative_copy_source(self):
        for source in (self.source, "./" + self.source):
            with self.subTest(source=source):
                self.en.write_text(self.original.replace("cp -n " + self.source, "cp -n " + source))
                self.ko.write_text(self.witness.replace("cp -n " + self.source, "cp -n " + source))
                self.assertTrue((self.root / "pilot" / source).samefile(self.root / "pilot" / self.source))
                report = self.run_cli("C01-CALC")
                self.assertEqual((report["status"], report["findings"]), ("no_findings", []))

    def test_checker_reference_at_review_and_after_edit(self):
        original = self.starter.read_text()
        typo = original.replace("theorem transpose_three", "theorem transpose_thre")
        self.starter.write_text(typo)
        finding, = self.run_cli("C01-GOAL")["findings"]
        self.assertEqual(finding["proposal"], "transpose_three")
        self.assertEqual(self.verify(finding), 1)
        self.starter.write_text(original)
        self.assertEqual(self.verify(finding), 0)
        for inactive in ("-- transpose_three\nexample : True := True.intro",
                         '/- /- nested -/\n#print axioms transpose_three\n-/\n#check "transpose_three"',
                         '#check r#"a "quoted" transpose_three"#',
                         '#check "a \\"quote\\" transpose_three"',
                         '#check transpose_three_extra'):
            with self.subTest(inactive=inactive):
                self.checker.write_text(inactive + "\n")
                self.starter.write_text(typo)
                report = self.run_cli("C01-GOAL")
                self.starter.write_text(original)
                self.assertEqual((report["status"], self.verify(finding)), ("no_findings", 1))
