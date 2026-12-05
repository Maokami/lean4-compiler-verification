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


class ReviewVerificationTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "book"
        subprocess.run(["git", "clone", "-q", "--no-hardlinks", ".", self.root], check=True)
        shutil.copy("tools/review_chapter.py", self.root / "tools/review_chapter.py")
        self.stub = Path(temp.name) / "model"
        self.stub.mkdir()
        (self.stub / "sitecustomize.py").write_text(STUB)
        self.book = self.root / "pilot/book/05/en.html"
        self.original = self.book.read_text()
        self.source = "exercises/05/C05-PROBE.lean"
        self.starter = self.root / "pilot/exercises/03/C03-WRAP.lean"
        self.checker = self.root / "pilot/checks/03/C03-WRAP.lean"

    def run_cli(self, exercise):
        result = subprocess.run(
            [sys.executable, "tools/review_chapter.py", "--chapter", exercise[1:3], "--exercise", exercise],
            cwd=self.root, env=dict(os.environ, PYTHONPATH=str(self.stub)),
            text=True, capture_output=True, check=True)
        return json.loads(result.stdout)

    def verify(self, finding):
        return subprocess.run(["sh", "-c", finding["verification"]], cwd=self.root, check=False).returncode

    def test_solution_tactic_citations_follow_the_paragraph(self):
        en = self.root / "pilot/solutions/02/en.html"
        ko = self.root / "pilot/solutions/02/ko.html"
        original, witness = en.read_text(), ko.read_text()
        token = "&lt;;&gt;"
        for before_code, after_open, ko_break in (("", "", ""), ("\n", "", ""),
                                                  ("", "\n", "\n"), ("\n", "\n", "\n")):
            with self.subTest(before_code=before_code, after_open=after_open, ko_break=ko_break):
                en_text = original.replace("<code>" + token,
                                           before_code + "<code>" + after_open + "TYPO_TACTIC")
                ko_text = witness.replace("<code>", ko_break + "<code>")
                en.write_text(en_text)
                ko.write_text(ko_text)
                report = self.run_cli("C02-WORKSHOP")
                source = (self.root / "model-input.txt").read_text()
                self.assertIn("TYPO_TACTIC", source)
                self.assertIn(token, source)
                option = json.loads(source)["options"][0]
                context = option["target"].get("context", option["target"]["text"])
                self.assertIn("Once route computes", context)
                self.assertIn("every resulting goal", context)
                finding, = report["findings"]
                self.assertEqual((finding["before"], finding["proposal"]), ("TYPO_TACTIC", token))
                for key, path, text, literal in (("evidence", en, en_text, "TYPO_TACTIC"),
                                                 ("corroboration", ko, ko_text, token)):
                    number, quote = next((i, line) for i, line in enumerate(text.splitlines(), 1) if literal in line)
                    self.assertEqual(finding[key], {"path": str(path.relative_to(self.root)),
                                                     "line": number, "quote": quote})
                self.assertEqual(self.verify(finding), 1)
                en.write_text(en_text.replace("TYPO_TACTIC", token))
                self.assertEqual(self.verify(finding), 0)
                ko.write_text(ko_text.replace(token, "CHANGED"))
                self.assertEqual(self.verify(finding), 1)

    def test_edit_changes_code_at_its_cited_position(self):
        en = self.root / "pilot/solutions/02/en.html"
        ko = self.root / "pilot/solutions/02/ko.html"
        manuscript = en.read_text().replace(
            "<p>Once route", "<p>TYPO_TACTIC is a placeholder.</p><p>Once route").replace(
            "<code>&lt;;&gt;</code>", "<code>TYPO_TACTIC</code>")
        en.write_text(manuscript)
        ko.write_text(ko.read_text().replace("<p>route가", "<p>편집 표시.</p>\n<p>route가"))
        finding, = self.run_cli("C02-WORKSHOP")["findings"]
        en.write_text(manuscript.replace("TYPO_TACTIC", "&lt;;&gt;", 1))
        self.assertEqual(self.verify(finding), 1)
        en.write_text(manuscript.replace("<code>TYPO_TACTIC", "<code>&lt;;&gt;"))
        self.assertEqual(self.verify(finding), 0)

    def test_nbsp_in_lean_tactic_is_cited_and_repaired_verbatim(self):
        en = self.root / "pilot/book/02/en.html"
        ko = self.root / "pilot/book/02/ko.html"
        original, witness = en.read_text(), ko.read_text()
        code = "<code>intro x</code>"
        for broken in ("\u00a0intro x", "intro\u00a0x", "intro x\u00a0", "\u00a0"):
            # Also put the token on its own line, after collapsible indentation.
            for opening, closing in (("", ""), ("\n \t", "\n")):
                with self.subTest(broken=ascii(broken), opening=opening):
                    en_text = original.replace(code, f"<code>{opening}{broken}{closing}</code>")
                    ko_text = witness.replace(code, f"<code>{opening}intro x{closing}</code>")
                    en.write_text(en_text)
                    ko.write_text(ko_text)
                    report = self.run_cli("C02-WORKSHOP")
                    self.assertEqual(report["status"], "needs_human_review")
                    finding, = report["findings"]
                    self.assertEqual((finding["before"], finding["proposal"]), (broken, "intro x"))
                    for field, path, literal in (("evidence", en, broken), ("corroboration", ko, "intro x")):
                        lines = path.read_text().splitlines()
                        number = 60 if opening else 59
                        self.assertIn(literal, lines[number - 1])
                        self.assertEqual(finding[field], {"path": str(path.relative_to(self.root)),
                                                          "line": number, "quote": lines[number - 1]})
                    self.assertEqual(self.verify(finding), 1)
                    en.write_text(en_text.replace(broken, "intro x"))
                    self.assertEqual(self.verify(finding), 0)
                    ko.write_text(ko_text.replace("intro x", "intro y"))
                    self.assertEqual(self.verify(finding), 1)

    def test_multiline_code_uses_the_verbatim_range(self):
        en = self.root / "pilot/solutions/02/en.html"
        ko = self.root / "pilot/solutions/02/ko.html"
        wrong, right = "bad  tactic\n  \nargument", "good\n  tactic"
        source = en.read_text().replace("&lt;;&gt;", wrong)
        witness = ko.read_text().replace("&lt;;&gt;", right)
        en.write_text(source)
        ko.write_text(witness)
        finding, = self.run_cli("C02-WORKSHOP")["findings"]
        self.assertEqual((finding["before"], finding["proposal"]), (wrong, right))
        for field, text in (("evidence", source), ("corroboration", witness)):
            citation = finding[field]
            self.assertEqual(citation["quote"], "\n".join(text.splitlines()[citation["line"] - 1:citation["end_line"]]))
        self.assertEqual(self.verify(finding), 1)
        en.write_text(source.replace(wrong, right))
        self.assertEqual(self.verify(finding), 0)
        ko.write_text(witness.replace(right, "good\n  different"))
        self.assertEqual(self.verify(finding), 1)

    def test_interface_includes_the_continuation_of_a_clean_solution(self):
        en = self.root / "pilot/solutions/02/en.html"
        en.write_text(en.read_text().replace(" <code>&lt;;&gt;", "\n<code>&lt;;&gt;"))
        self.assertEqual(self.run_cli("C02-WORKSHOP")["status"], "no_findings")
        source = (self.root / "model-input.txt").read_text()
        self.assertIn("applies the next tactic", source)

    def test_key_tracks_only_the_selected_solution_section(self):
        # Use the working manuscript as well when running the tests before committing a merge.
        shutil.copytree("pilot/solutions/05", self.root / "pilot/solutions/05", dirs_exist_ok=True)
        solution = self.root / "pilot/solutions/05/ko.html"
        original = solution.read_text()

        def key():
            return subprocess.check_output(
                [sys.executable, "tools/review_chapter.py", "--chapter", "05", "--exercise", "C05-PROBE", "--key"],
                cwd=self.root, text=True).strip()

        baseline = key()
        for section, changed in (("C05_PROBE", True), ("C05_TRANSFER", False)):
            marker = "{{" + section + "}}"
            self.assertEqual(original.count(marker), 1)
            solution.write_text(original.replace(marker, "{{BROKEN}}"))
            self.assertEqual(key() != baseline, changed, section)

    def test_copy_source_collides_with_command(self):
        broken = self.original.replace("cp -n " + self.source, "cp -n cp")
        self.book.write_text(broken)
        finding, = self.run_cli("C05-PROBE")["findings"]
        before = self.verify(finding)
        self.book.write_text(self.original)
        corrected = self.verify(finding)
        self.book.write_text(broken.replace("cp -n cp", self.source + " -n cp"))
        self.assertEqual((before, corrected, self.verify(finding)), (1, 0, 1))
        for original_line, exit_code in (
                ("cp -n ./" + self.source + " MyC05Probe.lean", 0),
                ("cp -n " + self.source + "/ MyC05Probe.lean", 1),
                ("cp -n " + self.source + " Wrong.lean", 1),
                ("cp -n cp " + self.source, 1)):
            with self.subTest(line=original_line):
                self.book.write_text(broken.replace("cp -n cp MyC05Probe.lean", original_line))
                self.assertEqual(self.verify(finding), exit_code)

    def test_relative_copy_source(self):
        for source in (self.source, "./" + self.source):
            with self.subTest(source=source):
                self.book.write_text(self.original.replace("cp -n " + self.source, "cp -n " + source))
                self.assertTrue((self.root / "pilot" / source).samefile(self.root / "pilot" / self.source))
                report = self.run_cli("C05-PROBE")
                self.assertEqual((report["status"], report["findings"]), ("no_findings", []))

    def test_checker_reference_at_review_and_after_edit(self):
        original = self.starter.read_text()
        typo = original.replace("theorem eval_wrap", "theorem eval_warp")
        self.starter.write_text(typo)
        finding, = self.run_cli("C03-WRAP")["findings"]
        self.assertEqual(finding["proposal"], "eval_wrap")
        self.assertEqual(self.verify(finding), 1)
        self.starter.write_text(original)
        self.assertEqual(self.verify(finding), 0)
        for inactive in ("-- eval_wrap\nexample : True := True.intro",
                         '/- /- nested -/\n#print axioms eval_wrap\n-/\n#check "eval_wrap"',
                         '#check r#"a "quoted" eval_wrap"#',
                         '#check "a \\"quote\\" eval_wrap"',
                         '#check eval_wrap_extra'):
            with self.subTest(inactive=inactive):
                self.checker.write_text(inactive + "\n")
                self.starter.write_text(typo)
                report = self.run_cli("C03-WRAP")
                self.starter.write_text(original)
                self.assertEqual((report["status"], self.verify(finding)), ("no_findings", 1))
