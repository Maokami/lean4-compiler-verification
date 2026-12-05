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
def complete(request, **kwargs):
    source = json.loads(request.data)["messages"][1]["content"]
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
