import io
import json
import re
import shutil
import subprocess
import unittest
from contextlib import redirect_stderr
from datetime import date, timedelta
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tools.review_chapter import (
    chapter_sources,
    edit_options,
    exercise_packet,
    interface_prompt,
    main,
    review,
    starter_path_edits,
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
                self.assertIn(f"book/chapters/{chapter}/{language}.html", paths)
                self.assertIn(f"book/hints/{chapter}/{language}.html", paths)
                self.assertIn(f"book/solutions/{chapter}/{language}.html", paths)
            expected = {str(p) for folder in ("pilot/checks", "pilot/exercises", "book/answers")
                        for p in Path(folder, chapter).glob("*.lean")}
            self.assertEqual({p for p in paths if p.split("/")[1] in ("checks", "exercises", "answers")}, expected)
            self.assertFalse(any("17" in path for path in paths))

    def test_citations(self):
        lines = [("book/chapters/01/en.html", 8, "<p>text</p>"), ("book/chapters/01/ko.html", 9, "<p>원고</p>")]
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
        lines = [("book/chapters/01/en.html", 8, "<p>copy A B</p>"), ("book/chapters/01/ko.html", 9, "<p>copy A B</p>")]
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
                expected = {f"{folder}/{chapter}/{check.name}"
                            for folder in ("pilot/checks", "pilot/exercises", "book/answers")}
                for language in ("ko", "en"):
                    for folder in ("chapters", "hints", "solutions"):
                        expected.add(f"book/{folder}/{chapter}/{language}.html")
                self.assertEqual({p for p, _, _ in packet}, expected)
                for path, number, text in packet:
                    self.assertEqual(Path(path).read_text().splitlines()[number - 1], text)

    def test_workshop_solution_evidence(self):
        for chapter in ("01", "02", "03", "04", "05", "06"):
            exercise = f"C{chapter}-WORKSHOP"
            packet = exercise_packet(chapter_sources(chapter), exercise)
            _, _, _, allowed = interface_prompt(packet)
            for lang in ("ko", "en"):
                path = f"book/solutions/{chapter}/{lang}.html"
                cited = [packet[i - 1][2] for i in allowed if packet[i - 1][0] == path]
                self.assertEqual(len(cited), 1, path)
                self.assertTrue("<p>" in cited[0] or exercise.replace("-", "_") in cited[0])
        en = ("book/solutions/01/en.html", 2, "{{C01_MISSING}}")
        ko = ("book/solutions/01/ko.html", 2, "{{C01_WORKSHOP}}")
        self.assertEqual(list(edit_options([en, ko])), [
            (1, 2, "C01_MISSING", "C01_WORKSHOP"), (2, 1, "C01_WORKSHOP", "C01_MISSING")])

    def test_tactic_comparison_at_each_paragraph_word_break(self):
        def layouts(lang, name):
            path = Path(f"book/solutions/02/{lang}.html")
            paragraph = next(line for line in path.read_text().splitlines() if "&lt;;&gt;" in line)
            paragraph = paragraph.replace("&lt;;&gt;", name)
            for offset in [0, *(m.start() + 1 for m in re.finditer(" ", paragraph))]:
                pieces = [s for s in (paragraph[:offset], paragraph[offset:]) if s]
                yield [(str(path), i, s) for i, s in enumerate(pieces, 8)]

        for en in layouts("en", "TYPO_TACTIC"):
            for ko in layouts("ko", "&lt;;&gt;"):
                rows = en + ko
                i = next(i for i, (_, _, line) in enumerate(rows, 1) if "TYPO_TACTIC" in line)
                j = next(i for i, (_, _, line) in enumerate(rows, 1) if "&lt;;&gt;" in line)
                self.assertEqual(set(edit_options(rows)), {(i, j, "TYPO_TACTIC", "&lt;;&gt;"),
                                                          (j, i, "&lt;;&gt;", "TYPO_TACTIC")})

    def test_literal_offsets_exclude_only_layout_whitespace(self):
        def rows(lang, raw):
            return [(f"book/chapters/02/{lang}.html", number, line) for number, line in
                    enumerate(f"<p><code>{raw}</code></p>".splitlines(), 59)]

        ko = rows("ko", "intro x")
        for padding in ("", " \t", "\r\n\t"):
            self.assertFalse(edit_options(rows("en", padding + "intro \t\nx" + padding) + ko))
            for value in ("\u00a0intro x", "intro\u00a0x", "intro x\u00a0"):
                with self.subTest(padding=padding, value=ascii(value)):
                    en = rows("en", padding + value + padding)
                    index, column = next((i, text.index(value)) for i, (_, _, text) in enumerate(en, 1)
                                         if value in text)
                    edits = edit_options(en + ko)
                    literal, witness = edits[index, len(en) + 1, value, "intro x"]
                    self.assertEqual((literal.citation, literal.column, literal.value), (index, column, value))
                    self.assertEqual(witness.column, ko[0][2].index("intro x"))

    def test_reflowed_and_blank_inline_code_agree(self):
        en = "book/chapters/01/en.html"
        ko = "book/chapters/01/ko.html"
        lines = [(en, 1, "<p><code>run"), (en, 2, " state</code><code> </code></p>"),
                 (ko, 1, "<p><code>run state</code></p>")]
        self.assertEqual(list(edit_options(lines)), [])

    def test_original_run_time_selects_same_key(self):
        start = date(2026, 12, 7)
        seen = set()
        by_chapter = {folder.name: sorted(p.stem for p in folder.glob("*.lean"))
                      for folder in Path("pilot/exercises").iterdir()}
        window = 6 * max(map(len, by_chapter.values()))
        previous = {}
        for week in range(window + 1):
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
            chapter, exercise = selection["chapter"], selection["exercise"]
            choices = by_chapter[chapter]
            if chapter in previous:
                self.assertEqual(exercise, choices[(choices.index(previous[chapter]) + 1) % len(choices)])
            previous[chapter] = exercise
            if week < window:
                seen.add(exercise)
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

    def test_verification_cli_boundaries(self):
        starter = "pilot/exercises/05/C05-PROBE.lean"
        book = "book/chapters/05/en.html"
        number, quote = next((n, text) for path, n, text in chapter_sources("05")
                             if path == book and "cp -n exercises/05/C05-PROBE.lean" in text)
        args = ["--verify-copy", book, str(number), quote, starter]
        for options, expected in (
                (args, 0), (args[:2] + ["0"] + args[3:], 1),
                (args[:3] + ["broken command", starter], 1),
                (args[:3] + [quote.replace("<pre>", ""), starter], 1),
                (args[:-1] + [starter + ".absent"], 1),
                (["--check-reference", "pilot/checks/03/C03-WRAP.lean", "eval_wrap"], 0),
                (["--check-reference", "pilot/checks/03/C03-WRAP.lean", "eval_warp"], 1)):
            with (self.subTest(options=options), patch("sys.argv", ["review", *options]),
                  self.assertRaises(SystemExit) as exit_status):
                main()
            self.assertEqual(exit_status.exception.code, expected)

    def test_each_copy_path_uses_real_starter(self):
        correct = "exercises/05/C05-PROBE.lean"
        for en, ko in ((correct, correct), ("missing.lean", correct), (correct, "missing.lean"),
                       ("missing.lean", "missing.lean"), ("missing.lean", "other.lean")):
            with self.subTest(en=en, ko=ko):
                lines = exercise_packet(chapter_sources("05"), "C05-PROBE")
                lines = [(p, n, t.replace(correct, {"en": en, "ko": ko}[Path(p).stem]))
                         if "/chapters/" in p else (p, n, t) for p, n, t in lines]
                expected = [(f"book/chapters/05/{lang}.html", actual) for lang, actual in (("en", en), ("ko", ko))
                            if actual != correct]
                edits = starter_path_edits(lines)
                self.assertEqual([(lines[i-1][0], before) for i, _, before, _ in edits], expected)
                for _, j, _, after in edits:
                    self.assertEqual((lines[j-1][0], after), ("pilot/" + correct, correct))
                responses = [completion([{"evidence": i, "corroboration": j, "before": before,
                                          "proposal": after, "verification": "It already matches."}])
                             for i, j, before, after in edits]
                with (patch("tools.review_chapter.urlopen", side_effect=responses or [completion([])]),
                      patch("tools.review_chapter.chapter_sources", return_value=lines),
                      patch("sys.argv", ["review", "--chapter", "05", "--exercise", "C05-PROBE"]),
                      patch("sys.stdout", new_callable=io.StringIO) as out):
                    main()
                report = json.loads(out.getvalue())
                self.assertEqual(report["status"], "needs_human_review" if expected else "no_findings")
                findings = report["findings"]
                self.assertEqual(len(findings), len(expected))
                if findings:
                    with (patch("tools.review_chapter.urlopen", return_value=completion([])),
                          self.assertRaisesRegex(ValueError, "omitted verified")):
                        review(lines)
                with TemporaryDirectory() as directory:
                    root = Path(directory)
                    (root / "tools").mkdir()
                    shutil.copy("tools/review_chapter.py", root / "tools")
                    for item in findings:
                        target = item["evidence"]
                        witness = item["corroboration"]
                        self.assertEqual(witness["path"], "pilot/" + correct)
                        starter = root / witness["path"]
                        starter.parent.mkdir(parents=True, exist_ok=True)
                        starter.write_text("import Chapter05.Core\n")
                        manuscript = root / target["path"]
                        manuscript.parent.mkdir(parents=True, exist_ok=True)
                        prefix = "\n" * (target["line"] - 1)
                        manuscript.write_text(prefix + target["quote"] + "\n")
                        self.assertNotEqual(subprocess.run(["sh", "-c", item["verification"]], cwd=root, check=False).returncode, 0)
                        fixed = target["quote"].replace(item["before"], item["proposal"])
                        manuscript.write_text(prefix + fixed + "\n")
                        subprocess.run(["sh", "-c", item["verification"]], cwd=root, check=True)
                        self.assertEqual(item["model_note"], "It already matches.")

    def test_failed_second_path_review_emits_no_partial_report(self):
        lines = exercise_packet(chapter_sources("05"), "C05-PROBE")
        wrong = [(p, n, t.replace("cp -n exercises/05/C05-PROBE.lean", "cp -n missing.lean"))
                 for p, n, t in lines]
        first, _ = starter_path_edits(wrong)
        i, j, before, after = first
        valid = {"evidence": i, "corroboration": j, "before": before, "proposal": after,
                 "verification": "Compare the path."}
        with (patch("tools.review_chapter.chapter_sources", return_value=wrong),
              patch("tools.review_chapter.urlopen", side_effect=[completion([valid]), completion([])]),
              patch("sys.argv", ["review", "--chapter", "05", "--exercise", "C05-PROBE"]),
              patch("sys.stdout", new_callable=io.StringIO) as out,
              self.assertRaises(ValueError)):
            main()
        self.assertEqual(out.getvalue(), "")

    def test_shared_name_and_type_do_not_justify_rename(self):
        packet = exercise_packet(chapter_sources("05"), "C05-PROBE")
        starter, answer = (
            next(i for i, (path, _, text) in enumerate(packet, 1)
                 if path == f"{folder}/05/C05-PROBE.lean" and text.startswith("def shortPrediction : Observation"))
            for folder in ("pilot/exercises", "book/answers"))
        item = {"evidence": starter, "corroboration": answer, "before": "shortPrediction", "proposal": "Observation",
                "verification": "Run python3 check_exercise.py C05-PROBE MyC05Probe.lean."}
        with (patch("tools.review_chapter.urlopen", return_value=completion([item])),
              self.assertRaisesRegex(ValueError, "do not support")):
            review(packet)

    def test_rename_verification_checks_reader_file_and_checker(self):
        lines = exercise_packet(chapter_sources("03"), "C03-WRAP")
        lines = [(p, n, t.replace("theorem eval_wrap", "theorem eval_warp")
                  if "/exercises/" in p else t) for p, n, t in lines]
        i, j, before, after = next(option for option in edit_options(lines) if option[2] == "eval_warp")
        response = completion([{"evidence": i, "corroboration": j, "before": before, "proposal": after,
                                "verification": "The name was already corrected."}])
        with patch("tools.review_chapter.urlopen", return_value=response):
            finding, = review(lines)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "tools").mkdir()
            shutil.copy("tools/review_chapter.py", root / "tools")
            for path in (finding["evidence"]["path"], finding["corroboration"]["path"], "pilot/checks/03/C03-WRAP.lean"):
                dest = root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(Path(path).read_bytes())
            run = ["sh", "-c", finding["verification"]]
            subprocess.run(run, cwd=root, check=True)
            starter = root / finding["evidence"]["path"]
            starter.write_text(starter.read_text().replace("theorem eval_wrap", "theorem eval_warp"))
            self.assertNotEqual(subprocess.run(run, cwd=root, check=False).returncode, 0)
            self.assertNotIn(finding["model_note"], finding["verification"])

    def test_review_concurrency_uses_selected_key(self):
        workflow = Path(".github/workflows/maintenance.yml").read_text()
        review_job = workflow.split("\n  review:\n")[1]
        group = re.search(r"^    concurrency:\n      group: (.+)$", review_job, re.MULTILINE).group(1)
        groups = []
        for chapter in ("01", "02", "03", "01"):
            with (patch("sys.argv", ["review", "--chapter", chapter, "--selection"]),
                  patch("sys.stdout", new_callable=io.StringIO) as out):
                main()
                key = dict(row.split("=", 1) for row in out.getvalue().splitlines())["key"]
            groups.append(group.replace("${{ needs.select.outputs.key }}", key))
        self.assertEqual(len(set(groups)), 3)
        self.assertEqual(groups[0], groups[-1])

    def test_proof_and_translation_options(self):
        starter = ("pilot/exercises/03/C03-WRAP.lean", 1, "theorem wraap : P := by")
        answer = ("book/answers/03/C03-WRAP.lean", 1, "theorem wrap : P := by")
        check = ("pilot/checks/03/C03-WRAP.lean", 1, "example : P := wrap")
        self.assertEqual(list(edit_options([starter, answer, check])), [(1, 2, "wraap", "wrap")])
        self.assertEqual(list(edit_options([starter, answer])), [])
        for checker_text, supported in (
                ("-- wrap\n/- /- wrap -/\n#print axioms wrap\n-/", False),
                ('#check "wrap"\n#check r##"wrap"##', False),
                ("/- wrap -/\nexample : P := wrap -- real dependency", True)):
            with self.subTest(checker=checker_text):
                checker_lines = [(check[0], n, line) for n, line in enumerate(checker_text.splitlines(), 1)]
                self.assertEqual(list(edit_options([starter, answer, *checker_lines])),
                                 [(1, 2, "wraap", "wrap")] if supported else [])
        en = ("book/chapters/01/en.html", 1, "<p>Result: 2×3</p>")
        ko = ("book/chapters/01/ko.html", 1, "<p>결과: 3×2</p>")
        self.assertEqual(list(edit_options([en, ko])), [(1, 2, "2×3", "3×2"), (2, 1, "3×2", "2×3")])
        self.assertEqual(list(edit_options([en, ko, (ko[0], 2, "<p>추가 문단</p>")])), [])
        self.assertEqual(list(edit_options([en, (ko[0], 1, "<li>결과: 3×2</li>")])), [])
        self.assertEqual(list(edit_options([starter, answer, answer, check])), [])
        item = {"evidence": 2, "corroboration": 1, "before": "3×2", "proposal": "2×3",
                "verification": "Compare the result with the evaluated shape."}
        with patch("tools.review_chapter.urlopen", return_value=completion([item])):
            self.assertEqual(review([en, ko])[0]["proposal"], "2×3")
        for invalid in ({"before": "2"}, {"verification": "\u00a0"}):
            with (patch("tools.review_chapter.urlopen", return_value=completion([item | invalid])),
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
