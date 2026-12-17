import io
import json
import re
import shutil
import subprocess
import unittest
from contextlib import redirect_stderr
from datetime import date, datetime, timedelta
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tools import review_chapter
from tools.review_chapter import (
    chapter_sources,
    edit_options,
    exercise_packet,
    interface_prompt,
    main,
    review,
    starter_path_edits,
)

EN = "verso/ToyJaxBook/Ch{}.lean"
KO = "verso/ToyJaxBook/Translations/Ch{}.lean"
# Every chapter the review tool supports, so a new chapter is tested as soon as the tool covers it.
WRITTEN = [n for n in review_chapter.CHAPTERS if Path(EN.format(n)).is_file()]


def completion(findings, reason="stop"):
    message = {"content": json.dumps({"findings": findings})}
    return io.BytesIO(json.dumps({"choices": [{"finish_reason": reason,
                                               "message": message}]}).encode())


def run_main(*args):
    with patch("sys.argv", ["review", *args]), patch("sys.stdout", new_callable=io.StringIO) as out:
        main()
    return out.getvalue()


def selection(*args):
    return dict(line.split("=", 1) for line in run_main(*args, "--selection").splitlines())


def rows(path, text, first=1):
    return [(path, n, line) for n, line in enumerate(text.splitlines(), first)]


class ChapterReviewTest(unittest.TestCase):
    def test_scope(self):
        # Every supported chapter has a manuscript, so none is skipped silently.
        self.assertEqual(WRITTEN, list(review_chapter.CHAPTERS))
        for chapter in WRITTEN:
            paths = {p for p, _, _ in chapter_sources(chapter)}
            self.assertIn(EN.format(chapter), paths)
            if Path(KO.format(chapter)).is_file():
                self.assertIn(KO.format(chapter), paths)
            expected = {str(p) for folder in ("pilot/checks", "pilot/exercises")
                        for p in Path(folder, chapter).glob("*.lean")}
            self.assertEqual({p for p in paths if p.startswith("pilot/")}, expected)
            self.assertFalse(any("book/" in path or "/Chapter" in path for path in paths))

    def test_packets_by_exercise(self):
        for chapter in WRITTEN:
            corpus = chapter_sources(chapter)
            manuscripts = [p for p in (EN.format(chapter), KO.format(chapter)) if Path(p).is_file()]
            for check in Path("pilot/checks", chapter).glob("*.lean"):
                exercise = check.stem
                with self.subTest(exercise=exercise):
                    packet = exercise_packet(corpus, exercise)
                    expected = {f"pilot/checks/{chapter}/{check.name}",
                                f"pilot/exercises/{chapter}/{check.name}", *manuscripts}
                    self.assertEqual({p for p, _, _ in packet}, expected)
                    for path, number, text in packet:
                        self.assertEqual(Path(path).read_text().splitlines()[number - 1], text)
                    for path in manuscripts:
                        text = [t for p, _, t in packet if p == path]
                        # Exercise heading, copy command, hints and the solution block.
                        # The exercise heading and the solution heading.
                        self.assertEqual(sum(t.split(" ")[:2] == ["##", exercise] for t in text), 2, path)
                        self.assertTrue(any(f"cp -n exercises/{chapter}/{exercise}.lean" in t for t in text), path)
                        # A hint is a folded block, or an open "Hint:" line as in chapter 1.
                        self.assertTrue(any(t.startswith((":::disclosure", "Hint:", "힌트:")) for t in text), path)
                        self.assertIn("```lean -keep", text)
                        self.assertIn(f'tag := "sol-{exercise}"', text)
                        others = {p.stem for p in check.parent.glob("*.lean")} - {exercise}
                        self.assertFalse(any(t.startswith("## " + other) for t in text for other in others))
                        self.assertFalse(any(t.startswith("end Chapter") for t in text))

    def test_current_manuscripts_have_no_deterministic_discrepancy(self):
        for chapter in WRITTEN:
            corpus = chapter_sources(chapter)
            for check in Path("pilot/checks", chapter).glob("*.lean"):
                packet = exercise_packet(corpus, check.stem)
                self.assertEqual(starter_path_edits(packet), [], check.stem)
                if Path(KO.format(chapter)).is_file():
                    self.assertEqual(list(edit_options(packet)), [], check.stem)

    def test_citations(self):
        lines = [(EN.format("01"), 8, "text"), (KO.format("01"), 9, "원고")]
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
                             {"path": lines[0][0], "line": 8, "quote": "text"})

    def test_matching_lines_in_different_files_are_not_a_discrepancy(self):
        lines = [(EN.format("01"), 8, "copy A B"), (KO.format("01"), 9, "copy A B")]
        item = {"evidence": 1, "corroboration": 2, "before": "A", "proposal": "B",
                "verification": "compare the paths"}
        with (patch("tools.review_chapter.urlopen", return_value=completion([item])),
              self.assertRaises(ValueError)):
            review(lines)

    def test_inline_code_and_shape_options(self):
        en = rows(EN.format("01"), "Rewrite with `transpose_twice m` on the 2×3 input.")
        ko = rows(KO.format("01"), "`transpose_twice n`으로 2×3 입력을 바꾼다.")
        self.assertEqual(list(edit_options(en + ko)), [
            (1, 2, "transpose_twice m", "transpose_twice n"), (2, 1, "transpose_twice n", "transpose_twice m")])
        shape = rows(KO.format("01"), "`transpose_twice m`으로 3×2 입력을 바꾼다.")
        self.assertEqual(set(edit_options(en + shape)), {(1, 2, "2×3", "3×2"), (2, 1, "3×2", "2×3")})
        # A shape inside inline code is part of that code literal.
        code = rows(KO.format("01"), "`transpose_twice m`와 `2×3`.")
        self.assertEqual(list(edit_options(rows(EN.format("01"), "`transpose_twice m` and `2×4`.") + code)),
                         [(1, 2, "2×4", "2×3"), (2, 1, "2×3", "2×4")])
        # Translated placeholders contain Hangul and are not code discrepancies.
        placeholder = rows(KO.format("01"), "`Copy-Item 원본 사본`을 쓴다.")
        self.assertEqual(list(edit_options(rows(EN.format("01"), "Use `Copy-Item source destination`.")
                                           + placeholder)), [])
        # Different block structure or counts never align.
        self.assertEqual(list(edit_options(en + rows(KO.format("01"), "* `transpose_twice n` 2×3"))), [])
        self.assertEqual(list(edit_options(en + ko + rows(KO.format("01"), "\n추가 문단", 2))), [])

    def test_reflowed_inline_code_agrees(self):
        en = rows(EN.format("01"), "Run `view\nsample` here.")
        ko = rows(KO.format("01"), "`view sample`을 실행한다.")
        self.assertEqual(list(edit_options(en + ko)), [])

    def test_fenced_lines_are_compared_verbatim(self):
        block = "```\ncp -n exercises/01/C01-CALC.lean MyC01Calc.lean\npython3 check_exercise.py C01-CALC {}\n```"
        en = rows(EN.format("01"), block.format("MyC01Calc.lean"))
        ko = rows(KO.format("01"), block.format("MyC01Calc2.lean"))
        options = edit_options(en + ko)
        self.assertEqual(set(options), {
            (3, 7, "python3 check_exercise.py C01-CALC MyC01Calc.lean",
             "python3 check_exercise.py C01-CALC MyC01Calc2.lean"),
            (7, 3, "python3 check_exercise.py C01-CALC MyC01Calc2.lean",
             "python3 check_exercise.py C01-CALC MyC01Calc.lean")})
        lean = rows(KO.format("01"), block.replace("```\n", "```lean\n", 1).format("MyC01Calc2.lean"))
        self.assertEqual(list(edit_options(en + lean)), [], "a different fence kind never aligns")

    def test_solution_declaration_rename_requires_checker_use(self):
        starter = ("pilot/exercises/01/C01-GOAL.lean", 5, "theorem transpose_thre (m : Matrix) :")
        solution = rows(EN.format("01"), "```lean -keep\ntheorem transpose_three (m : Matrix) :\n```", 10)
        check = ("pilot/checks/01/C01-GOAL.lean", 2, "example : P := transpose_three")
        self.assertEqual(list(edit_options([starter, *solution, check])),
                         [(1, 3, "transpose_thre", "transpose_three")])
        self.assertEqual(list(edit_options([starter, *solution])), [])
        visible = rows(EN.format("01"), "```lean\ntheorem transpose_three (m : Matrix) :\n```", 10)
        self.assertEqual(list(edit_options([starter, *visible, check])), [], "only -keep solutions count")
        for checker_text, supported in (
                ("-- transpose_three\n/- /- transpose_three -/\n#print axioms transpose_three\n-/", False),
                ('#check "transpose_three"\n#check r##"transpose_three"##', False),
                ("/- x -/\nexample : P := transpose_three -- real dependency", True)):
            with self.subTest(checker=checker_text):
                checker_lines = rows(check[0], checker_text)
                self.assertEqual(list(edit_options([starter, *solution, *checker_lines])),
                                 [(1, 3, "transpose_thre", "transpose_three")] if supported else [])

    def test_exercise_interface_evidence(self):
        for chapter in WRITTEN:
            # The first exercise of each chapter, in the order the local queue visits them.
            exercise = sorted(p.stem for p in Path("pilot/exercises", chapter).glob("*.lean"))[0]
            packet = exercise_packet(chapter_sources(chapter), exercise)
            _, source, _, allowed = interface_prompt(packet)
            cited = [packet[i - 1] for i in sorted(allowed)]
            self.assertTrue(any("cp -n" in t for _, _, t in cited))
            self.assertTrue(any(t.startswith("theorem ") or t.startswith("def ") for p, _, t in cited
                                if p.startswith("pilot/exercises/")))
            self.assertFalse(any(t.startswith(("```", "%%%", "tag := ")) or t.strip() == ":::" for _, _, t in cited))
            # One exercise stays below the 8192-token context of the local model, which also
            # has to hold the 512-token answer. Estimate tokens: Hangul about two per syllable,
            # everything else about one per three characters.
            hangul = sum("\uac00" <= c <= "\ud7a3" for c in source)
            self.assertLess(2 * hangul + (len(source) - hangul) // 3, 7000, exercise)

    def test_original_run_time_selects_same_key(self):
        start = date(2026, 12, 7)
        seen = set()
        by_chapter = {folder.name: sorted(p.stem for p in folder.glob("*.lean"))
                      for folder in Path("pilot/exercises").iterdir() if folder.name in review_chapter.CHAPTERS}
        window = len(review_chapter.CHAPTERS) * max(map(len, by_chapter.values()))
        previous = {}
        for week in range(window + 1):
            day = start + timedelta(weeks=week)
            chosen = selection("--scheduled-at", day.isoformat() + "T01:17:00Z")
            self.assertEqual(chosen["chapter"], review_chapter.CHAPTERS[(start.toordinal() // 7 + week) % len(review_chapter.CHAPTERS)])
            self.assertEqual((chosen["mode"], chosen["week_start"]),
                             ("rotation", (day - timedelta(days=1)).isoformat()))
            manual = run_main("--chapter", chosen["chapter"], "--exercise", chosen["exercise"], "--key")
            self.assertEqual(manual.strip(), chosen["key"])
            chapter, exercise = chosen["chapter"], chosen["exercise"]
            choices = by_chapter[chapter]
            if chapter in previous:
                self.assertEqual(exercise, choices[(choices.index(previous[chapter]) + 1) % len(choices)])
            previous[chapter] = exercise
            if week < window:
                seen.add(exercise)
        # Every exercise of the chapters that the rotation covers.
        self.assertEqual(seen, {p.stem for p in Path("pilot/exercises").glob("*/*.lean")
                                if p.parent.name in review_chapter.CHAPTERS})

    def test_every_slot_and_auto_dispatch_in_a_week_select_the_same_review(self):
        workflow = Path(".github/workflows/maintenance.yml").read_text()
        crons = re.findall(r"^    - cron: '(\d+) (\d+) \* \* (\d)'$", workflow, re.MULTILINE)
        self.assertGreaterEqual(len(crons), 3)
        sunday = date(2026, 12, 6)
        expected = selection("--scheduled-at", "2026-12-06")
        for minute, hour, weekday in crons:
            # Cron weekdays count from Sunday = 0. All slots must fall before Saturday ends.
            self.assertIn(int(weekday), range(0, 7))
            moment = datetime.combine(sunday + timedelta(days=int(weekday)), datetime.min.time()) + timedelta(
                hours=int(hour), minutes=int(minute))
            # A slot delayed by a day still belongs to the same rotation week (before Saturday ends).
            for delay in (timedelta(0), timedelta(hours=21)):
                chosen = selection("--scheduled-at", (moment + delay).strftime("%Y-%m-%dT%H:%M:%SZ"))
                self.assertEqual(chosen, expected)
        # A missed week can be replayed by date or by any time inside it.
        self.assertEqual(selection("--scheduled-at", "2026-12-12"), expected)
        self.assertNotEqual(selection("--scheduled-at", "2026-12-13")["chapter"], expected["chapter"])
        self.assertIn("default: 'auto'", workflow)
        self.assertIn("'auto'", re.search(r"^run-name: (.+)$", workflow, re.MULTILINE)[1])

    def test_invalid_manual_exercise(self):
        for args in (["--chapter", "01", "--exercise", "C05-RESUME"],
                     ["--scheduled-at", "2026-12-07T01:17:00Z", "--exercise", "C01-CALC"],
                     ["--scheduled-at", "2026-12-07 01:17"]):
            with (patch("sys.argv", ["review", *args]), redirect_stderr(io.StringIO()),
                  self.assertRaises(SystemExit)):
                main()

    def test_missing_manuscript_is_reported_before_review(self):
        with patch.object(review_chapter, "ENGLISH", "verso/ToyJaxBook/Absent{}.lean"):
            self.assertEqual(selection("--chapter", "01")["manuscript"], "missing")
        self.assertEqual(selection("--chapter", "01")["manuscript"], "present")

    def test_report_records_key_and_revision(self):
        key = run_main("--chapter", "01", "--key").strip()
        with patch("tools.review_chapter.review", return_value=[]):
            report = json.loads(run_main("--chapter", "01"))
        self.assertEqual(report["key"], key)
        self.assertEqual(report["chapter"], "01")
        self.assertRegex(report["sha"], r"^[a-f0-9]{40}$")
        self.assertEqual(report["findings"], [])
        self.assertEqual(report["status"], "no_findings")

    def test_verification_cli_boundaries(self):
        starter = "pilot/exercises/01/C01-CALC.lean"
        book = EN.format("01")
        number, quote = next((n, text) for path, n, text in chapter_sources("01")
                             if path == book and "cp -n exercises/01/C01-CALC.lean" in text)
        args = ["--verify-copy", book, str(number), quote, starter]
        for options, expected in (
                (args, 0), (args[:2] + ["0"] + args[3:], 1),
                (args[:3] + ["broken command", starter], 1),
                (args[:3] + [quote.replace("cp -n", "cp"), starter], 1),
                (args[:-1] + [starter + ".absent"], 1),
                (["--check-reference", "pilot/checks/01/C01-GOAL.lean", "transpose_three"], 0),
                (["--check-reference", "pilot/checks/01/C01-GOAL.lean", "transpose_thre"], 1)):
            with (self.subTest(options=options), patch("sys.argv", ["review", *options]),
                  self.assertRaises(SystemExit) as exit_status):
                main()
            self.assertEqual(exit_status.exception.code, expected)

    def test_each_copy_path_uses_real_starter(self):
        correct = "exercises/01/C01-CALC.lean"
        for en, ko in ((correct, correct), ("missing.lean", correct), (correct, "missing.lean"),
                       ("missing.lean", "missing.lean"), ("missing.lean", "other.lean")):
            with self.subTest(en=en, ko=ko):
                lines = exercise_packet(chapter_sources("01"), "C01-CALC")
                lines = [(p, n, t.replace(correct, ko if "/Translations/" in p else en))
                         if p.startswith("verso/") else (p, n, t) for p, n, t in lines]
                expected = [(path, actual) for path, actual in ((EN.format("01"), en), (KO.format("01"), ko))
                            if actual != correct]
                edits = starter_path_edits(lines)
                self.assertEqual([(lines[i-1][0], before) for i, _, before, _ in edits], expected)
                for _, j, _, after in edits:
                    self.assertEqual((lines[j-1][0], after), ("pilot/" + correct, correct))
                responses = [completion([{"evidence": i, "corroboration": j, "before": before,
                                          "proposal": after, "verification": "It already matches."}])
                             for i, j, before, after in edits]
                with (patch("tools.review_chapter.urlopen", side_effect=responses or [completion([])]),
                      patch("tools.review_chapter.chapter_sources", return_value=lines)):
                    report = json.loads(run_main("--chapter", "01", "--exercise", "C01-CALC"))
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
                    shutil.copytree("verso", root / "verso", ignore=shutil.ignore_patterns(".lake", "*.olean"))
                    for item in findings:
                        target = item["evidence"]
                        witness = item["corroboration"]
                        self.assertEqual(witness["path"], "pilot/" + correct)
                        starter = root / witness["path"]
                        starter.parent.mkdir(parents=True, exist_ok=True)
                        starter.write_text("import Chapter01.Start\n")
                        manuscript = root / target["path"]
                        prefix = "\n" * (target["line"] - 1)
                        manuscript.write_text(prefix + target["quote"] + "\n")
                        self.assertNotEqual(subprocess.run(["sh", "-c", item["verification"]], cwd=root, check=False).returncode, 0)
                        fixed = target["quote"].replace(item["before"], item["proposal"])
                        manuscript.write_text(prefix + fixed + "\n")
                        subprocess.run(["sh", "-c", item["verification"]], cwd=root, check=True)
                        self.assertEqual(item["model_note"], "It already matches.")

    def test_failed_second_path_review_emits_no_partial_report(self):
        lines = exercise_packet(chapter_sources("01"), "C01-CALC")
        wrong = [(p, n, t.replace("cp -n exercises/01/C01-CALC.lean", "cp -n missing.lean"))
                 for p, n, t in lines]
        first, _ = starter_path_edits(wrong)
        i, j, before, after = first
        valid = {"evidence": i, "corroboration": j, "before": before, "proposal": after,
                 "verification": "Compare the path."}
        with (patch("tools.review_chapter.chapter_sources", return_value=wrong),
              patch("tools.review_chapter.urlopen", side_effect=[completion([valid]), completion([])]),
              patch("sys.argv", ["review", "--chapter", "01", "--exercise", "C01-CALC"]),
              patch("sys.stdout", new_callable=io.StringIO) as out,
              self.assertRaises(ValueError)):
            main()
        self.assertEqual(out.getvalue(), "")

    def test_shared_name_and_type_do_not_justify_rename(self):
        packet = exercise_packet(chapter_sources("01"), "C01-CALC")
        starter, answer = (
            next(i for i, (path, _, text) in enumerate(packet, 1)
                 if path == folder and text.startswith("def ex1 : "))
            for folder in ("pilot/exercises/01/C01-CALC.lean", EN.format("01")))
        item = {"evidence": starter, "corroboration": answer, "before": "ex1", "proposal": "Int",
                "verification": "Run python3 check_exercise.py C01-CALC MyC01Calc.lean."}
        with (patch("tools.review_chapter.urlopen", return_value=completion([item])),
              self.assertRaisesRegex(ValueError, "do not support")):
            review(packet)

    def test_rename_verification_checks_reader_file_and_checker(self):
        lines = exercise_packet(chapter_sources("01"), "C01-GOAL")
        lines = [(p, n, t.replace("theorem transpose_three", "theorem transpose_thre")
                  if p.startswith("pilot/exercises/") else t) for p, n, t in lines]
        i, j, before, after = next(option for option in edit_options(lines) if option[2] == "transpose_thre")
        response = completion([{"evidence": i, "corroboration": j, "before": before, "proposal": after,
                                "verification": "The name was already corrected."}])
        with patch("tools.review_chapter.urlopen", return_value=response):
            finding, = review(lines)
        self.assertEqual(finding["corroboration"]["path"], EN.format("01"))
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "tools").mkdir()
            shutil.copy("tools/review_chapter.py", root / "tools")
            shutil.copytree("verso", root / "verso", ignore=shutil.ignore_patterns(".lake", "*.olean"))
            for path in (finding["evidence"]["path"], "pilot/checks/01/C01-GOAL.lean"):
                dest = root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(Path(path).read_bytes())
            run = ["sh", "-c", finding["verification"]]
            subprocess.run(run, cwd=root, check=True)
            starter = root / finding["evidence"]["path"]
            starter.write_text(starter.read_text().replace("theorem transpose_three", "theorem transpose_thre"))
            self.assertNotEqual(subprocess.run(run, cwd=root, check=False).returncode, 0)
            self.assertNotIn(finding["model_note"], finding["verification"])

    def test_review_concurrency_uses_selected_key(self):
        workflow = Path(".github/workflows/maintenance.yml").read_text()
        review_job = workflow.split("\n  review:\n")[1]
        group = re.search(r"^    concurrency:\n      group: (.+)$", review_job, re.MULTILINE).group(1)
        groups = []
        for exercise in ("C01-CALC", "C01-GOAL", "C01-PROBE", "C01-CALC"):
            key = selection("--chapter", "01", "--exercise", exercise)["key"]
            groups.append(group.replace("${{ needs.select.outputs.key }}", key))
        self.assertEqual(len(set(groups)), 3)
        self.assertEqual(groups[0], groups[-1])

    def test_weekly_dedup_matches_the_artifact_name(self):
        workflow = Path(".github/workflows/maintenance.yml").read_text()
        prefix = re.search(r"PREFIX: (.+)$", workflow, re.MULTILINE)[1]
        chosen = selection("--scheduled-at", "2026-12-07")
        rendered = (prefix.replace("${{ needs.select.outputs.chapter }}", chosen["chapter"])
                    .replace("${{ needs.select.outputs.exercise }}", chosen["exercise"]))
        self.assertTrue(chosen["key"].startswith(rendered))
        other = selection("--scheduled-at", "2026-12-14")
        self.assertFalse(other["key"].startswith(rendered))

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
