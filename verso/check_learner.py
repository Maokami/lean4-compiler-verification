"""Check that the learner project, the exercises and the book solutions agree.

The book elaborates every Lean block in Verso. The learner project in pilot/
repeats the running development so that readers can work without Verso. This
script requires both copies to contain the same declarations, the same exercise
IDs, and solutions that pass the learner checker from the starter's imports.
"""
import argparse
from collections import Counter
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from book_lean import (BOOK, CHAPTERS, PILOT, chapter_path, chunks, exercises, shown_code,
                       solutions, starter_header)


def learner_declarations(n):
    found = Counter()
    for path in sorted((PILOT / f"Chapter{n:02}").glob("*.lean")):
        found.update(chunks(path.read_text()))
    return found


def check_declarations(n):
    book = Counter(chunk for code in shown_code(chapter_path(n).read_text()) for chunk in chunks(code))
    pilot = learner_declarations(n)
    problems = []
    for chunk in pilot - book:
        problems.append(f"Chapter {n}: learner declaration missing from the book:\n{chunk}")
    for chunk in book - pilot:
        problems.append(f"Chapter {n}: book declaration missing from pilot/Chapter{n:02}:\n{chunk}")
    return problems


def check_core_mirror(n):
    """Require verso/ToyJaxBook/Core/ChNN.lean to mirror pilot/ChapterNN/Core.lean."""
    pilot_core = PILOT / f"Chapter{n:02}" / "Core.lean"
    verso_core = BOOK / "Core" / f"Ch{n:02}.lean"
    if not verso_core.is_file():
        return [f"Chapter {n}: missing formalization mirror {verso_core.relative_to(BOOK.parent)}"]
    expected = re.sub(r"^import Chapter(\d\d)$", r"import ToyJaxBook.Core.Ch\1",
                      pilot_core.read_text(encoding="utf-8"), flags=re.M)
    actual = verso_core.read_text(encoding="utf-8")
    if actual != expected:
        return [f"Chapter {n}: verso/ToyJaxBook/Core/Ch{n:02}.lean differs from pilot/Chapter{n:02}/Core.lean"]
    return []


def check_exercise_ids(n):
    source = chapter_path(n).read_text()
    ids = exercises(source)
    checks = sorted(p.stem for p in (PILOT / "checks" / f"{n:02}").glob("*.lean"))
    starters = sorted(p.stem for p in (PILOT / "exercises" / f"{n:02}").glob("*.lean"))
    problems = []
    if sorted(ids) != checks or checks != starters:
        problems.append(f"Chapter {n}: exercises {ids}, checks {checks}, starters {starters}")
    if sorted(solutions(source)) != sorted(ids):
        problems.append(f"Chapter {n}: solutions {sorted(solutions(source))} do not match {ids}")
    return problems


def check_solutions(n):
    problems = []
    for exercise, code in solutions(chapter_path(n).read_text()).items():
        header = starter_header(PILOT / "exercises" / f"{n:02}" / f"{exercise}.lean")
        with tempfile.TemporaryDirectory() as work:
            answer = Path(work) / f"{exercise}.lean"
            answer.write_text((header + "\n\n" if header else "") + code)
            run = subprocess.run([sys.executable, "check_exercise.py", exercise, str(answer)],
                                 cwd=PILOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode or f"{exercise} PASS" not in run.stdout:
            problems.append(f"{exercise}: the book solution fails the learner checker\n{run.stdout}")
        else:
            print(run.stdout.strip())
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chapter", type=int, choices=CHAPTERS)
    parser.add_argument("--skip-solutions", action="store_true",
                        help="only compare declarations and exercise IDs")
    args = parser.parse_args()
    numbers = [args.chapter] if args.chapter else list(CHAPTERS)
    problems = []
    for n in numbers:
        problems += check_declarations(n) + check_core_mirror(n) + check_exercise_ids(n)
        if not args.skip_solutions:
            problems += check_solutions(n)
    if problems:
        print("\n\n".join(problems), file=sys.stderr)
        raise SystemExit(1)
    print("Learner project, exercises and book solutions agree for chapters", *numbers)


if __name__ == "__main__":
    main()
