"""Check the learner project that readers download: outputs, unfinished proofs and axioms.

Usage: python3 tests/lean/check_pilot.py [PILOT_DIR]   (default: pilot/ of this checkout)

Run it after `lake build` in the pilot directory. The book shows the same
declarations (verso/check_learner.py compares them), so these checks cover
what a reader sees when running the chapter files outside Verso:

* `lake env lean ChapterNN/Core.lean` prints exactly
  tests/fixtures/lean/chapterNN-core.txt;
* the guided sources contain no sorry, admit or axiom and compile without warnings;
* guided theorems use only approved axioms, with a propext-only limit for
  general theorems in chapters 9 and 10.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "verso"))
from book_lean import CHAPTERS as NUMBERS  # noqa: E402
CHAPTERS = [f"{n:02}" for n in NUMBERS]
# Check the chapter 10 core before its learner module and book chapter are registered.
CORE_CHAPTERS = sorted(set(CHAPTERS) | {"10"})
APPROVED = {"propext", "Quot.sound"}
# Theorems about concrete matrices and counterexamples that decide a shape condition, and
# concrete facts about the environments of chapter 8, which compare variable names with
# String equality; both use Classical.choice (checked with #print axioms). Every other
# theorem keeps the stricter set.
EXAMPLES = {
    "Chapter02.orders_differ",
    "Chapter03.sum_ok",
    "Chapter03.example_ok",
    "Chapter03.sum_error",
    "Chapter03.example_error",
    "Chapter03.loose_left",
    "Chapter03.loose_right",
    "Chapter04.not_equiv_comm",
    "Chapter04.not_equiv_dist",
    "Chapter04.not_equiv_zero",
    "Chapter05.badDrop_breaks_law",
    "Chapter05.walk_badDrop_unsound",
    "Chapter07.rightFirst_wrong",
    "Chapter08.bigE_shape",
    "Chapter08.fitsA",
}
UNFINISHED = re.compile(r"\b(sorry|sorryAx|admit|axiom)\b")
THEOREM = re.compile(r"^theorem (\w+)\b", re.M)
QUALIFIED_THEOREM = re.compile(r"^theorem (\w+(?:\.\w+)*)\b", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def guided_sources(pilot):
    paths = sorted(pilot.glob("Chapter??.lean")) + sorted(pilot.glob("Chapter??/*.lean"))
    return [p for p in paths if not p.name.startswith("My")]


def check_sources(pilot, fixtures):
    """Compile every guided source without warnings; Core.lean must print its fixture."""
    problems = []
    for path in guided_sources(pilot):
        if UNFINISHED.search(path.read_text()):
            problems.append(f"unfinished proof or axiom in {path.relative_to(pilot)}")
    for path in guided_sources(pilot):
        relative = path.relative_to(pilot)
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(relative)], cwd=pilot,
                             capture_output=True)
        if run.returncode:
            problems.append(f"{relative} does not compile without warnings:\n"
                            + run.stdout.decode() + run.stderr.decode())
        elif path.name == "Core.lean":
            fixture = fixtures / f"chapter{path.parent.name.removeprefix('Chapter')}-core.txt"
            if run.stdout != fixture.read_bytes():
                problems.append(f"unexpected output from {relative} (fixture {fixture.name}):\n"
                                + run.stdout.decode() + run.stderr.decode())
    for chapter in CORE_CHAPTERS:
        if not (pilot / f"Chapter{chapter}/Core.lean").is_file():
            problems.append(f"missing Chapter{chapter}/Core.lean")
    return problems


def check_axioms(pilot):
    problems = []
    for chapter in CORE_CHAPTERS:
        chapter_dir = pilot / f"Chapter{chapter}"
        core = chapter_dir / "Core.lean"
        if not core.is_file():
            continue  # Reported by check_sources.
        theorem = QUALIFIED_THEOREM if chapter in {"09", "10"} else THEOREM
        names = [name for path in sorted(chapter_dir.glob("*.lean"))
                 for name in theorem.findall(path.read_text())]
        prelude = (f"import Chapter{chapter}" if chapter in CHAPTERS
                   else core.read_text())
        commands = [prelude, *(f"#print axioms Chapter{chapter}.{n}" for n in names)]
        run = subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(commands) + "\n",
                             cwd=pilot, text=True, capture_output=True)
        if run.returncode:
            problems.append(f"chapter {chapter} axiom report failed:\n{run.stdout}{run.stderr}")
            continue
        output = run.stdout
        used = {name: set(listed.replace("\n", " ").replace(",", " ").split())
                for name, listed in AXIOMS.findall(output)}
        lines = set(output.splitlines())
        for name in names:
            full = f"Chapter{chapter}.{name}"
            allowed = {"propext"} if chapter in {"09", "10"} else APPROVED
            if full in EXAMPLES:
                allowed = allowed | {"Classical.choice"}
            if f"'{full}' does not depend on any axioms" in lines or (full in used and used[full] <= allowed):
                continue
            problems.append(f"unapproved or missing axiom report for {full}:\n{output}")
    return problems


def check(pilot, fixtures):
    return check_sources(pilot, fixtures) + check_axioms(pilot)


def main():
    pilot = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "pilot"
    fixtures = pilot.parent / "tests/fixtures/lean"
    problems = check(pilot, fixtures)
    if problems:
        print("\n\n".join(problems), file=sys.stderr)
        raise SystemExit(1)
    print("Learner project: Core outputs match the fixtures; sources finished; axioms approved.")


if __name__ == "__main__":
    main()
