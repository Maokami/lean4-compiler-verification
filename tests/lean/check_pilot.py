"""Check the learner project that readers download: outputs, unfinished proofs and axioms.

Usage: python3 tests/lean/check_pilot.py [PILOT_DIR]   (default: pilot/ of this checkout)

Run it after `lake build` in the pilot directory. The book shows the same
declarations (verso/check_learner.py compares them), so these checks cover
what a reader sees when running the chapter files outside Verso:

* `lean Chapter01/First.lean` and `lake env lean ChapterNN/Start.lean` print
  exactly tests/fixtures/lean/chapter01-first.txt and chapterNN-start.txt;
* the guided sources contain no sorry, admit or axiom and compile without warnings;
* every guided theorem depends on no axiom other than propext.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHAPTERS = [f"{n:02}" for n in range(1, 7)]
UNFINISHED = re.compile(r"\b(sorry|sorryAx|admit|axiom)\b")
THEOREM = re.compile(r"^theorem (\w+)\b", re.M)


def guided_sources(pilot):
    paths = sorted(pilot.glob("Chapter??.lean")) + sorted(pilot.glob("Chapter??/*.lean"))
    return [p for p in paths if not p.name.startswith("My")]


def check_sources(pilot):
    problems = []
    for path in guided_sources(pilot):
        if UNFINISHED.search(path.read_text()):
            problems.append(f"unfinished proof or axiom in {path.relative_to(pilot)}")
    for path in sorted(pilot.glob("Chapter??.lean")):
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path.name], cwd=pilot,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            problems.append(f"{path.name} does not compile without warnings:\n{run.stdout}")
    return problems


def check_outputs(pilot, fixtures):
    problems = []
    first = subprocess.run(["lean", "Chapter01/First.lean"], cwd=pilot, capture_output=True)
    if first.stdout != (fixtures / "chapter01-first.txt").read_bytes():
        problems.append("unexpected first-session values or types from Chapter01/First.lean:\n"
                        + first.stdout.decode() + first.stderr.decode())
    for chapter in CHAPTERS:
        start = f"Chapter{chapter}/Start.lean"
        run = subprocess.run(["lake", "env", "lean", start], cwd=pilot, capture_output=True)
        if run.stdout != (fixtures / f"chapter{chapter}-start.txt").read_bytes():
            problems.append(f"unexpected counterexample output from {start}:\n"
                            + run.stdout.decode() + run.stderr.decode())
    return problems


def check_axioms(pilot):
    problems = []
    for chapter in CHAPTERS:
        names = [name for path in sorted((pilot / f"Chapter{chapter}").glob("*.lean"))
                 for name in THEOREM.findall(path.read_text())]
        commands = [f"import Chapter{chapter}", *(f"#print axioms Chapter{chapter}.{n}" for n in names)]
        output = subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(commands) + "\n",
                                cwd=pilot, text=True, capture_output=True).stdout
        lines = output.splitlines()
        for name in names:
            prefix = f"'Chapter{chapter}.{name}' "
            if not {prefix + "does not depend on any axioms", prefix + "depends on axioms: [propext]"} & set(lines):
                problems.append(f"unapproved or missing axiom report for Chapter{chapter}.{name}:\n{output}")
    return problems


def check(pilot, fixtures):
    return check_sources(pilot) + check_outputs(pilot, fixtures) + check_axioms(pilot)


def main():
    pilot = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "pilot"
    fixtures = pilot.parent / "tests/fixtures/lean"
    problems = check(pilot, fixtures)
    if problems:
        print("\n\n".join(problems), file=sys.stderr)
        raise SystemExit(1)
    print("Learner project: First/Start outputs match the fixtures; sources finished; axioms approved.")


if __name__ == "__main__":
    main()
