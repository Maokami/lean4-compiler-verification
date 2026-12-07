"""Run every chapter's learner submission checks in one copy of pilot/.

Each check_chapterNN_release.py passes correct and incorrect submissions through
pilot/check_exercise.py (check_chapter01.py for Chapter 1) and requires the
expected verdict and messages, without revealing the solutions. The copy
contains no book sources, so the checker cannot depend on them.
"""
from pathlib import Path
from tempfile import TemporaryDirectory

from check_chapter01_release import check_chapter01_submissions
from check_chapter02_release import check_chapter02_submissions
from check_chapter03_release import check_chapter03_submissions
from check_chapter04_release import check_chapter04_submissions
from check_chapter05_release import check_chapter05_submissions
from check_chapter06_release import check_chapter06_submissions
from workspace import copy_workspace

with TemporaryDirectory() as directory:
    copy = copy_workspace(Path(directory))
    # A leftover reader draft in the project must not affect the checks.
    (copy / "MyExercise.lean").write_text("axiom readerDraft : False\n")
    for check in (check_chapter01_submissions, check_chapter02_submissions, check_chapter03_submissions,
                  check_chapter04_submissions, check_chapter05_submissions, check_chapter06_submissions):
        check(copy)
print("Learner submission checks passed for chapters 1-6.")
