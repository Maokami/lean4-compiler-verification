"""Run the learner submission checks in one copy of pilot/.

Every unchanged starter in exercises/NN/ must fail pilot/check_exercise.py, and a
leftover reader draft with an axiom must not affect a check (check_starters.py).
Plausible wrong answers derived from the book's solutions must fail with the
check's message and without showing the answer, bypasses that drop the import
must be blocked, and a few correct answers written differently must still pass
(check_wrong_answers.py). The copy contains no book sources, so the checker cannot
depend on them. That the book's own solutions pass is checked by verso/check_learner.py.
"""
from pathlib import Path
from tempfile import TemporaryDirectory

import sys

from check_starters import check_starters
from check_wrong_answers import check_wrong_answers
from workspace import copy_workspace

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "verso"))
from book_lean import CHAPTERS  # noqa: E402

with TemporaryDirectory() as directory:
    copy = copy_workspace(Path(directory))
    count = check_starters(copy)
    cases = check_wrong_answers(copy)
print(f"Learner submission checks passed: {count} starters fail and {cases} wrong or "
      f"alternative answers get the expected verdicts for chapters {CHAPTERS[0]}-{CHAPTERS[-1]}.")
