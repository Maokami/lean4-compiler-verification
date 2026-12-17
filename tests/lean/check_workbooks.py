"""Elaborate the official Playground starter of every exercise with plain Lean.

The workbook of an exercise (verso/workbooks.py) also links to the official Playground,
which has none of the book's modules, with a starter that puts the Core files of the
chapters up to the exercise's in front of it. That starter must elaborate on its own,
with the pinned toolchain and nothing but Lean's core library: only its sorry warnings.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "verso"))
from book_lean import CHAPTERS, PILOT  # noqa: E402
from workbooks import standalone, starters  # noqa: E402


def elaborate(path):
    # Run from pilot/ so that elan picks the learner project's toolchain; no LEAN_PATH.
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    result = subprocess.run(["lean", str(path)], cwd=PILOT, env=env, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode != 0 or ": error" in output:
        return f"{path.name}:\n{output[-2000:]}"
    return None


with TemporaryDirectory() as directory:
    files = []
    for n in CHAPTERS:
        for name, starter in starters(n):
            path = Path(directory) / f"{name}.lean"
            path.write_text(standalone(n, starter))
            files.append(path)
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 2) as pool:
        failures = [f for f in pool.map(elaborate, files) if f]
if failures:
    sys.exit("Official Playground starters that do not elaborate:\n" + "\n".join(failures))
print(f"Official Playground starters elaborate on their own: {len(files)} exercises, "
      f"chapters {CHAPTERS[0]}-{CHAPTERS[-1]}.")
