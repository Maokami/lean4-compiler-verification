"""Which Korean chapters a built site publishes in full, checked against its manuscript.

A stale translation is published as a waiting page (id="original"). Checks that need a
current Korean chapter skip only when the manuscript the site was built from has none,
and only after the rendered pages agree with that manuscript; otherwise a renderer
that turned current chapters into waiting pages would pass by skipping.

The manuscript states come from SITE.translation-states.json, which
tests/english_only_site.py writes next to a site it builds from an edited copy, or else
from this checkout's verso/translation.py (tools/release_site.py builds from it).

Usage: python3 tests/site_states.py SITE   (prints the current Korean chapters as JSON)
"""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))
from book_lean import CHAPTERS  # noqa: E402
STATES = "import json, translation; print(json.dumps(translation.states()))"


def sidecar(site):
    return Path(f"{Path(site).resolve()}.translation-states.json")


def manuscript(site):
    path = sidecar(site)
    text = path.read_text() if path.exists() else subprocess.check_output(
        [sys.executable, "-c", STATES], cwd=ROOT / "verso", text=True)
    return {int(n): state for n, state in json.loads(text).items()}


def rendered(site):
    pages = {n: (Path(site) / f"ko/chapter-{n:02}/index.html").read_text() for n in CHAPTERS}
    return {n: "waiting" if 'id="original"' in text else "current" for n, text in pages.items()}


def current_chapters(site):
    """The current Korean chapters, after checking the pages against the manuscript."""
    expected, pages = manuscript(site), rendered(site)
    wrong = [n for n in CHAPTERS if (expected[n] == "current") != (pages[n] == "current")]
    if wrong:
        raise ValueError(f"Korean chapters {wrong} disagree with the manuscript: "
                         f"manuscript {expected}, pages {pages}")
    return [n for n in CHAPTERS if pages[n] == "current"]


if __name__ == "__main__":
    try:
        print(json.dumps(current_chapters(sys.argv[1])))
    except ValueError as error:
        raise SystemExit(str(error))
