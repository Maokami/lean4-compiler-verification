"""Render current manuscript fixtures for interface tests. The release build audits Lean."""
import sys
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import build_book


def render_pages(directory, feedback=build_book.feedback_panel):
    with patch.object(build_book, "audit"):
        for number, (sources, ids) in build_book.CHAPTERS.items():
            build_book.render_chapter(directory, number, sources, ids, render_feedback=feedback)


if __name__ == "__main__":
    render_pages(Path(sys.argv[1]))
