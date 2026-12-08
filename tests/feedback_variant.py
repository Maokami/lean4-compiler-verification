"""Copy a built site and regenerate its feedback panels for another destination.

Usage: python3 tests/feedback_variant.py SITE OUT issue|copy [INTAKE_ENDPOINT INTAKE_SITEKEY] [--discussions]

The browser tests build one site and use this to try the private issue form, the
reader intake and the Discussions panel (with the fixed test IDs below) without
rebuilding the book. The panels come from
verso/build_site.py's feedback_panel, the function the build itself uses.
"""
import json
import re
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import build_site  # noqa: E402

# Node IDs for the Discussions panel; tests answer the GitHub API and giscus themselves.
DISCUSSIONS = {"repo_id": "R_test0001", "question_category_id": "DIC_testQA01",
               "chapter_category_id": "DIC_testGE01"}
PANEL = re.compile(r'<aside class="reader-feedback[^"]*".*?</aside><link rel="stylesheet" href="static/feedback.css">'
                   r'<script defer src="static/feedback.js"></script>', re.S)


def main():
    args = sys.argv[1:]
    discussions = DISCUSSIONS if "--discussions" in args else None
    site, out, destination, *intake = [arg for arg in args if arg != "--discussions"]
    site, out = Path(site), Path(out)
    shutil.copytree(site, out)
    commit = json.loads((site / "release.json").read_text())["source_commit"]
    settings = {"endpoint": intake[0], "sitekey": intake[1]} if intake else None
    titles = build_site.titles()
    for path in sorted(out.glob("chapter-*/index.html")) + sorted(out.glob("ko/chapter-*/index.html")):
        page = path.read_text()
        number = int(path.parent.name.removeprefix("chapter-"))
        ko = path.parent.parent.name == "ko"
        panel = build_site.feedback_panel(number, ko, commit, destination, intake=settings,
                                          discussions=discussions, title=titles[number])
        page, count = PANEL.subn(lambda _: panel, page)
        if count != (1 if "<main>" in page else 0):
            raise SystemExit(f"{path}: expected one feedback panel, found {count}")
        path.write_text(page)


if __name__ == "__main__":
    main()
