"""Copy a built site and regenerate its feedback panels for another destination.

Usage: python3 tests/feedback_variant.py SITE OUT issue|copy [INTAKE_ENDPOINT INTAKE_SITEKEY]
"""
import json
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import build_site  # noqa: E402

PANEL = re.compile(
    r'<aside class="reader-feedback[^"]*".*?</aside>'
    r'<link rel="stylesheet" href="static/composer\.css">'
    r'<script defer src="static/study-math\.js"></script>'
    r'<script defer src="static/composer\.js"></script>'
    r'<script defer src="static/study\.js"></script>',
    re.S,
)


def main():
    args = [arg for arg in sys.argv[1:] if arg != "--discussions"]
    site, out, destination, *intake = args
    site, out = Path(site), Path(out)
    shutil.copytree(site, out)
    commit = json.loads((site / "release.json").read_text())["source_commit"]
    settings = {"endpoint": intake[0], "sitekey": intake[1]} if intake else None
    titles = build_site.titles()
    for path in sorted(out.glob("chapter-*/index.html")) + sorted(out.glob("ko/chapter-*/index.html")):
        page = path.read_text()
        number = int(path.parent.name.removeprefix("chapter-"))
        ko = path.parent.parent.name == "ko"
        panel = build_site.feedback_panel(number, ko, commit, destination, intake=settings, title=titles[number])
        page, count = PANEL.subn(lambda _: panel, page)
        if count != (1 if "<main" in page else 0):
            raise SystemExit(f"{path}: expected one feedback panel, found {count}")
        path.write_text(page)


if __name__ == "__main__":
    main()
