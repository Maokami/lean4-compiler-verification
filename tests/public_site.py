"""A small stand-in for the public edition, for tests that do not need a Lean build.

It has the layout of a real build (nested chapter directories, Verso assets, the
practice files and a release.json) but no book content, so tests that use it
replace release_site.check_structure.
"""
import json
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "verso"))
import release_site  # noqa: E402
from build_site import practice_archive  # noqa: E402

PAGES = {
    "index.html": '<!doctype html><a href="chapter-01/">Chapter 1</a><a href="ko/">한국어</a>',
    "chapter-01/index.html": '<!doctype html><h1 id="ch01">Values</h1><a href="../">Contents</a>',
    "chapter-01/reader-location.json": '{"anchors": ["ch01"]}\n',
    "ko/index.html": '<!doctype html><html lang="ko"><a href="chapter-01/">1장</a>',
    "ko/chapter-01/index.html": '<!doctype html><html lang="ko"><h1 id="ch01">값</h1>',
    "-verso-search/searchIndex_0.js": "window.index = [];\n",
    **{f"static/{name}": f"/* {name} */\n" for name in release_site.check_site.STATIC},
}


def write_site(site, commit):
    site.mkdir()
    for name, text in PAGES.items():
        (site / name).parent.mkdir(parents=True, exist_ok=True)
        (site / name).write_text(text)
    for name in release_site.PRACTICE:
        (site / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, site / name)
    (site / "practice.zip").write_bytes(practice_archive(site, release_site.PRACTICE))
    seal(site, commit)
    return site


def seal(site, commit):
    (site / "release.json").write_text(json.dumps(release_site.manifest(site, commit), indent=2) + "\n")
