"""Anchors of the chapter pages that readers may have linked to.

`verso/published-anchors.json` lists, per chapter page, the section tags and passage IDs
of the editions published so far. An edit that drops one of them must keep the old link
working: `build_site.install_moved_anchors` sends a passage whose text changed to its
section, and every other loss needs an entry in `verso/moved-anchors.json`.
`check_site.check_published_anchors` verifies both editions of a built site against the list.

Record the anchors of a built site (the list only grows):

    python3 verso/published_anchors.py SITE
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SNAPSHOT = ROOT / 'published-anchors.json'

ID = re.compile(r'\bid="([^"]+)"')
PASSAGE = re.compile(r'-p-[0-9a-f]{12}(?:-\d+)?$')
# Generated per build (Verso, the Lean highlighter, declaration spans) or page chrome.
GENERATED = re.compile(r'--verso-|tactic-state-|.*___')
CHROME = {'toc', 'toggle-toc', 'toggle-toc-click', 'study-together'}


def page_anchors(text):
    """Section tags and passage IDs of one chapter page."""
    return {anchor for anchor in ID.findall(text)
            if anchor not in CHROME and not GENERATED.match(anchor)}


def section_of(anchor):
    """The section tag that a passage ID starts with, or None for a tag."""
    section = PASSAGE.sub('', anchor)
    return section if section != anchor else None


def load(path=None):
    path = path or SNAPSHOT
    return {page: set(anchors) for page, anchors in json.loads(path.read_text()).items()} if path.exists() else {}


def record(site, path=SNAPSHOT):
    snapshot = load(path)
    for page in sorted(Path(site).glob('chapter-*/index.html')):
        snapshot.setdefault(page.parent.name, set()).update(page_anchors(page.read_text()))
    path.write_text(json.dumps({page: sorted(anchors) for page, anchors in sorted(snapshot.items())},
                               indent=1, ensure_ascii=False) + '\n')
    return snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('site', type=Path, help='a built public site (English pages are read)')
    args = parser.parse_args()
    snapshot = record(args.site)
    print(f'{SNAPSHOT.name}: {sum(map(len, snapshot.values()))} anchors on {len(snapshot)} pages')


if __name__ == '__main__':
    sys.exit(main())
