"""Build the public site that an English-only merge produces.

Copies the workspace, changes one prose sentence of an English chapter (default 3)
without re-stamping its Korean translation, and builds the public edition into OUT.
That Korean chapter then waits for its translation, exactly as after merging an
English correction before the translation proposal. With --terminology it instead
adds one source alias to the terminology policy of a glossary term that every chapter
uses (the plural "matrices" of "matrix" unless the policy already has it), so every
Korean chapter waits, including the last current one. The policy's existing entries
and aliases stay. The general site tests and the browser tests run on these sites
too (tools/verify.sh, book.yml).

The chapter states of the edited copy go to OUT.translation-states.json, and the five
built Korean pages must agree with them (tests/site_states.py); the site tests read
the same file before they skip a check that needs a current Korean chapter.

Usage: python3 tests/english_only_site.py OUT [--chapter N | --terminology]
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "lean"))
from workspace import copy_workspace  # noqa: E402
import site_states  # noqa: E402

DEFAULT_CHAPTER = 3
EDIT = " This sentence stands for an English-only correction."


def edit_english(root, chapter):
    path = root / f"verso/ToyJaxBook/Ch{chapter:02}.lean"
    text = path.read_text()
    # The first prose sentence after the chapter's metadata, in the chapter introduction.
    body = text.index("%%%\n", text.index("%%%\n", text.index("#doc (Manual)")) + 4) + 4
    match = re.compile(r"^[A-Z][^\n]*[.?]$", re.M).search(text, body)
    if not match:
        raise ValueError(f"no prose sentence to edit in chapter {chapter}")
    path.write_text(text[:match.end()] + EDIT + text[match.end():])


# Glossary terms (with their current source aliases) that every chapter mentions.
EVERYWHERE = """import json, translation
sources = [translation.chapter_paths(n)[0].read_text() for n in translation.CHAPTERS]
print(json.dumps({name: entry.get("source_aliases", []) for name, entry in translation.terms().items()
                  if all(translation.term_pattern(name, tuple(entry.get("source_aliases", []))).search(s)
                         for s in sources)}))"""
PREFERRED = {"matrix": ["matrices"], "shape": ["tensor shape"]}


def edit_terminology(root):
    """Add one unregistered source alias to a term used in every chapter; return (term, alias)."""
    everywhere = json.loads(subprocess.check_output([sys.executable, "-c", EVERYWHERE],
                                                    cwd=root / "verso", text=True))
    terms = [t for t in PREFERRED if t in everywhere] + sorted(set(everywhere) - set(PREFERRED))
    term, alias = next((t, a) for t in terms
                       for a in PREFERRED.get(t, []) + [f"{t} variant {i}" for i in range(1, 10)]
                       if a not in everywhere[t])
    path = root / "verso/term-evidence.json"
    policy = json.loads(path.read_text())
    entry = policy.setdefault(term, {})
    entry["source_aliases"] = entry.get("source_aliases", []) + [alias]
    path.write_text(json.dumps(policy, ensure_ascii=False, indent=2) + "\n")
    return term, alias


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("out", type=Path)
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--chapter", type=int, default=DEFAULT_CHAPTER, choices=site_states.CHAPTERS)
    which.add_argument("--terminology", action="store_true",
                       help="change one terminology policy line so that every chapter waits")
    args = parser.parse_args()
    out = args.out.absolute()
    chapters = site_states.CHAPTERS if args.terminology else [args.chapter]
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        copy_workspace(root, verso=True)
        if args.terminology:
            term, alias = edit_terminology(root)
        else:
            edit_english(root, args.chapter)
        states = json.loads(subprocess.check_output(
            [sys.executable, "-c", "import json, translation; print(json.dumps(translation.states()))"],
            cwd=root / "verso", text=True))
        not_stale = [n for n in chapters if states[str(n)] != "stale"]
        if not_stale:
            raise SystemExit(f"chapters {not_stale} are not stale: {states}")
        subprocess.run([sys.executable, "verso/build_site.py", "--public", "--out", str(out)], cwd=root, check=True)
    site_states.sidecar(out).write_text(json.dumps(states) + "\n")
    try:
        site_states.current_chapters(out)
    except ValueError as error:
        raise SystemExit(f"the built site does not match the edited copy: {error}")
    what = f"terminology alias {alias!r} of {term!r}, every chapter" if args.terminology else f"chapter {args.chapter}"
    print(f"English-only site ({what}) written to {out}")


if __name__ == "__main__":
    main()
