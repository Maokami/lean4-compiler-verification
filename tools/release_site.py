"""Build and audit the public reader edition served from the textbook URL.

    build OUT    run verso/build_site.py --public into a fresh OUT, then verify it
    verify SITE  re-check a built directory before it is published

The verification reads only the directory, the practice file list and this
checkout's commit. It requires the exact file inventory, the release.json
hashes, the public feedback mode, approved external links only, and the site
structure checked by verso/check_site.py (both editions, exercises, internal
links and anchors).
"""

import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VERSO = ROOT / "verso"
sys.path.insert(0, str(VERSO))
import check_site  # noqa: E402
import lean_playground  # noqa: E402

PRACTICE = [n for n in (ROOT / "tools/practice-files.txt").read_text().splitlines() if n.strip()]
CHAPTERS = [f"{n:02}" for n in check_site.CHAPTERS]
# Top-level entries of the site: the book pages and the assets that Verso writes.
TOP_FILES = {
    "index.html", "practice.zip", "release.json", "LICENSE", "LICENSE-CC-BY-4.0.txt",
    "book.css", "verso-vars.css", "toc-resize.js", "xref.json", "-verso-docs.json",
}
TOP_DIRS = {
    *(f"chapter-{n}" for n in CHAPTERS),
    "part-1", "part-2", "part-3", "contributions",
    "ko", "preface", "glossary", "licenses", "practice", "pilot", "static", "lean",
    "find", "search", "-verso-data", "-verso-search", "workbooks",
}
LEAN_FILES = {"index.html", "source.css", *(f"Ch{n}.html" for n in CHAPTERS)}
# The workbook files of an exercise (verso/workbooks.py): starters and one descriptor per edition.
WORKBOOK_FILE = re.compile(r"workbooks/chapter-([0-9]{2})/(C([0-9]{2})-[A-Z]+)\.(?:lean|standalone\.lean|en\.json|ko\.json)")
# Files of the directories that this repository generates, beyond Verso's assets.
CHAPTER_FILES = {"index.html", "reader-location.json"}
# Exact files of the other generated directories. An editorial file copied into
# one of them must not reach the public site.
KNOWN_FILES = {
    "ko/index.html", "ko/search-passages.json", "ko/terms.json", "ko/practice/index.html",
    "preface/index.html", "ko/preface/index.html",
    "part-1/index.html", "part-2/index.html", "part-3/index.html",
    "ko/part-1/index.html", "ko/part-2/index.html", "ko/part-3/index.html",
    "glossary/index.html", "ko/glossary/index.html",
    "contributions/index.html", "ko/contributions/index.html",
    "licenses/index.html", "practice/index.html",
    "find/index.html", "search/index.html",
}
# Verso's generated assets, by the names it writes.
VERSO_ASSETS = re.compile(
    r"-verso-data/(?:popper\.min\.js(?:\.map)?|tippy-bundle\.umd\.min\.js(?:\.map)?|tippy-border\.css"
    r"|katex/(?:katex\.css|katex\.js|math\.js|fonts/KaTeX_[A-Za-z0-9_-]+\.(?:ttf|woff2?)))"
    r"|-verso-search/(?:searchIndex(?:_[0-9]+(?:\.[0-9a-f]+)?)?\.js|search-(?:box|config|highlight|init|page)\.(?:js|css)"
    r"|domain-(?:display\.css|mappers\.(?:d\.ts|js))|elasticlunr\.min\.js|fuzzysort\.(?:d\.ts|min\.js)"
    r"|jsconfig\.json|licenses\.md|README\.txt|unicode-input(?:-component)?\.min\.js)"
)
# Public pages may link outside the site only to these locations.
DISCUSSIONS = "https://github.com/Maokami/lean4-compiler-verification/discussions"
LEAN_GITHUB_TREE = "https://github.com/Maokami/lean4-compiler-verification/tree/main/verso/ToyJaxBook"
LEAN_GITHUB_BLOB = "https://github.com/Maokami/lean4-compiler-verification/blob/main/verso/ToyJaxBook/"
PDF_RELEASES = "https://github.com/Maokami/lean4-compiler-verification/releases/download/pdf-latest"
# Cited sources in the chapters, each allowed as one exact document (not its whole site).
CITED_SOURCES = (
    "https://maokami.github.io/lean4-dependent-types/",
    "https://maokami.github.io/programming-languages/",
    "https://xavierleroy.org/courses/DSSS-2017/slides.pdf",
    "https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf",
    # Chapter 1, Further reading.
    "https://maokami.github.io/programming-languages/chapter-01/index.html",
    "https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Defs.html",
    # Chapter 3, Further reading.
    "https://concrete-semantics.org/",
    # Chapter 4, Further reading.
    "https://maokami.github.io/programming-languages/chapter-06/index.html",
    # Chapter 8, Further reading.
    "https://docs.jax.dev/en/latest/_autosummary/jax.eval_shape.html",
    "https://numpy.org/doc/stable/user/basics.broadcasting.html",
)
EXTERNAL = (
    "https://lean-lang.org/",
    "https://live.lean-lang.org/",
    DISCUSSIONS,
    LEAN_GITHUB_TREE,
    LEAN_GITHUB_BLOB,
    PDF_RELEASES,
    lean_playground.CODESPACES_URL,
    *CITED_SOURCES,
)
# The license page credits Lean, Verso, bundled fonts, and the libraries in the generated site.
LICENSE_PAGE_EXTERNAL = (
    "https://lean-lang.org", "https://github.com/leanprover/", "https://www.apache.org/licenses/",
    "https://katex.org/", "https://popper.js.org/", "https://atomiks.github.io/tippyjs/",
    "http://elasticlunr.com/", "https://github.com/farzher/fuzzysort", "https://www.w3.org/WAI/ARIA/apg/",
    "https://github.com/orioncactus/pretendard", "https://juliamono.netlify.app",
    "https://scripts.sil.org/OFL", "https://openfontlicense.org",
    "https://creativecommons.org/licenses/by/4.0/",
)
# Public files name the source repository only for Discussions, formalization Lean source
# tree/blob links, and public PDF release downloads (never /issues or /pulls).
SOURCE_REPOSITORY = re.compile(
    r'github\.com/Maokami/lean4-compiler-verification(?![-\w])'
    r'(?!/discussions\b|/tree/main/verso/ToyJaxBook\b|/blob/main/verso/ToyJaxBook/|/releases/download/pdf-latest\b|")'
)


class Links(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.urls = []
        self.panels = []
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        self.urls += [a[key] for key in ("href", "src", "action") if a.get(key)]
        if tag == "aside" and "reader-feedback" in (a.get("class") or ""):
            self.panels.append(a)


def source_commit():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def lean_version():
    return (VERSO / "lean-toolchain").read_text().strip()


def manifest(site, commit):
    names = sorted(p.relative_to(site).as_posix() for p in site.rglob("*") if p.is_file())
    return {
        "source_commit": commit,
        "lean_version": lean_version(),
        "sha256": {
            name: hashlib.sha256((site / name).read_bytes()).hexdigest()
            for name in names if name != "release.json"
        },
    }


def check_names(names):
    """Require the allowed layout: no hidden or unknown entries, every practice file once."""
    names = set(names)
    for name in sorted(names):
        parts = name.split("/")
        top = parts[0]
        allowed = all(part and not part.startswith(".") for part in parts) and (
            (len(parts) == 1 and top in TOP_FILES)
            or (len(parts) > 1 and top in TOP_DIRS)
        )
        if top == "pilot":
            allowed = allowed and name in PRACTICE
        elif top == "static":
            allowed = allowed and "/".join(parts[1:]) in check_site.STATIC
        elif top == "lean":
            allowed = allowed and len(parts) == 2 and parts[1] in LEAN_FILES
        elif top.startswith("chapter-") or (top == "ko" and len(parts) > 1 and parts[1].startswith("chapter-")):
            chapter = parts[1] if top == "ko" else top
            allowed = (allowed and parts[-1] in CHAPTER_FILES and len(parts) == (2 if top != "ko" else 3)
                       and chapter in {f"chapter-{n}" for n in CHAPTERS})
        elif top == "workbooks":
            match = WORKBOOK_FILE.fullmatch(name)
            allowed = (allowed and match is not None and match[1] == match[3] and match[1] in CHAPTERS
                       and f"pilot/exercises/{match[1]}/{match[2]}.lean" in PRACTICE)
        elif top in ("-verso-data", "-verso-search"):
            allowed = allowed and VERSO_ASSETS.fullmatch(name) is not None
        elif len(parts) > 1:
            allowed = allowed and name in KNOWN_FILES
        if not allowed:
            raise ValueError(f"unexpected inventory entry: {name}")
    missing = sorted(set(PRACTICE) - names)
    if missing:
        raise ValueError(f"inventory mismatch: missing {missing[:5]}")


def inventory(site):
    """Regular files under the site, refusing links, devices and hidden entries."""
    files, directories = set(), set()
    for path in sorted(site.rglob("*")):
        name = path.relative_to(site).as_posix()
        mode = path.lstat().st_mode
        if stat.S_ISREG(mode):
            files.add(name)
        elif stat.S_ISDIR(mode):
            directories.add(name)
        else:
            raise ValueError(f"unexpected inventory entry: {name}")
    check_names(files)
    # Every directory holds an allowed file, so no empty or stray directory is published.
    used = {parent.as_posix() for name in files for parent in Path(name).parents} - {"."}
    for name in sorted(directories - used):
        raise ValueError(f"unexpected inventory entry: {name}")
    return files


def check_manifest(site, files, commit):
    release = json.loads((site / "release.json").read_text())
    if set(release) != {"source_commit", "lean_version", "sha256"}:
        raise ValueError("release manifest mismatch: fields")
    if set(release["sha256"]) != files - {"release.json"}:
        listed = set(release["sha256"]) ^ (files - {"release.json"})
        raise ValueError(f"inventory mismatch with release.json: {sorted(listed)[:5]}")
    for name, digest in release["sha256"].items():
        if hashlib.sha256((site / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"release manifest mismatch: {name}")
    if release["lean_version"] != lean_version():
        raise ValueError("release manifest mismatch: lean_version")
    if release["source_commit"] != commit:
        raise ValueError(f"release manifest mismatch: source_commit {release['source_commit']} is not {commit}")


def check_public(site, files):
    """The public edition keeps drafts local and links only to approved external pages.

    The source repository appears only as its Discussions (reader questions and chapter threads).
    """
    playground_url, _ = lean_playground.playground_config()
    playground_prefix = (f"{playground_url}/#",) if playground_url else ()
    for name in sorted(files):
        if not name.endswith((".html", ".js", ".json", ".css", ".txt")):
            continue
        text = (site / name).read_text(encoding="utf-8", errors="replace")
        if SOURCE_REPOSITORY.search(text):
            raise ValueError(f"source repository link outside Discussions in {name}")
        if not name.endswith(".html"):
            continue
        page = Links(text)
        for url in page.urls:
            allowed = EXTERNAL + playground_prefix + (LICENSE_PAGE_EXTERNAL if name == "licenses/index.html" else ())
            if re.match(r"(?:[a-z][a-z0-9+.-]*:)?//", url, re.I) and not url.startswith(allowed):
                raise ValueError(f"unapproved external link in {name}: {url}")
        for panel in page.panels:
            if panel.get("data-destination") != "copy" or panel.get("data-issue-url"):
                raise ValueError(f"feedback in {name} is not the public copy-only draft")


def check_starters(site):
    """Each chapter offers exactly the starter files that the practice list publishes."""
    for n in CHAPTERS:
        text = (site / f"chapter-{n}/index.html").read_text()
        offered = {f"pilot/exercises/{n}/{e}.lean" for e in re.findall(rf'<h3 id="(C{n}-[A-Z]+)">', text)}
        listed = {p for p in PRACTICE if p.startswith(f"pilot/exercises/{n}/")}
        if not offered or offered != listed:
            raise ValueError(f"incomplete practice files for chapter-{n}: {sorted(offered ^ listed)}")


def check_structure(site, files):
    check_public(site, files)
    check_starters(site)
    try:
        check_site.check(site, PRACTICE)
    except (AssertionError, KeyError, ValueError, OSError) as error:
        raise ValueError(f"site structure check failed: {error!r}") from error


def verify(site, commit=None):
    site = Path(site)
    if site.is_symlink() or not site.is_dir():
        raise ValueError(f"not a site directory: {site}")
    files = inventory(site)
    check_manifest(site, files, commit or source_commit())
    check_structure(site, files)


def build(out):
    out = Path(out).absolute()
    if out.exists() or out.is_symlink():
        raise ValueError(f"choose a fresh directory: {out}")
    with tempfile.TemporaryDirectory(dir=out.parent, prefix=f".{out.name}-release-") as temp:
        site = Path(temp) / "site"
        subprocess.run([sys.executable, str(VERSO / "build_site.py"), "--out", str(site), "--public"],
                       check=True, env={**os.environ, "TOYJAX_PUBLIC": "1"})
        verify(site)
        site.rename(out)
    print(f"Public edition verified and written to {out}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=["build", "verify"])
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    try:
        (build if args.mode == "build" else verify)(args.directory)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{type(error).__name__}: {error}\n")
    if args.mode == "verify":
        print(f"Verified {args.directory}: inventory, release.json, public links and site structure.")
