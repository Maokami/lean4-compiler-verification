#!/usr/bin/env python3
"""Verify that every third-party file shipped in site/ is covered by license notices."""

from __future__ import annotations

import fnmatch
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SITE = ROOT / "site"
NOTICES_REL = "static/THIRD-PARTY-NOTICES.txt"

FIRST_PARTY_PATTERNS = (
    "index.html",
    "404.html",
    ".nojekyll",
    "LICENSE",
    "LICENSE-CC-BY-4.0.txt",
    "release.json",
    "xref.json",
    "practice.zip",
    "find/**",
    "search/**",
    "preface/**",
    "part-[1-3]/**",
    "chapter-[0-1][0-9]/**",
    "glossary/**",
    "licenses/**",
    "contributions/**",
    "practice/**",
    "ko/**",
    "lean/**",
    "pilot/**",
    "workbooks/**",
    "-verso-docs.json",
    "static/THIRD-PARTY-NOTICES.txt",
    "static/composer.css",
    "static/composer.js",
    "static/reader.css",
    "static/reader.js",
    "static/study.js",
    "static/study-math.js",
    "static/ui-next.js",
    "static/term-popover.js",
    "static/korean-search.js",
    "static/textbook-ui.css",
    "static/lean-playground.css",
    "static/lean-playground.js",
    "static/workbook.html",
    "static/workbook-drafts.mjs",
    "static/workbook-views.mjs",
    "static/workbook-views.css",
    "static/glossary-index.json",
    "static/command-index.json",
    "static/xref-index.json",
    "static/reader-notes.json",
    "static/open-notes.json",
    "static/favicon.svg",
)

THIRD_PARTY_RULES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("katex", (
        "-verso-data/katex/katex.js",
        "-verso-data/katex/katex.css",
    )),
    ("katex-fonts", (
        "-verso-data/katex/fonts/KaTeX_*",
    )),
    ("popper", (
        "-verso-data/popper.min.js",
        "-verso-data/popper.min.js.map",
    )),
    ("tippy", (
        "-verso-data/tippy-bundle.umd.min.js",
        "-verso-data/tippy-bundle.umd.min.js.map",
        "-verso-data/tippy-border.css",
    )),
    ("elasticlunr", (
        "-verso-search/elasticlunr.min.js",
    )),
    ("fuzzysort", (
        "-verso-search/fuzzysort.min.js",
        "-verso-search/fuzzysort.d.ts",
    )),
    ("w3c-combobox", (
        "-verso-search/search-box.js",
        "-verso-search/licenses.md",
    )),
    ("unicode-input", (
        "-verso-search/unicode-input.min.js",
        "-verso-search/unicode-input-component.min.js",
    )),
    ("juliamono", (
        "static/fonts/JuliaMono-*.woff2",
        "static/fonts/JuliaMono-LICENSE.txt",
    )),
    ("pretendard", (
        "static/fonts/PretendardVariable.woff2",
        "static/fonts/Pretendard-LICENSE.txt",
    )),
    ("verso", (
        "book.css",
        "verso-vars.css",
        "toc-resize.js",
        "-verso-data/katex/math.js",
        "-verso-search/*",
    )),
)

REQUIRED_SECTIONS: dict[str, tuple[str, ...]] = {
    "katex": ("Khan Academy", "Permission is hereby granted", "THE SOFTWARE IS PROVIDED"),
    "katex-fonts": ("Design Science", "Khan Academy", "Reserved Font Names KaTeX_AMS", "[ofl]"),
    "popper": ("Federico Zivolo", "Permission is hereby granted", "THE SOFTWARE IS PROVIDED"),
    "tippy": ("atomiks", "Permission is hereby granted", "THE SOFTWARE IS PROVIDED"),
    "elasticlunr": ("Oliver Nightingale", "Wei Song", "Permission is hereby granted"),
    "fuzzysort": ("Stephen Kamenar", "Permission is hereby granted"),
    "w3c-combobox": (
        "Editable Combobox With Both List and Inline Autocomplete Example",
        "World Wide Web Consortium",
        "https://www.w3.org/copyright/software-license-2023/",
        "Software and Document License - 2023 Version",
    ),
    "unicode-input": ("@leanprover/unicode-input", "Apache License", "[apache]"),
    "verso": ("Lean FRO", "Apache License", "[apache]"),
    "juliamono": ("cormullion", "Reserved Font Name JuliaMono", "[ofl]"),
    "pretendard": ("Kil Hyung-jin", "Reserved Font Name Pretendard", "[ofl]"),
    "apache": ("Apache License", "Version 2.0, January 2004", "4. Redistribution."),
    "ofl": ("SIL OPEN FONT LICENSE Version 1.1", "PREAMBLE", "PERMISSION & CONDITIONS", "DISCLAIMER"),
}

COMPANION_FILES = (
    "static/THIRD-PARTY-NOTICES.txt",
    "static/fonts/JuliaMono-LICENSE.txt",
    "static/fonts/Pretendard-LICENSE.txt",
    "-verso-search/licenses.md",
)


def _matches(rel: str, pattern: str) -> bool:
    if "/**" in pattern:
        prefix = pattern.split("/**", 1)[0]
        parts = rel.split("/", 1)
        return fnmatch.fnmatchcase(parts[0], prefix)
    return fnmatch.fnmatchcase(rel, pattern)


def classify(rel: str) -> str | None:
    for pat in FIRST_PARTY_PATTERNS:
        if _matches(rel, pat):
            return "first-party"
    for section, patterns in THIRD_PARTY_RULES:
        for pat in patterns:
            if _matches(rel, pat):
                return section
    return None


def parse_sections(text: str) -> dict[str, str]:
    headers = list(re.finditer(r"^\[([a-z0-9-]+)\]\s+[^\n]+$", text, flags=re.M))
    sections: dict[str, str] = {}
    for idx, match in enumerate(headers):
        end = headers[idx + 1].start() if idx + 1 < len(headers) else len(text)
        sections[match.group(1)] = text[match.start():end]
    return sections


def check_site_licenses(site: Path) -> list[str]:
    errors: list[str] = []
    if not site.is_dir():
        return [f"Site directory does not exist: {site}"]

    for rel in COMPANION_FILES:
        if not (site / rel).is_file():
            errors.append(f"Missing required license companion file: {rel}")

    notices_path = site / NOTICES_REL
    if not notices_path.is_file():
        return errors
    notices_text = notices_path.read_text(encoding="utf-8")
    sections = parse_sections(notices_text)

    for section_id, phrases in REQUIRED_SECTIONS.items():
        body = sections.get(section_id)
        if body is None:
            errors.append(f"{NOTICES_REL} is missing section [{section_id}]")
            continue
        for phrase in phrases:
            if phrase not in body:
                errors.append(f"{NOTICES_REL} [{section_id}] is missing required text: {phrase!r}")

    files = sorted(p.relative_to(site).as_posix() for p in site.rglob("*") if p.is_file())
    seen_sections: set[str] = set()
    unclassified: list[str] = []
    for rel in files:
        owner = classify(rel)
        if owner is None:
            unclassified.append(rel)
        elif owner != "first-party":
            seen_sections.add(owner)

    if unclassified:
        sample = ", ".join(unclassified[:10])
        more = f" (+{len(unclassified) - 10} more)" if len(unclassified) > 10 else ""
        errors.append(
            f"Unclassified shipped files (classify as first-party or add license notice): {sample}{more}"
        )

    for section_id in sorted(seen_sections):
        if section_id not in sections:
            errors.append(f"Shipped files use [{section_id}] but {NOTICES_REL} has no [{section_id}] section")

    for html_rel in ("licenses/index.html", "ko/licenses/index.html"):
        page = site / html_rel
        if not page.is_file():
            continue
        html = page.read_text(encoding="utf-8")
        if "THIRD-PARTY-NOTICES.txt" not in html:
            errors.append(f"{html_rel} does not link to THIRD-PARTY-NOTICES.txt")

    return errors


def check_source_licenses(repo: Path = ROOT) -> list[str]:
    errors: list[str] = []
    for rel in (
        "LICENSE",
        "LICENSE-CC-BY-4.0.txt",
        "verso/static/THIRD-PARTY-NOTICES.txt",
        "verso/static/fonts/JuliaMono-Regular.woff2",
        "verso/static/fonts/JuliaMono-Bold.woff2",
        "verso/static/fonts/JuliaMono-LICENSE.txt",
        "verso/static/fonts/PretendardVariable.woff2",
        "verso/static/fonts/Pretendard-LICENSE.txt",
        "verso/ToyJaxBook/Licenses.lean",
    ):
        if not (repo / rel).is_file():
            errors.append(f"Missing required source license/font file: {rel}")
    notices_path = repo / "verso" / NOTICES_REL
    if notices_path.is_file():
        sections = parse_sections(notices_path.read_text(encoding="utf-8"))
        for section_id, phrases in REQUIRED_SECTIONS.items():
            body = sections.get(section_id)
            if body is None:
                errors.append(f"verso/{NOTICES_REL} is missing section [{section_id}]")
                continue
            for phrase in phrases:
                if phrase not in body:
                    errors.append(f"verso/{NOTICES_REL} [{section_id}] is missing required text: {phrase!r}")
    licenses_lean = repo / "verso/ToyJaxBook/Licenses.lean"
    if licenses_lean.is_file():
        lean_text = licenses_lean.read_text(encoding="utf-8")
        for required in ("Pretendard", "JuliaMono", "THIRD-PARTY-NOTICES.txt"):
            if required not in lean_text:
                errors.append(f"verso/ToyJaxBook/Licenses.lean is missing {required!r}")
    return errors


def main(argv: list[str] | None = None) -> int:
    args = argv if argv is not None else sys.argv[1:]
    errors = check_source_licenses(ROOT)
    if args:
        site = Path(args[0])
        errors.extend(check_site_licenses(site))
        label = f"source + {site}"
    elif DEFAULT_SITE.is_dir():
        errors.extend(check_site_licenses(DEFAULT_SITE))
        label = f"source + {DEFAULT_SITE}"
    else:
        label = "source"
    if errors:
        for err in errors:
            print(f"LICENSE ERROR: {err}", file=sys.stderr)
        return 1
    print(f"Third-party license check passed ({label})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
