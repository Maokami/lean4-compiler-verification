"""Assemble and audit the files that can be served from the textbook URL."""

import argparse
import hashlib
import io
import json
import shutil
import subprocess
import tempfile
import zipfile
from html import escape
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
import build_book
from feedback import feedback_panel

PUBLIC_FEEDBACK_URL: str | None = None
CHAPTERS = ("01", "02", "03", "04", "05", "06")
LANGS = ("ko", "en")
PRACTICE = (ROOT / "tools/practice-files.txt").read_text().splitlines()
PAGES = {
    f"{kind}{number}-{lang}.html"
    for number in CHAPTERS
    for lang in LANGS
    for kind in ("chapter", "solutions", "hints")
}
INDEXES = {
    "index.html",
    *(f"{kind}-{lang}.html" for kind in ("index", "practice") for lang in LANGS),
}
PUBLIC = PAGES | INDEXES | set(PRACTICE) | {"practice.zip"}
DIRECTORIES = {str(parent) for name in PUBLIC for parent in Path(name).parents} - {"."}
EXTERNAL = {
    "https://lean-lang.org/install/",
    "https://lean-lang.org/install/manual/",
}


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.ids = set()
        self.links = []
        self.feed(path.read_text())
        self.close()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key == "id":
                self.ids.add(value)
            if key in ("href", "src"):
                self.links.append(value)


def manifest(site):
    return {
        "source_commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip(),
        "lean_version": (ROOT / "pilot/lean-toolchain").read_text().strip(),
        "sha256": {
            name: hashlib.sha256((site / name).read_bytes()).hexdigest()
            for name in sorted(PUBLIC)
        },
    }


def practice_archive(site):
    """Use stable member metadata so rebuilding the same files yields identical bytes."""
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as archive:
        for name in PRACTICE:
            member = zipfile.ZipInfo(name)
            member.create_system = 3  # Keep the ZIP identical on Windows and Unix.
            member.external_attr = 0o100644 << 16
            archive.writestr(member, (site / name).read_bytes())
    return buffer.getvalue()


def verify(site):
    files = set()
    for path in site.rglob("*"):
        name = path.relative_to(site).as_posix()
        if path.is_symlink() or (path.is_dir() and name not in DIRECTORIES):
            raise ValueError(f"unexpected inventory entry: {name}")
        if path.is_file():
            files.add(name)
        elif not path.is_dir():
            raise ValueError(f"unexpected inventory entry: {name}")
    if files != PUBLIC | {"release.json"}:
        raise ValueError(
            f"inventory mismatch: {sorted(files ^ (PUBLIC | {'release.json'}))}"
        )
    if (site / "practice.zip").read_bytes() != practice_archive(site):
        raise ValueError("practice archive differs from allowlisted files")
    pages = {name: Page(site / name) for name in PAGES | INDEXES}
    for lang in LANGS:
        for number in CHAPTERS:
            chapter = f"chapter{number}-{lang}.html"
            exercises = {
                anchor
                for anchor in pages[chapter].ids
                if anchor.startswith(f"C{number}-")
            }
            starters = {
                f"pilot/exercises/{number}/{exercise}.lean" for exercise in exercises
            }
            listed = {
                path
                for path in PRACTICE
                if path.startswith(f"pilot/exercises/{number}/")
            }
            if starters != listed or not starters.issubset(
                pages[f"practice-{lang}.html"].links
            ):
                raise ValueError(f"incomplete practice files for {chapter}")
    for name, page in pages.items():
        for link in page.links:
            if link in EXTERNAL or (
                PUBLIC_FEEDBACK_URL and link == PUBLIC_FEEDBACK_URL
            ):
                continue
            target, _, anchor = link.partition("#")
            target = target or name
            if target not in PUBLIC or (
                anchor and (target not in pages or anchor not in pages[target].ids)
            ):
                raise ValueError(f"broken link in {name}: {link}")
    if json.loads((site / "release.json").read_text()) != manifest(site):
        raise ValueError("release manifest mismatch")


def link(name, label):
    return f'<a href="{escape(name)}">{escape(label)}</a>'


def index(site, name, lang, title, links, instructions=""):
    items = "".join(f"<li>{entry}</li>" for entry in links)
    (site / name).write_text(
        f'<!doctype html><html lang="{lang}"><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        f"<title>{title}</title><main><h1>{title}</h1>{instructions}<ul>{items}</ul></main></html>"
    )


def public_feedback(filename, lang):
    return feedback_panel(filename, lang, public=True, destination=PUBLIC_FEEDBACK_URL)


def first_session(page, lang, practice_link):
    repository, setup = {
        "ko": (
            "저장소 폴더에서 실행한다.",
            f"{practice_link} 페이지에서 ZIP을 내려받아 빈 폴더에 풀고 그 폴더에서 실행한다.",
        ),
        "en": (
            "Run these commands from the repository folder.",
            f"Open {practice_link} and extract the practice ZIP into an empty folder. Run these commands from that folder.",
        ),
    }[lang]
    return page.replace(repository, setup, 1)


def finish(site):
    for name in PRACTICE:
        source = ROOT / name
        if source.resolve() != source:
            raise ValueError(f"linked practice input: {name}")
        (site / name).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(source, site / name)
    (site / "practice.zip").write_bytes(practice_archive(site))
    index(
        site,
        "index.html",
        "ko",
        "Lean 4와 컴파일러 검증 · Lean 4 and Compiler Verification",
        [link("index-ko.html", "한국어"), link("index-en.html", "English")],
    )
    for lang, title, introduction, contents, practice, instruction in (
        (
            "ko",
            "Lean 4와 컴파일러 검증",
            "실습 프로젝트 Toy JAX의 텐서 언어와 컴파일러를 만들고 Lean 4로 정확성을 증명합니다.",
            "목차",
            "실습 파일",
            "ZIP을 빈 폴더에 풀면 아래의 모든 파일이 준비됩니다.",
        ),
        (
            "en",
            "Lean 4 and Compiler Verification",
            "Build the Toy JAX tensor language and its compiler, then prove the compiler correct in Lean 4.",
            "Contents",
            "Practice files",
            "Extract the ZIP into an empty folder to get all the files listed below.",
        ),
    ):
        toc = f"index-{lang}.html"
        practice_page = f"practice-{lang}.html"
        nav = link(toc, contents) + " · " + link(practice_page, practice)
        chapters = []
        for number in CHAPTERS:
            name = f"chapter{number}-{lang}.html"
            path = site / name
            page = path.read_text()
            if number == "01":
                page = first_session(page, lang, link(practice_page, practice))
            chapter_title = page.split("<title>", 1)[1].split("</title>", 1)[0]
            chapters.append(link(name, chapter_title))
            path.write_text(page.replace("<main>", f"<main><nav>{nav}</nav>", 1))
        index(
            site,
            toc,
            lang,
            title,
            [
                *chapters,
                link(practice_page, practice),
                link("index.html", "한국어 / English"),
            ],
            f"<p>{introduction}</p><h2>{contents}</h2>",
        )
        index(
            site,
            practice_page,
            lang,
            practice,
            [link("practice.zip", "실습 전체 다운로드 (ZIP)" if lang == "ko" else "Download all practice files (ZIP)"),
             *(link(name, name) for name in PRACTICE)],
            f"<nav>{link(toc, contents)}</nav><p>{instruction}</p>",
        )
    (site / "release.json").write_text(json.dumps(manifest(site), indent=2) + "\n")


def build(out):
    if out.exists() or out.is_symlink():
        raise ValueError(f"choose a fresh directory: {out}")
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        site = Path(temp) / "site"
        build_book.build(site, render_feedback=public_feedback)
        finish(site)
        verify(site)
        site.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["build", "verify"])
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    (build if args.mode == "build" else verify)(args.directory)
