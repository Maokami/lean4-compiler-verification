"""Lean workbooks: open each exercise in the browser with autosave (template v0.7.1).

Every exercise section of a chapter page gets the template's workbook view after its
starter command. The view loads a descriptor from ``workbooks/`` and runs the
exercise's starter in the book's project on the shared Playground, which keeps the
reader's work per book, edition, chapter, exercise and revision in the browser.

For each exercise the site gets, in ``workbooks/chapter-NN/``:

* ``EXERCISE.lean``: the learner's starter ``pilot/exercises/NN/EXERCISE.lean`` as it is.
  The Playground project has the learner modules, so ``import ChapterNN`` works there.
* ``EXERCISE.standalone.lean``: the same starter with the Core files of chapters 0..NN
  in front, for the official Playground, which has none of the book's modules. It has
  no autosave and gets only the starter code.
* ``EXERCISE.en.json`` and ``EXERCISE.ko.json``: one descriptor per edition.

The revision is a digest of the Lean toolchain, the starter and the learner modules of
chapters 0..NN (``pilot/ChapterKK.lean`` and ``pilot/ChapterKK/**/*.lean``), the
environment a saved solution runs against. A change to any of them, such as a chapter PR
that renames or removes a Core declaration, starts a new revision for that chapter and
the later ones: the reader gets the new starter, and earlier work stays available to
import instead of being restored against modules it no longer compiles with. The official
Playground project is derived from the toolchain, so it follows the book's Lean version.
"""
import hashlib
from html import escape
import json
from pathlib import Path
import re

from book_lean import PILOT

ROOT = Path(__file__).resolve().parent
CONFIG = ROOT / 'workbooks.json'
BOOK_ID = 'lean4-compiler-verification'
ID = re.compile(r'[A-Za-z0-9][A-Za-z0-9._-]{0,127}')
EXERCISE = re.compile(r'C[0-9]{2}-[A-Z]+')
HEAD_TAGS = ('<link rel="stylesheet" href="static/workbook-views.css">'
             '<script type="module" src="static/workbook-views.mjs"></script>')
IMPORT = re.compile(r'^import [A-Za-z0-9_.]+\n', re.M)
LEADING_IMPORTS = re.compile(r'^(?:import [^\n]*\n)+')
TOOLCHAIN = re.compile(r'leanprover/lean4:(v4\.[0-9]+\.[0-9]+)')


def config(path=CONFIG):
    data = json.loads(Path(path).read_text())
    if set(data) != {'editor', 'project'}:
        raise ValueError(f'{path}: expected editor and project')
    if not re.fullmatch(r'https://[a-z0-9.-]+/', data['editor']):
        raise ValueError(f'{path}: editor must be an https origin ending in /')
    if not ID.fullmatch(data['project']):
        raise ValueError(f'{path}: invalid project')
    return data


def toolchain(pilot=PILOT):
    return (pilot / 'lean-toolchain').read_text().strip()


def fallback_project(toolchain):
    """The official Playground project of a Lean release: leanprover/lean4:vX.Y.Z -> lean-vX.Y.Z."""
    match = TOOLCHAIN.fullmatch(toolchain)
    if not match:
        raise ValueError(f'Unsupported Lean toolchain for the official Playground: {toolchain}')
    return f'lean-{match[1]}'


def environment(n, pilot=PILOT):
    """The learner modules of chapters 0..n, as paths relative to the pilot project."""
    paths = []
    for k in range(n + 1):
        root = pilot / f'Chapter{k:02}.lean'
        if not root.is_file():
            raise ValueError(f'Missing learner module: {root}')
        paths.append(root)
        paths.extend(sorted((pilot / f'Chapter{k:02}').rglob('*.lean')))
    return [p.relative_to(pilot).as_posix() for p in paths]


def starters(n):
    """The exercises of chapter n, as (name, starter path), in name order."""
    folder = PILOT / 'exercises' / f'{n:02}'
    result = [(p.stem, p) for p in sorted(folder.glob('*.lean'))]
    for name, _ in result:
        if not EXERCISE.fullmatch(name) or not name.startswith(f'C{n:02}-'):
            raise ValueError(f'Unexpected exercise starter: {folder / name}.lean')
    return result


def standalone(n, starter):
    """The starter preceded by the Core files of chapters 0..n, without imports.

    Each Core file sits in its own section so that its top-level ``open`` commands end
    with it, as they do at the end of an imported module.
    """
    parts = []
    for k in range(n + 1):
        core = (PILOT / f'Chapter{k:02}' / 'Core.lean').read_text()
        parts.append(f'-- pilot/Chapter{k:02}/Core.lean\nsection\n{IMPORT.sub("", core).strip()}\nend\n')
    parts.append(f'-- pilot/exercises/{n:02}/{starter.name}\n{LEADING_IMPORTS.sub("", starter.read_text())}')
    return '\n'.join(parts)


def revision(n, source, pilot=PILOT):
    """A digest of the toolchain, the starter and every learner module of chapters 0..n."""
    digest = hashlib.sha256()
    entries = [('lean-toolchain', toolchain(pilot)), ('starter', source)]
    entries += [(path, (pilot / path).read_text()) for path in environment(n, pilot)]
    for label, text in entries:
        data = text.encode()
        digest.update(f'{label}\n{len(data)}\n'.encode() + data)
    return digest.hexdigest()[:16]


def descriptor(settings, n, name, edition, source):
    return {
        'book': BOOK_ID,
        'edition': edition,
        'chapter': f'chapter-{n:02}',
        'exercise': name,
        'revision': revision(n, source),
        'starter': f'./{name}.lean',
        'fallbackStarter': f'./{name}.standalone.lean',
        'editor': settings['editor'],
        'project': settings['project'],
        'fallbackProject': fallback_project(toolchain()),
    }


def write_workbooks(site, chapters, settings=None):
    """Write the starters and both editions' descriptors of every exercise."""
    settings = settings or config()
    for n in chapters:
        folder = site / 'workbooks' / f'chapter-{n:02}'
        folder.mkdir(parents=True, exist_ok=True)
        for name, starter in starters(n):
            source = starter.read_text()
            (folder / f'{name}.lean').write_text(source)
            (folder / f'{name}.standalone.lean').write_text(standalone(n, starter))
            for edition in ('en', 'ko'):
                data = descriptor(settings, n, name, edition, source)
                (folder / f'{name}.{edition}.json').write_text(json.dumps(data, indent=2) + '\n')


def section_end(html, start):
    """The end of the exercise section that starts at its heading."""
    end = html.find('</section>', start)
    if end < 0:
        raise ValueError('Exercise section not closed')
    return end


def add_workbook_views(html, n, edition):
    """Put a workbook view after the starter command of every exercise of the page."""
    prefix = '../' if edition == 'en' else '../../'
    count = 0
    for name, _ in starters(n):
        heading = html.find(f'<h3 id="{name}">')
        if heading < 0:
            raise ValueError(f'chapter-{n:02} ({edition}): no section for exercise {name}')
        end = section_end(html, heading)
        command = re.compile(rf'<pre\b[^>]*>[^<]*exercises/{n:02}/{re.escape(name)}\.lean[^<]*</pre>')
        found = list(command.finditer(html, heading, end))
        if len(found) != 1:
            raise ValueError(f'chapter-{n:02} ({edition}): expected one starter command for {name}')
        path = f'{prefix}workbooks/chapter-{n:02}/{name}.{edition}.json'
        view = (f'<div class="workbook" data-workbook-exercise="{escape(name)}"'
                f' data-workbook-descriptor="{escape(path, quote=True)}"></div>')
        at = found[0].end()
        html = html[:at] + view + html[at:]
        count += 1
    if count and HEAD_TAGS not in html:
        html = html.replace('</head>', HEAD_TAGS + '</head>', 1)
    return html


def install_workbooks(stage, chapters, korean_chapters, settings=None):
    """Write workbooks/ and add the views to the English and the published Korean chapters."""
    write_workbooks(stage, chapters, settings)
    for n in chapters:
        pages = [(stage / f'chapter-{n:02}' / 'index.html', 'en')]
        if n in korean_chapters:
            pages.append((stage / 'ko' / f'chapter-{n:02}' / 'index.html', 'ko'))
        for page, edition in pages:
            page.write_text(add_workbook_views(page.read_text(), n, edition))
