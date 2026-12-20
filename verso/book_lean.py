"""Read the Lean blocks, exercises and solutions of the Verso manuscripts."""
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent
BOOK = ROOT / "ToyJaxBook"
PILOT = REPO / "pilot"
# The chapter numbers, 0 to 10 (.github/book.json: chapter_zero); the build, the site checks
# and the tests import them from here. This file and verso/translation.py run alone as trusted
# tools, so each keeps the literal; verso/tests/test_translation.py holds both to book.json.
CHAPTERS = range(0, 11)

BLOCK = re.compile(r"^```lean(?=[ \n])(?P<options>[^\n]*)\n(?P<code>.*?)^```$", re.M | re.S)
HEADING = re.compile(r"^(?P<level>#+) (?P<title>[^\n]+)\n%%%\n(?P<meta>[^%]*?)\n%%%$", re.M | re.S)
TAG = re.compile(r'^tag := "([^"]+)"$', re.M)
EXERCISE = re.compile(r"C\d\d-[A-Z]+")
# A top-level command that the learner project and the book must both contain.
DECLARATION = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable) )*"
    r"(?:inductive|structure|abbrev|def|theorem|instance|example)\b", re.M)


def chapter_path(n, korean=False):
    return BOOK / ("Translations" if korean else "") / f"Ch{n:02}.lean"


def lean_blocks(source):
    """Yield (options, code, offset) for each elaborated Lean block."""
    for match in BLOCK.finditer(source):
        yield match["options"].strip(), match["code"], match.start()


def flag(options, name):
    """Return Verso's value for a boolean block option written as +name or -name."""
    found = re.search(r"(?:^|\s)([+-])" + name + r"(?:\s|$)", options)
    return None if found is None else found[1] == "+"


def shown_code(source):
    """Code that the chapter presents as part of the running development."""
    return [code for options, code, _ in lean_blocks(source)
            if flag(options, "keep") is not False and not flag(options, "error")
            and flag(options, "show") is not False]


def chunks(code):
    """Split Lean code into top-level declarations separated by blank lines."""
    text = re.sub(r"^-- book:\w+\n", "", code, flags=re.M)
    for part in re.split(r"\n\s*\n", text):
        part = part.strip("\n")
        if DECLARATION.match(part):
            yield part.rstrip()


def sections(source):
    """Map each tagged heading to the source between it and the next heading."""
    heads = list(HEADING.finditer(source))
    result = {}
    for here, after in zip(heads, heads[1:] + [None]):
        tag = TAG.search(here["meta"])
        if tag:
            end = after.start() if after else len(source)
            result[tag[1]] = (here["level"], here["title"], source[here.end():end])
    return result


def exercises(source):
    """Exercise IDs in the order the chapter presents them."""
    return [tag for tag in sections(source) if EXERCISE.fullmatch(tag)]


def solutions(source):
    """Map each exercise ID to the code of its solution block."""
    found = {}
    for tag, (_, _, body) in sections(source).items():
        if tag.startswith("sol-"):
            blocks = [code for options, code, _ in lean_blocks(body) if flag(options, "keep") is False]
            if len(blocks) != 1:
                raise ValueError(f"{tag}: expected one solution block with -keep")
            found[tag.removeprefix("sol-")] = blocks[0]
    return found


def starter_header(path):
    """Imports and opens that precede the first declaration of a starter file."""
    lines = []
    for line in path.read_text().splitlines():
        if line.startswith(("import ", "open ")) or not line.strip():
            lines.append(line)
            continue
        break
    return "\n".join(lines).strip("\n")
