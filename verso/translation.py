"""Plan and check Korean translations against the English manuscript and the glossary.

Each Korean chapter ``ToyJaxBook/Translations/ChNN.lean``, the Korean preface
``ToyJaxBook/Translations/Preface.lean``, the part introductions
``ToyJaxBook/Translations/Part{1,2,3}Intro.lean``, and the Korean glossary
``ToyJaxBook/Translations/Glossary.lean`` start with two lines
that fingerprint the English source and the glossary entries it uses:

    -- English SHA-256: <64 hex digits>
    -- Terminology SHA-256: <64 hex digits>

A unit is *current* when both fingerprints match, *stale* when either differs or the
header is absent, and *missing* when the Korean file does not exist. Only current units are
published in the Korean edition, and every current manuscript unit must pass
``check_pair`` (or ``verify_glossary`` for the glossary table).
"""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
# The chapter numbers, as in verso/book_lean.py. This file runs alone as the trusted
# fingerprint tool (scripts/translation_intake.py), so it keeps its own copy of the literal.
CHAPTERS = range(0, 11)
PARTS = (1, 2, 3)
BOOK = ROOT / 'ToyJaxBook'
KOREAN = BOOK / 'Translations'
ROW = re.compile(r'^\*\n  \* (.+)\n  \* (.+)\n  \* (.+)\n  \* (.+)$', re.M)
# Code fences (Lean, leanOutput and plain shell blocks), inline math and code,
# and link destinations must survive translation unchanged.
PROTECTED = re.compile(r'```[^\n]*\n.*?\n```|\$\$?`[^`]+`|`[^`]+`|\]\([^ )]+\)', re.S)
HEADER = re.compile(r'-- English SHA-256: ([0-9a-f]{64})\n-- Terminology SHA-256: ([0-9a-f]{64})\n')
KOREAN_CHAR = re.compile('[가-힣]')
EXERCISE = re.compile(r'\bC\d\d-[A-Z]+\b')
# Dotted version or section numbers.
NUMBER = re.compile(r'(?<![0-9])\d+(?:\.\d+)+')
INLINE_CODE = re.compile(r'`[^`\n]+`')
STRUCTURE = ('import ', 'open ', '%%%', 'tag :=', 'file :=', 'number :=', ':::')
# Directives whose positional title string is localized in Korean.
LOCALIZED_DIRECTIVE = re.compile(r'^(::::?(?:proofExercise|disclosure))\s+"([^"]+)"$')
# The Korean chapter imports the Korean module of an earlier chapter.
KOREAN_IMPORT = re.compile(r'^import ToyJaxBook\.Translations\.(Ch\d\d|Part[123]Intro)$')
ENGLISH_IMPORT = re.compile(r'^import ToyJaxBook\.(Ch\d\d|Part[123]Intro)$')
# Command templates whose placeholder words the Korean edition translates.
LOCALIZED_CODE = {'`Copy-Item 원본 사본`': '`Copy-Item source destination`'}
POLICY_KEYS = {'evidence', 'forbidden', 'source_aliases', 'check_mentions'}


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


@lru_cache(maxsize=1)
def terms():
    """The published glossary supplies the preferred spellings; term-evidence.json adds policy."""
    records = {}
    text = (BOOK / 'Glossary.lean').read_text()
    for table in re.findall(r':::table \+header\n(.*?)\n:::', text, re.S):
        rows = ROW.findall(table)
        if len(rows) != table.splitlines().count('*'):
            raise ValueError('Unparsed glossary row')
        for english, korean, meaning, first_use in rows[1:]:
            if english in records:
                raise ValueError(f'Duplicate glossary entry: {english}')
            records[english] = dict(en=english, ko=korean, meaning=meaning, first_use=first_use,
                                    forbidden=[], evidence=[])
    policy = json.loads((ROOT / 'term-evidence.json').read_text())
    for name, extra in policy.items():
        if name not in records:
            raise ValueError(f'{name}: term policy for an entry missing from the glossary')
        if set(extra) - POLICY_KEYS:
            raise ValueError(f'{name}: glossary policy cannot override the published entry')
        # Evidence is optional in this book. When an entry cites a source, it must be complete.
        for entry in extra.get('evidence', []):
            if (not all(entry.get(k) for k in ('source', 'locator', 'kind', 'url'))
                    or not entry['url'].startswith('https://')):
                raise ValueError(f'{name}: incomplete terminology evidence')
        records[name].update(extra)
    return records


@lru_cache(maxsize=None)
def term_pattern(name, aliases=()):
    forms = re.sub(r' \([^)]*\)$', '', name).split(' / ') + list(aliases)
    return re.compile(r'(?<!\w)(?:' + '|'.join(map(re.escape, forms)) + r')(?:s|es)?(?!\w)', re.I)


def relevant_terms(source):
    return [entry for name, entry in terms().items()
            if term_pattern(name, tuple(entry.get('source_aliases', []))).search(source)]


def stamps(source):
    vocabulary = [(r['en'], r['ko'], r['forbidden'], r.get('check_mentions', False),
                   r.get('source_aliases', [])) for r in relevant_terms(source)]
    return digest(source), digest(json.dumps(sorted(vocabulary), ensure_ascii=False))


def header(source):
    code, vocabulary = stamps(source)
    return f'-- English SHA-256: {code}\n-- Terminology SHA-256: {vocabulary}\n'


def chapter_paths(n):
    name = f'Ch{n:02}.lean'
    return BOOK / name, KOREAN / name


def preface_paths():
    return BOOK / 'Preface.lean', KOREAN / 'Preface.lean'


def part_paths(k):
    name = f'Part{k}Intro.lean'
    return BOOK / name, KOREAN / name


def glossary_paths():
    return BOOK / 'Glossary.lean', KOREAN / 'Glossary.lean'


def pair_state(en, ko):
    if not ko.exists() or not en.exists():
        return 'missing'
    found = HEADER.match(ko.read_text())
    return 'current' if found and found.groups() == stamps(en.read_text()) else 'stale'


def state(n):
    # A file without fingerprints has not been checked against any English revision.
    return pair_state(*chapter_paths(n))


def unstamped():
    return [n for n in CHAPTERS if chapter_paths(n)[1].exists()
            and not HEADER.match(chapter_paths(n)[1].read_text())]


def states():
    return {n: state(n) for n in CHAPTERS}


def queue():
    current = states()
    return [n for status in ('stale', 'missing') for n in current if current[n] == status]


def protected_lines(source):
    """Yield each non-empty line with protected tokens replaced and the tokens it held."""
    tokens = []

    def keep(match):
        tokens.append(match[0])
        return f'⟪{len(tokens) - 1}⟫'

    for line in PROTECTED.sub(keep, source).splitlines():
        if not line.strip():
            continue
        ids = re.findall(r'⟪(\d+)⟫', line)
        yield line, Counter(tokens[int(i)] for i in ids)


def english_imports(line):
    """Map a Korean chapter import back to the English module it mirrors."""
    found = KOREAN_IMPORT.match(line)
    return f'import ToyJaxBook.{found[1]}' if found else line


def same_tokens(english, korean, chapter_code):
    """Compare the protected tokens of two aligned units.

    Code blocks, math and link destinations must match exactly. Korean word order
    sometimes names a variable again, so a Korean unit may repeat inline code that
    the English chapter already uses, but it must keep every inline code span of
    the English unit.
    """
    def split(tokens, localize=False):
        exact, code = Counter(), Counter()
        for token, count in tokens.items():
            if INLINE_CODE.fullmatch(token):
                code[LOCALIZED_CODE.get(token, token) if localize else token] += count
            else:
                exact[token] += count
        return exact, code
    (en_exact, en_code), (ko_exact, ko_code) = split(english), split(korean, localize=True)
    if en_exact != ko_exact or en_code - ko_code:
        return False
    return all(token in chapter_code for token in ko_code - en_code)


FIXED_VALUE = re.compile(r'\(\s*[−-]?\d+\s*,\s*[−-]?\d+\s*\)|\d+\s*×\s*\d+'
                         r'|\\\[(?:[^\]\\]|\\\[|\\\])*?\\\]\\\]|\\\[[^\\\]]*\\\]')
DIGITS = re.compile(r'[−-]?\d+')


def _plain(text):
    # Protected tokens (code, math, links) are compared separately.
    return re.sub(r'⟪\d+⟫', ' ', text).replace('−', '-')


def fixed_values(text):
    return [re.sub(r'\s+', '', value) for value in FIXED_VALUE.findall(_plain(text))]


def digits(text):
    return DIGITS.findall(_plain(text))


def check_pair(english, korean):
    """Raise ValueError unless the Korean manuscript mirrors the English one unit by unit."""
    en, ko = list(protected_lines(english)), list(protected_lines(korean))
    chapter_code = set(INLINE_CODE.findall(english))
    if len(en) != len(ko):
        raise ValueError(f'Different number of manuscript units ({len(en)} EN vs {len(ko)} KO)')
    forbidden = {v for row in terms().values() for v in row['forbidden']}
    required = [(term_pattern(r['en'], tuple(r.get('source_aliases', []))), r['ko'])
                for r in terms().values() if r.get('check_mentions')]
    for i, ((a, src), (b, dst)) in enumerate(zip(en, ko), 1):
        if not same_tokens(src, dst, chapter_code):
            raise ValueError(f'Unit {i}: changed formula, code, or link destination')
        if KOREAN_IMPORT.match(a) or ENGLISH_IMPORT.match(b):
            raise ValueError(f'Unit {i}: the Korean chapter must import Korean chapter modules')
        loc_a, loc_b = LOCALIZED_DIRECTIVE.match(a), LOCALIZED_DIRECTIVE.match(b)
        if loc_a or loc_b:
            if not (loc_a and loc_b and loc_a[1] == loc_b[1]):
                raise ValueError(f'Unit {i}: changed localized directive structure')
            if re.search('[A-Za-z]{2}', EXERCISE.sub('', loc_a[2])) and not KOREAN_CHAR.search(loc_b[2]):
                raise ValueError(f'Unit {i}: missing Korean prose in directive summary')
            for alias in forbidden:
                if alias in loc_b[2]:
                    raise ValueError(f'Unit {i}: glossary forbids {alias}')
            continue
        if a.startswith(STRUCTURE) or a == '*':
            if a != english_imports(b):
                raise ValueError(f'Unit {i}: changed Verso structure')
            continue
        if b.startswith(STRUCTURE):
            raise ValueError(f'Unit {i}: changed Verso structure')
        prefix = r'^(?:#doc \(Manual\) |#+ |\s*\* |\d+\. )?'
        if re.match(prefix, a)[0] != re.match(prefix, b)[0]:
            raise ValueError(f'Unit {i}: changed heading or list structure')
        if Counter(EXERCISE.findall(a)) != Counter(EXERCISE.findall(b)):
            raise ValueError(f'Unit {i}: changed exercise ID')
        # Exercise IDs are the same in both languages, so they are not prose.
        if re.search('[A-Za-z]{2}', EXERCISE.sub('', a)) and not KOREAN_CHAR.search(b):
            raise ValueError(f'Unit {i}: missing Korean prose')
        if Counter(NUMBER.findall(a)) != Counter(NUMBER.findall(b)):
            raise ValueError(f'Unit {i}: changed version or section number')
        # Coordinates (i, j), shapes 2×3 and matrix rows mean the same thing in both
        # editions; Korean may repeat one, but must not change or drop it.
        if set(fixed_values(a)) != set(fixed_values(b)):
            raise ValueError(f'Unit {i}: changed coordinate, shape or matrix entries')
        # English writes small counts as words, so only its digits are compared:
        # every number the English unit states must still appear in the Korean unit.
        missing = set(digits(a)) - set(digits(b))
        if missing:
            raise ValueError(f'Unit {i}: number {min(missing)} missing from the Korean prose')
        for alias in forbidden:
            if alias in b:
                raise ValueError(f'Unit {i}: glossary forbids {alias}')
        # An exercise ID such as C08-ERROR names a file, so its word is not a glossary term.
        for pattern, preferred in required:
            if pattern.search(EXERCISE.sub('', a)) and preferred not in b:
                raise ValueError(f'Unit {i}: missing preferred term {preferred}')
        for label in re.findall(r'\*([a-zA-Z][a-zA-Z -]+)\*', a):
            entry = terms().get(label.lower())
            if entry and entry['ko'] not in b:
                raise ValueError(f"Unit {i}: {label} requires {entry['ko']}")


def verify(n):
    en, ko = chapter_paths(n)
    if state(n) != 'current':
        raise ValueError(f'Chapter {n}: out of date or missing')
    try:
        check_pair(en.read_text(), HEADER.sub('', ko.read_text(), count=1))
    except ValueError as error:
        raise ValueError(f'Chapter {n}: {error}') from None


def verify_preface():
    """The Korean preface is published only when it is current, and then it must be aligned."""
    en, ko = preface_paths()
    if pair_state(en, ko) != 'current':
        raise ValueError('Preface: out of date or missing. Check it against Preface.lean, '
                         'then add the header from --preface')
    try:
        check_pair(en.read_text(), HEADER.sub('', ko.read_text(), count=1))
    except ValueError as error:
        raise ValueError(f'Preface: {error}') from None


def verify_part(k):
    """Each Korean part introduction is published when current and must mirror Part{k}Intro.lean."""
    en, ko = part_paths(k)
    if pair_state(en, ko) != 'current':
        raise ValueError(f'Part {k}: out of date or missing. Check it against Part{k}Intro.lean, '
                         f'then add the header from --part {k}')
    try:
        check_pair(en.read_text(), HEADER.sub('', ko.read_text(), count=1))
    except ValueError as error:
        raise ValueError(f'Part {k}: {error}') from None


def verify_glossary():
    """Verify Translations/Glossary.lean against Glossary.lean row-for-row."""
    en, ko = glossary_paths()
    if pair_state(en, ko) != 'current':
        raise ValueError('Glossary: out of date or missing. Check it against Glossary.lean, '
                         'then add the header from --glossary')
    en_text = en.read_text()
    ko_text = HEADER.sub('', ko.read_text(), count=1)
    en_tables = re.findall(r':::table \+header\n(.*?)\n:::', en_text, re.S)
    ko_tables = re.findall(r':::table \+header\n(.*?)\n:::', ko_text, re.S)
    if len(en_tables) != 1 or len(ko_tables) != 1:
        raise ValueError('Glossary: expected exactly one :::table +header block')
    en_rows = ROW.findall(en_tables[0])
    ko_rows = ROW.findall(ko_tables[0])
    if len(en_rows) != len(ko_rows):
        raise ValueError(f'Glossary: row count mismatch ({len(en_rows)} EN vs {len(ko_rows)} KO)')
    forbidden = {v for row in terms().values() for v in row['forbidden']}
    links = re.compile(r'\]\(([^ )]+)\)')
    for idx, (er, kr) in enumerate(zip(en_rows[1:], ko_rows[1:]), 1):
        if er[0] != kr[0] or er[1] != kr[1]:
            raise ValueError(f'Glossary row {idx}: headword or Korean equivalent differs ({er[:2]} vs {kr[:2]})')
        if not KOREAN_CHAR.search(kr[2]):
            raise ValueError(f'Glossary row {idx} ({er[0]}): meaning must be translated into Korean')
        if links.findall(er[3]) != links.findall(kr[3]):
            raise ValueError(f'Glossary row {idx} ({er[0]}): first-use link destination differs')
        for alias in forbidden:
            if alias in kr[2] or alias in kr[3]:
                raise ValueError(f'Glossary row {idx} ({er[0]}): glossary forbids {alias}')


def stamp_pair(en, ko):
    body = HEADER.sub('', ko.read_text(), count=1)
    ko.write_text(header(en.read_text()) + body)


def preface(source=None):
    """The English preface: the root document from its title to the first chapter include."""
    source = source if source is not None else (ROOT / 'ToyJaxBook.lean').read_text()
    start = source.index('#doc (Manual)')
    end = source.index('\n{include ', start)
    return source[start:end].strip()


def home_stamp():
    return f'<!-- English preface SHA-256: {digest(preface())} -->'


def stamp_home():
    path = KOREAN / 'home.html'
    text = re.sub(r'^<!-- English preface SHA-256: [0-9a-f]{64} -->\n', '', path.read_text())
    path.write_text(home_stamp() + '\n' + text)


def check_home():
    if home_stamp() not in (KOREAN / 'home.html').read_text().splitlines():
        raise ValueError('Review the Korean home against ToyJaxBook.lean, then update its --home-stamp')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--stamp', action='store_true',
                        help='write the computed SHA-256 header into the selected Korean file')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--chapter', type=int, choices=CHAPTERS,
                         help='print (or --stamp) the fingerprint header for a chapter')
    options.add_argument('--check', type=int, choices=CHAPTERS, help='check one current translation')
    options.add_argument('--queue', action='store_true', help='list stale, then missing chapters')
    options.add_argument('--terms', action='store_true', help='print the glossary data')
    options.add_argument('--preface', action='store_true',
                         help='print (or --stamp) the fingerprint header for the preface')
    options.add_argument('--part', type=int, choices=PARTS,
                         help='print (or --stamp) the fingerprint header for Part{1,2,3}Intro')
    options.add_argument('--glossary', action='store_true',
                         help='print (or --stamp) the fingerprint header for Translations/Glossary.lean')
    options.add_argument('--home-stamp', action='store_true',
                         help='print (or --stamp) the fingerprint comment for Translations/home.html')
    args = parser.parse_args()
    try:
        if args.chapter is not None or args.preface or args.part is not None or args.glossary:
            pair = (preface_paths() if args.preface
                    else part_paths(args.part) if args.part is not None
                    else glossary_paths() if args.glossary
                    else chapter_paths(args.chapter))
            if args.stamp:
                stamp_pair(*pair)
            source = pair[0].read_text()
            print(header(source), end='')
            print(json.dumps(relevant_terms(source), ensure_ascii=False, indent=2))
        elif args.check is not None:
            verify(args.check)
            print(f'Chapter {args.check}: Korean translation is current and aligned')
        elif args.home_stamp:
            if args.stamp:
                stamp_home()
            print(home_stamp())
        elif args.terms:
            print(json.dumps(list(terms().values()), ensure_ascii=False, indent=2))
        elif args.queue:
            print(' '.join(f'{n:02}' for n in queue()))
        else:
            check_home()
            changed = set()
            if os.environ.get('TRANSLATION_BASE'):
                paths = subprocess.check_output(
                    ['git', 'diff', '--name-only', '--diff-filter=AMR',
                     os.environ['TRANSLATION_BASE'] + '...HEAD', '--', 'verso/ToyJaxBook/Translations'],
                    cwd=ROOT.parent, text=True).splitlines()
                changed = {Path(p).name for p in paths}
            for n in CHAPTERS:
                if chapter_paths(n)[1].name in changed or state(n) == 'current':
                    verify(n)
            preface_state = pair_state(*preface_paths())
            if preface_paths()[1].name in changed or preface_state == 'current':
                verify_preface()
            elif preface_state == 'stale' and not HEADER.match(preface_paths()[1].read_text()):
                raise ValueError('Missing English or terminology fingerprint in the Korean preface. '
                                 'Check it, then add the header from --preface.')
            for k in PARTS:
                en_p, ko_p = part_paths(k)
                if not en_p.exists() and not ko_p.exists():
                    continue
                part_state = pair_state(en_p, ko_p)
                if ko_p.name in changed or part_state == 'current':
                    verify_part(k)
                elif part_state == 'stale' and ko_p.exists() and not HEADER.match(ko_p.read_text()):
                    raise ValueError(f'Missing English or terminology fingerprint in Korean Part {k}.')
            en_g, ko_g = glossary_paths()
            if ko_g.exists():
                gl_state = pair_state(en_g, ko_g)
                if ko_g.name in changed or gl_state == 'current':
                    verify_glossary()
                elif gl_state == 'stale' and not HEADER.match(ko_g.read_text()):
                    raise ValueError('Missing English or terminology fingerprint in Korean glossary.')
            print('Korean preface' + ('' if preface_state == 'current' else f' ({preface_state}, waiting)'),
                  'and current Korean chapters verified. Outstanding chapters:', *queue())
            if unstamped():
                raise ValueError('Missing English or terminology fingerprint in chapters '
                                 + ' '.join(f'{n:02}' for n in unstamped())
                                 + '. Check each one, then add the header from --chapter N.')
    except ValueError as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()
