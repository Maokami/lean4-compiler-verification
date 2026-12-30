"""Render accepted feedback records alongside their passages and in the contributions page."""
from collections import defaultdict
from datetime import datetime
from functools import lru_cache
import html
import json
import os
from pathlib import Path
import re
import unicodedata

from book_lean import CHAPTERS
from editions import course_nav, page_names, units
from korean_site import edition_link, korean_shell
from reader_answers import answer_text, disposition, validate_question

DIRECTORY = Path(__file__).resolve().parents[1] / 'feedback/reviews'
DEFAULT_OPEN_NOTES = Path(__file__).resolve().parents[1] / 'feedback/open-notes.json'
DISCUSSION_NOTES = DEFAULT_OPEN_NOTES.with_name('discussion-notes.json')
REPOSITORY = 'Maokami/lean4-compiler-verification'
REPO = 'https://github.com/Maokami/lean4-compiler-verification'
TARGET = re.compile(r'(?:ko/)?chapter-(0[0-9]|10)/#(ch[0-9]{2}(?:-[a-zA-Z0-9_]+)*|(?:sol-)?C[0-9]{2}-[A-Z]+)')
SOURCE = re.compile(re.escape(REPO) + r'/(issues|discussions)/([1-9][0-9]*)(?:#discussioncomment-[0-9]+)?')
ISSUE_URL = re.compile(re.escape(REPO) + r'/issues/([1-9][0-9]*)')
ANCHOR = re.compile(r'(?:ch(0[0-9]|10)(?:-[a-zA-Z0-9_]+)*|(?:sol-)?C(0[0-9]|10)-[A-Z]+)')
LABELS = {
    'change': 'Published correction',
    'no-change': 'Reviewed · no change',
    'needs-discussion': 'Further discussion',
}
KO_LABELS = {
    'change': '반영된 정정',
    'no-change': '검토 완료 · 원고 유지',
    'needs-discussion': '추가 논의',
}
GITHUB_LOGIN = re.compile(r'^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$', re.ASCII)
CREDIT_LINK = re.compile(
    r'://|\bwww\.|\b(?:mailto|javascript|data):'
    r'|\b[a-z0-9](?:[a-z0-9-]*[a-z0-9])?\.(?:com|org|net|io|dev|kr|edu|gov|co|me|ai|app|gg|xyz|info|biz|tv|cc|uk|jp|de|fr|cn|page|site|link|ly|to|sh|ac|or|re|go|ne)\b',
    re.I | re.ASCII,
)
CREDIT_AUTOLINK = re.compile(r'(?:^|[\s(\[{\'".,:;!?/])#\d+\b', re.ASCII)
CREDIT_FORBIDDEN = re.compile(r'[<>[\]`*_~\\|!#@]')
HEADING = re.compile(r'<h([123])\b[^>]*\bid="([^"]+)"[^>]*>(.*?)</h\1>', re.S)
PERMALINK_SPAN = re.compile(r'<span class="permalink-widget.*?</span>', re.S)


def unit_slug(unit):
    return f'chapter-{int(unit):02}'


def unit_tag(unit):
    return f'ch{int(unit):02}'


def unit_label_en(unit):
    return f'Chapter {int(unit)}'


def unit_label_ko(unit):
    return f'{int(unit)}장'


def validate_contributor(value):
    if value is None:
        return None
    if not isinstance(value, str) or not value or len(value) > 40:
        raise ValueError(f'Invalid contributor value: {value!r}')
    if value.startswith('@'):
        if not GITHUB_LOGIN.fullmatch(value[1:]):
            raise ValueError(f'Invalid contributor login: {value!r}')
        return value
    if (any(unicodedata.category(ch) in ('Cc', 'Cf') for ch in value)
            or CREDIT_FORBIDDEN.search(value)
            or CREDIT_LINK.search(value)
            or CREDIT_AUTOLINK.search(value)
            or value != ' '.join(value.split())):
        raise ValueError(f'Unsafe contributor display name: {value!r}')
    return value


def contributor_label(contributor, ko=False):
    if contributor:
        return contributor
    return '익명 독자' if ko else 'Anonymous reader'


def source_label(kind, number, ko=False):
    if ko:
        return f'{"이슈" if kind == "issues" else "토론"} #{number}'
    return f'{"Issue" if kind == "issues" else "Discussion"} #{number}'


def source_ref_html(kind, number, url, ko=False, *, public=False, label=None):
    """Format a reference to an Issue or Discussion; omit private Issue links on public builds."""
    text = html.escape(label or source_label(kind, number, ko))
    if public and kind == 'issues':
        return f'<span>{text}</span>'
    escaped_url = html.escape(url, quote=True)
    return f'<a href="{escaped_url}" target="_blank" rel="noopener noreferrer">{text}</a>'


def load_records(directory=DIRECTORY):
    directory = Path(directory)
    if not directory.is_dir():
        return []
    records = []
    for path in sorted(directory.glob('*.json')):
        record = json.loads(path.read_text(encoding='utf-8'))
        if record.get('smoke_test'):
            continue
        source = SOURCE.fullmatch(record['source_url'])
        target = TARGET.fullmatch(record['target'])
        if not source or not target or path.stem != record['key']:
            raise ValueError(f'Invalid feedback record {path}')
        record_unit = int(target[1])
        anchor = target[2]
        prefix = 'ch' + target[1]
        record['disposition'] = disposition(record)
        validate_question(record)
        if 'public_question' in record and not ISSUE_URL.fullmatch(record['source_url']):
            raise ValueError(f'Expected an Issue for {path}')
        if record.get('disposition') not in LABELS:
            raise ValueError(f'Invalid disposition in {path}')
        if 'contributor' not in record:
            raise ValueError(f'Review record {path.name} is missing contributor')
        contributor = validate_contributor(record.get('contributor'))
        records.append({
            **record,
            'path': path,
            'unit': record_unit,
            'prefix': prefix,
            'anchor': anchor,
            'source_kind': source[1],
            'source_number': int(source[2]),
            'contributor': contributor,
        })
    resolve_review_anchors(records)
    records.sort(key=lambda r: (
        int(r['unit']), 0 if r['source_kind'] == 'issues' else 1, r['source_number'], r['key']
    ))
    return records


def resolve_review_anchors(records):
    successors = defaultdict(set)
    review_aliases = set()
    for record in records:
        previous = record.get('previous_anchors', [])
        if not isinstance(previous, list) or (previous and record['disposition'] != 'change'):
            raise ValueError(f'Invalid previous_anchors in {record["path"].name}')
        prefix = re.escape(record['prefix'])
        for old in previous:
            if not isinstance(old, str) or not re.fullmatch(rf'{prefix}(?:-[a-z0-9]+)*-p-[a-z0-9-]+', old):
                raise ValueError(f'Invalid passage alias {old}')
            target = record['anchor']
            if target in successors[old]:
                raise ValueError(f'Duplicate passage alias {old}')
            review_aliases.add(old)
            successors[old].add(target)

    @lru_cache(maxsize=None)
    def final(anchor, trail=frozenset()):
        if anchor in trail:
            raise ValueError(f'Cyclic passage alias {anchor}')
        targets = successors.get(anchor)
        if not targets:
            return anchor
        ends = {final(target, trail | {anchor}) for target in targets}
        if len(ends) != 1:
            raise ValueError(f'Conflicting passage alias {anchor}')
        return ends.pop()

    aliases_by_target = defaultdict(list)
    for old in sorted(review_aliases):
        aliases_by_target[final(old)].append(old)

    for record in records:
        anchor = record['anchor']
        if anchor in review_aliases or 'public_question' in record:
            current = final(anchor)
            record['anchor'] = current
            record['target'] = record['target'].split('#')[0] + '#' + current
        record['resolved_aliases'] = aliases_by_target.pop(record['anchor'], ())


def has_addressable_target(page, anchor):
    escaped = re.escape(anchor)
    return bool(re.search(rf'<(?:p|pre|h[123])\b[^>]*\bid="{escaped}"[^>]*>', page))


def resolve_note_anchor(page, anchor, *, allow_section=True):
    if has_addressable_target(page, anchor):
        return anchor
    escaped = re.escape(anchor)
    alias = re.search(rf'<span\b[^>]*\bid="{escaped}"[^>]*\bdata-current-passage="([^"]+)"', page)
    if alias and has_addressable_target(page, alias[1]):
        return alias[1]
    if allow_section and '-p-' in anchor:
        section = anchor.split('-p-', 1)[0]
        if has_addressable_target(page, section):
            return section
    return None


def insert_after_target(page, anchor, snippet, *, required=True):
    escaped = re.escape(anchor)
    pattern = re.compile(
        rf'(<(?P<tag>p|pre|h[123])\b[^>]*\bid="{escaped}"[^>]*>.*?</(?P=tag)>)'
        rf'((?:\s*<nav class="edition-switch"[^>]*>.*?</nav>)?)',
        re.S,
    )
    updated, count = pattern.subn(
        lambda m: (m[1] + m[3] + snippet) if m['tag'] == 'h1' else (m[1] + snippet + m[3]),
        page,
        count=1,
    )
    if count != 1:
        if required:
            raise ValueError(f'Missing or non-addressable target element: {anchor}')
        return page
    return updated


def render_credit_block(anchor, items, ko=False, *, public=False):
    prefix = '독자 의견으로 보완' if ko else 'Revised from reader feedback'
    parts = []
    for record in items:
        author = html.escape(contributor_label(record['contributor'], ko))
        ref_html = source_ref_html(record['source_kind'], record['source_number'], record['source_url'], ko, public=public)
        parts.append(f'<span class="credit-entry"><span class="credit-author">{author}</span> ({ref_html})</span>')
    joined = ' · '.join(parts)
    return (f'<div class="reader-credit" role="note" data-credit-for="{html.escape(anchor, quote=True)}">'
            f'<span class="credit-label">{prefix}</span> · {joined}</div>')


def chapter_credits(page, number, ko=False, *, directory=DIRECTORY, public=False):
    credits_by_anchor = defaultdict(list)
    for record in load_records(directory):
        if record['unit'] == number and record['disposition'] == 'change':
            credits_by_anchor[record['anchor']].append(record)
    for anchor, items in credits_by_anchor.items():
        page = insert_after_target(page, anchor, render_credit_block(anchor, items, ko, public=public))
    return page


def chapter_reviews(page, number, ko=False, *, directory=DIRECTORY, inject_credits=True, public=False):
    rows = []
    for record in load_records(directory):
        if record['unit'] != number:
            continue
        anchor = record['anchor']
        if f'id="{anchor}"' not in page:
            raise ValueError(f'{record["path"].name}: missing target {anchor}')
        for old in record['resolved_aliases']:
            if f'id="{old}"' in page:
                if (page.count(f'id="{old}"') == 1
                        and f'<span id="{old}" data-current-passage="{anchor}"></span>' in page):
                    continue
                raise ValueError(f'Invalid or duplicate passage alias {old}')
            page = re.sub(r'(<(?:p|pre) id="' + re.escape(anchor) + r'"[^>]*>)',
                          rf'\1<span id="{old}" data-current-passage="{anchor}"></span>', page, count=1)
            if f'id="{old}"' not in page:
                raise ValueError(f'Passage alias requires an addressable paragraph: {anchor}')
        label = (KO_LABELS if ko else LABELS)[record['disposition']]
        target_url = record['target']
        if ko and not target_url.startswith('ko/'):
            target_url = 'ko/' + target_url
        if record['target'].startswith('ko/'):
            label += ' · 한국어판'
        author = html.escape(contributor_label(record['contributor'], ko))
        fb_label = f'{"의견" if ko else "Feedback"} #{record["source_number"]}'
        ref_html = source_ref_html(
            record['source_kind'], record['source_number'], record['source_url'], ko,
            public=public, label=fb_label,
        )
        rows.append(
            f'<li data-review-source="{record["source_kind"]}/{record["source_number"]}">{label} · {author} · '
            f'{ref_html} · <a href="{target_url}">{"문단 보기" if ko else "View passage"}</a></li>'
        )
    if inject_credits:
        page = chapter_credits(page, number, ko, directory=directory, public=public)
    listing = '<ul class="published-reviews">' + ''.join(rows) + '</ul>' if rows else ''
    return page, listing


def chapter_headings(page_path):
    if not page_path.is_file():
        return {}
    page = page_path.read_text(encoding='utf-8')
    headings = {}
    for _, heading_id, inner in HEADING.findall(page):
        cleaned = PERMALINK_SPAN.sub('', inner)
        text = ' '.join(html.unescape(re.sub(r'<[^>]+>', '', cleaned)).split())
        if text:
            headings[heading_id] = text
    return headings


def contributions_body(records, site, en_names, ko_names, available, ko=False, *, public=False):
    heading_cache = {}

    def section_title(unit, anchor):
        use_ko = ko and unit in available
        key = (unit, use_ko)
        if key not in heading_cache:
            path = site / ('ko' if use_ko else '') / f'{unit_slug(unit)}/index.html'
            heading_cache[key] = chapter_headings(path)
        headings = heading_cache[key]
        section_id = anchor.split('-p-', 1)[0]
        if section_id in headings and section_id != unit_tag(unit):
            return headings[section_id]
        return None

    title = '독자 기여' if ko else 'Reader contributions'
    intro = (
        '독자의 질문과 정정 제안으로 본문을 보완한 기록입니다. '
        'GitHub에 직접 올린 글은 작성자 계정을, 사이트 의견 창에 이름을 남긴 글은 표시 이름을 적으며, '
        '이름을 비워 둔 제출은 ‘익명 독자’로 표시합니다.'
        if ko else
        'This page lists revisions made in response to reader questions and corrections. '
        'Posts filed directly on GitHub are credited to their author handle; feedback submitted through '
        'the site form uses the reader’s chosen credit name, or “Anonymous reader” when left blank.'
    )
    changes = [r for r in records if r['disposition'] == 'change']
    if not changes:
        content = f'<p class="contributions-empty">{"아직 반영된 독자 기여가 없습니다." if ko else "No published reader contributions yet."}</p>'
    else:
        rows = []
        for record in changes:
            unit = record['unit']
            anchor = record['anchor']
            author = html.escape(contributor_label(record['contributor'], ko))
            use_ko = ko and unit in available
            unit_prefix = unit_label_ko(unit) if ko else unit_label_en(unit)
            unit_name = (ko_names if use_ko else en_names).get(unit, '')
            sec = section_title(unit, anchor)
            location_label = f'{unit_prefix} · {sec}' if sec else f'{unit_prefix} · {unit_name}'
            href = f'{"ko/" if use_ko else ""}{unit_slug(unit)}/index.html#{anchor}'
            ref_html = source_ref_html(record['source_kind'], record['source_number'], record['source_url'], ko, public=public)
            rows.append(
                f'<tr>'
                f'<td class="contrib-author">{author}</td>'
                f'<td class="contrib-location"><a href="{href}">{html.escape(location_label)}</a></td>'
                f'<td class="contrib-source">{ref_html}</td>'
                f'</tr>'
            )
        headers = ('질문자', '장·절', '원 글') if ko else ('Contributor', 'Chapter & section', 'Source')
        content = (
            '<div class="contributions-wrap"><table class="contributions-table">'
            f'<thead><tr><th>{headers[0]}</th><th>{headers[1]}</th><th>{headers[2]}</th></tr></thead>'
            f'<tbody>{"".join(rows)}</tbody></table></div>'
        )
    return f'<div class="content-wrapper"><section><h1 id="contributions">{title}</h1><p>{intro}</p>{content}</section></div>'


def render_contributions_page(shell, body, nav, title, alternate_href, alternate_label, alternate_lang, ko=False):
    page = re.sub(r'<nav class="edition-switch"[^>]*>.*?</nav>', '', shell, flags=re.S)
    page = re.sub(r'<div class="split-toc">.*?</table>\s*</div>', '', page, flags=re.S)
    page = re.sub(r'<nav class="prev-next-buttons">.*?</nav>', '', page, flags=re.S)
    page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
    page = re.sub(r'<title>.*?</title>', f'<title>{html.escape(title)}</title>', page, count=1, flags=re.S)
    page = re.sub(r'<main\b[^>]*>.*?</main>', lambda _: f'<main>{body}</main>', page, count=1, flags=re.S)
    if ko:
        page = korean_shell(page, './../', '../../')
    return edition_link(page, alternate_href, alternate_label, alternate_lang)


def write_contributions(site, ko_names, ko_rows, available, *, glossary_ko=True, directory=DIRECTORY, public=False):
    glossary = site / 'glossary/index.html'
    if not glossary.is_file():
        return
    shell = glossary.read_text(encoding='utf-8')
    en_names = page_names()
    records = load_records(directory)
    groups = list(units())

    en_nav = course_nav(groups, en_names, None, True, reference='contributions')
    en_body = contributions_body(records, site, en_names, ko_names, available, ko=False, public=public)
    en_page = render_contributions_page(
        shell, en_body, en_nav, 'Reader contributions — Lean 4 and Compiler Verification',
        'ko/contributions/index.html', '한국어', 'ko', ko=False,
    )
    en_dest = site / 'contributions/index.html'
    en_dest.parent.mkdir(parents=True, exist_ok=True)
    en_dest.write_text(en_page, encoding='utf-8')

    ko_nav = course_nav(groups, ko_names, None, True, reference='contributions',
                        korean_rows=ko_rows, glossary_ko=glossary_ko)
    ko_body = contributions_body(records, site, en_names, ko_names, available, ko=True, public=public)
    ko_page = render_contributions_page(
        shell, ko_body, ko_nav, '독자 기여 — Lean 4와 컴파일러 검증',
        'contributions/index.html', 'English', 'en', ko=True,
    )
    ko_dest = site / 'ko/contributions/index.html'
    ko_dest.parent.mkdir(parents=True, exist_ok=True)
    ko_dest.write_text(ko_page, encoding='utf-8')


def open_notes_file(notes_path=None):
    if notes_path is not None:
        return Path(notes_path)
    env = os.environ.get('OPEN_NOTES_PATH')
    return Path(env) if env else DEFAULT_OPEN_NOTES


def clean_note_text(value, limit):
    if not isinstance(value, str):
        return ''
    text = re.sub(r'[\r\n\t]+', ' ', value)
    text = ''.join(ch for ch in text if unicodedata.category(ch) not in ('Cc', 'Cf'))
    text = re.sub(r'\s+', ' ', text).strip()
    if len(text) > limit:
        text = text[: max(1, limit - 1)].rstrip() + '…'
    return text


ISO_TIMESTAMP = re.compile(
    r'[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?(?:Z|[+-][0-9]{2}:[0-9]{2})',
    re.ASCII,
)


def parse_iso_timestamp(raw):
    if not isinstance(raw, str):
        return None
    text = raw.strip()
    if not ISO_TIMESTAMP.fullmatch(text):
        return None
    try:
        parsed = datetime.fromisoformat(text.replace('Z', '+00:00'))
    except ValueError:
        return None
    return text if parsed.tzinfo is not None else None


def load_open_notes(notes_path=None, *, reviews_directory=DIRECTORY):
    path = open_notes_file(notes_path)
    if not path.is_file():
        return []
    raw = json.loads(path.read_text(encoding='utf-8'))
    if not isinstance(raw, dict) or raw.get('schema_version') != 1 or not isinstance(raw.get('notes'), list):
        raise ValueError(f'Invalid open-notes file: {path}')
    resolved = {
        r['source_number']
        for r in load_records(reviews_directory)
        if r['source_kind'] == 'issues' and (r['disposition'] == 'change' or 'public_question' in r)
    }
    validated = []
    seen = set()
    for item in raw['notes']:
        if not isinstance(item, dict):
            continue
        number = item.get('number')
        url = item.get('url') or ''
        chapter = item.get('chapter')
        anchor = item.get('anchor') or ''
        valid_unit = isinstance(chapter, int) and chapter in CHAPTERS
        if type(number) is not int or number <= 0 or number in resolved or number in seen or not valid_unit:
            continue
        url_match = ISSUE_URL.fullmatch(url) if isinstance(url, str) else None
        anchor_match = ANCHOR.fullmatch(anchor) if isinstance(anchor, str) else None
        anchor_unit = int(anchor_match[1] or anchor_match[2]) if anchor_match else None
        if not url_match or int(url_match[1]) != number or anchor_unit != chapter:
            continue
        try:
            contributor = validate_contributor(item.get('contributor'))
        except ValueError:
            contributor = None
        title = clean_note_text(item.get('title') or '', 120)
        excerpt = clean_note_text(item.get('excerpt') or '', 240)
        if not title and not excerpt:
            continue
        created_at = parse_iso_timestamp(item.get('created_at'))
        entry = {
            'number': number,
            'url': url,
            'chapter': chapter,
            'edition': 'ko' if item.get('edition') == 'ko' else 'en',
            'anchor': anchor,
            'contributor': contributor,
            'title': title,
            'excerpt': excerpt,
            'status': 'under_review',
        }
        if created_at is not None:
            entry['created_at'] = created_at
        validated.append(entry)
        seen.add(number)
    validated.sort(key=lambda n: (int(n['chapter']), n['anchor'], n['number']))
    return validated


def discussion_text(value, limit):
    if not isinstance(value, str):
        return ''
    value = value.replace('\r\n', '\n')
    value = ''.join(ch for ch in value if ch == '\n' or unicodedata.category(ch) not in ('Cc', 'Cf'))
    value = value.strip()
    return value if len(value) <= limit else ''


def discussion_author(value):
    if isinstance(value, str) and value.startswith('@') and GITHUB_LOGIN.fullmatch(value[1:]):
        return value
    return None


def verified_discussion_answer(answer, url):
    if not isinstance(answer, dict):
        return None
    comment_id = answer.get('sourceCommentId')
    if type(comment_id) is not int or comment_id <= 0:
        return None
    canonical = f'{url}#discussioncomment-{comment_id}'
    contributor = discussion_author(answer.get('contributor'))
    created_at = parse_iso_timestamp(answer.get('created_at'))
    text = discussion_text(answer.get('text'), 8000)
    if answer.get('url') != canonical or not all((text, contributor, created_at)):
        return None
    return dict(sourceCommentId=comment_id, url=canonical, text=text,
                contributor=contributor, created_at=created_at)


def load_discussion_notes(path=DISCUSSION_NOTES):
    if not path.is_file():
        return []
    raw = json.loads(path.read_text(encoding='utf-8'))
    if (not isinstance(raw, dict) or raw.get('schema_version') != 1
            or raw.get('repository') != REPOSITORY or not isinstance(raw.get('discussions'), list)):
        raise ValueError(f'Invalid discussion notes file: {path}')
    validated = {}
    for item in raw['discussions']:
        if not isinstance(item, dict):
            continue
        number, chapter, edition = (item.get(key) for key in ('number', 'chapter', 'edition'))
        if (type(number) is not int or number <= 0 or type(chapter) is not int
                or chapter not in CHAPTERS or edition not in ('en', 'ko')):
            continue
        url = f'{REPO}/discussions/{number}'
        anchor = item.get('anchor')
        revision = item.get('revision')
        if (item.get('url') != url or not isinstance(anchor, str) or not isinstance(revision, str)
                or not re.fullmatch(r'[a-f0-9]{40}', revision)
                or not re.fullmatch(re.escape(unit_tag(chapter)) + r'(?:-[a-zA-Z0-9_]+)*', anchor)):
            continue
        title = clean_note_text(item.get('title'), 120)
        excerpt = discussion_text(item.get('excerpt'), 4000)
        contributor = discussion_author(item.get('contributor'))
        created_at = parse_iso_timestamp(item.get('created_at'))
        if not all((title, excerpt, contributor, created_at)):
            continue
        note = dict(kind='discussions', number=number, url=url, chapter=chapter, edition=edition,
                    anchor=anchor, revision=revision, title=title, excerpt=excerpt, contributor=contributor,
                    created_at=created_at, quote=discussion_text(item.get('quote'), 2000))
        note['verifiedAnswer'] = verified_discussion_answer(item.get('verifiedAnswer'), url)
        if number in validated:
            raise ValueError(f'Duplicate Discussion #{number} in {path}')
        validated[number] = note
    return list(validated.values())


def resolved_issues(notes_path=None, reviews_directory=DIRECTORY):
    path = open_notes_file(notes_path)
    approvals = json.loads(path.read_text(encoding='utf-8')).get('resolved') if path.is_file() else None
    seen = set()
    for record in load_records(reviews_directory):
        question = record.get('public_question')
        if not question or (approvals is not None and record['key'] not in approvals):
            continue
        number = record['source_number']
        if number in seen:
            raise ValueError(f'Duplicate public answer for Issue #{number}')
        seen.add(number)
        pr = question.get('pr') or (approvals or {}).get(record['key'])
        yield dict(kind='issues', number=number, url=record['source_url'], chapter=record['unit'],
                   edition='ko' if record['target'].startswith('ko/') else 'en',
                   anchor=record['anchor'], contributor=record['contributor'], status='resolved',
                   title=question['title'], excerpt=question['excerpt'], quote=question.get('quote'),
                   answer_ko=answer_text(record, True), answer_en=answer_text(record, False),
                   pr=pr if type(pr) is int and pr > 0 else None)


NOTE_BADGES = {
    'resolved': ('Resolved', '완료됨'),
    'applied': ('Applied to the manuscript', '본문 반영됨'),
    'answered': ('Answered', '답변 완료'),
    'under_review': ('Under review', '검토 중'),
}


def load_reader_notes(notes_path=None, *, discussions_path=DISCUSSION_NOTES, reviews_directory=DIRECTORY):
    issues = load_open_notes(notes_path, reviews_directory=reviews_directory)
    issues.extend(resolved_issues(notes_path, reviews_directory))
    reviews = {r['source_url'] for r in load_records(reviews_directory) if r['disposition'] == 'change'}
    discussions = load_discussion_notes(discussions_path)
    for note in discussions:
        answer = note['verifiedAnswer']
        applied = note['url'] in reviews or (answer and answer['url'] in reviews)
        note['status'] = 'applied' if applied else 'answered' if answer else 'under_review'
    return [dict(note, kind='issues') for note in issues] + discussions


def note_id(note):
    return f'reader-note-{note.get("kind", "issues")}-{note["number"]}'


def note_badge(note, ko):
    return NOTE_BADGES[note['status']][ko]


NOTE_BUBBLE_SVG = (
    '<svg class="reader-note-icon" viewBox="0 0 16 16" width="14" height="14" aria-hidden="true">'
    '<path fill="currentColor" d="M2.5 2.75A1.75 1.75 0 0 1 4.25 1h7.5a1.75 1.75 0 0 1 1.75 1.75v6.5'
    'A1.75 1.75 0 0 1 11.75 11H6.3l-2.66 2.66A.5.5 0 0 1 2.8 13.3V11h-.3A1.75 1.75 0 0 1 .75 9.25v-6.5'
    'A1.75 1.75 0 0 1 2.5 2.75Zm1.75-.5a.5.5 0 0 0-.5.5v6.5a.5.5 0 0 0 .5.5h.55v1.69l1.7-1.69h5.25'
    'a.5.5 0 0 0 .5-.5v-6.5a.5.5 0 0 0-.5-.5h-7.5Z"/></svg>'
)


def note_avatar_html(contributor):
    if contributor:
        trimmed = contributor.lstrip('@').strip()
        if trimmed:
            initial = html.escape(trimmed[0].upper())
            return f'<span class="reader-note-item-avatar" aria-hidden="true">{initial}</span>'
    return f'<span class="reader-note-item-avatar is-anonymous" aria-hidden="true">{NOTE_BUBBLE_SVG}</span>'


def format_note_time_html(note, ko=False):
    raw = note.get('created_at')
    if raw:
        display = html.escape(raw[:16].replace('T', ' '))
        return f'<time class="reader-note-time" datetime="{html.escape(raw, quote=True)}">{display}</time>'
    return f'<span class="reader-note-time">#{note["number"]}</span>'


def render_note_item(note, ko, *, public=False):
    kind = note.get('kind', 'issues')
    author = html.escape(contributor_label(note['contributor'], ko))
    title = html.escape(note['title'])
    excerpt = html.escape(note['excerpt'])
    excerpt_html = (
        f'<div class="reader-note-excerpt">{excerpt}</div>' if excerpt and excerpt != title else ''
    )
    badge = note_badge(note, ko)
    quote = note.get('quote')
    quote_html = f'<blockquote class="reader-note-quote">{html.escape(quote)}</blockquote>' if quote else ''
    answer = note.get('verifiedAnswer')
    answer_html = ''
    if answer:
        answer_url = html.escape(answer['url'], quote=True)
        label = '채택 답변' if ko else 'Accepted answer'
        original = 'GitHub에서 답변 보기 ↗' if ko else 'View answer on GitHub ↗'
        answer_html = (
            f'<div class="reader-note-answer"><strong>{label}</strong> '
            f'{html.escape(answer["contributor"])} {format_note_time_html(answer, ko)}'
            f'<div class="reader-note-excerpt">{html.escape(answer["text"])}</div>'
            f'<div class="reader-note-meta"><a href="{answer_url}" target="_blank" '
            f'rel="noopener noreferrer">{original}</a></div></div>'
        )
    elif note['status'] == 'resolved':
        label = '답변' if ko else 'Answer'
        answer_html = (
            f'<div class="reader-note-answer"><strong>{label}</strong>'
            f'<div class="reader-note-excerpt">{html.escape(answer_text(note, ko))}</div></div>'
        )
        if (pr := note.get('pr')) and not public:
            answer_html += (f'<div class="reader-note-meta"><a href="{REPO}/pull/{pr}" '
                            f'target="_blank" rel="noopener noreferrer">PR #{pr} ↗</a></div>')
    if public and kind == 'issues':
        meta_html = f'<div class="reader-note-meta"><span>#{note["number"]}</span></div>'
    else:
        url = html.escape(note['url'], quote=True)
        link_label = f'원 글 보기 (#{note["number"]})' if ko else f'View original (#{note["number"]})'
        meta_html = (f'<div class="reader-note-meta"><a href="{url}" target="_blank" '
                     f'rel="noopener noreferrer">{link_label} ↗</a></div>')
    issue_attr = f' data-issue="{note["number"]}"' if kind == 'issues' else ''
    return (
        f'<li class="reader-note-item" id="{note_id(note)}"{issue_attr}>'
        f'<div class="reader-note-item-head">{note_avatar_html(note["contributor"])}'
        f'<div class="reader-note-item-who"><span class="reader-note-author">{author}</span>'
        f'{format_note_time_html(note, ko)}</div><span class="reader-note-badge">{badge}</span></div>'
        f'<div class="reader-note-summary">{title}</div>'
        f'{excerpt_html}{quote_html}{meta_html}{answer_html}</li>'
    )


def render_open_notes_block(anchor, items, ko=False, *, public=False):
    count = len(items)
    escaped_anchor = html.escape(anchor, quote=True)
    card_id = f'reader-note-card-{escaped_anchor}'
    count_label = (
        f'독자 질문 {count}건' if ko
        else ('1 reader question' if count == 1 else f'{count} reader questions')
    )
    marker_aria = f'{count_label} 보기' if ko else f'Toggle {count_label}'
    region_aria = '독자 질문 목록' if ko else 'Reader questions'
    close_aria = '질문 카드 닫기' if ko else 'Close reader notes'
    return_label = '문단으로 돌아가기' if ko else 'Return to passage'
    list_items = ''.join(render_note_item(note, ko, public=public) for note in items)
    return (
        f'<div class="reader-notes" data-notes-for="{escaped_anchor}" data-note-count="{count}">'
        f'<button type="button" class="reader-note-marker" hidden aria-expanded="true" '
        f'aria-controls="{card_id}" aria-label="{marker_aria}">'
        f'{NOTE_BUBBLE_SVG}<span class="reader-note-count" aria-hidden="true">{count}</span>'
        f'<span class="reader-note-marker-label">{count_label}</span>'
        f'</button>'
        f'<div class="reader-note-card" id="{card_id}" role="region" aria-label="{region_aria}">'
        f'<div class="reader-note-card-header">'
        f'<span class="reader-note-card-count">{count_label}</span>'
        f'<button type="button" class="reader-note-close" aria-label="{close_aria}">×</button>'
        f'</div>'
        f'<ul class="reader-note-list">{list_items}</ul>'
        f'<button type="button" class="reader-note-return">{return_label}</button>'
        f'</div></div>'
    )


def render_question_index(attached, unplaced, ko, chapter_path, *, public=False):
    count = len(attached) + len(unplaced)
    if not count:
        return ''
    label = f'이 장의 공개 질문 {count}' if ko else f'Public questions in this chapter ({count})'
    entries = []
    for note in attached:
        kind = note.get('kind', 'issues')
        title = html.escape(note['title'] or note['excerpt'])
        ref_html = source_ref_html(kind, note['number'], note['url'], ko, public=public)
        entries.append(
            f'<li><a data-reader-note-link href="{chapter_path}#{note_id(note)}">{title}</a> '
            f'<small>{note_badge(note, ko)}</small> · {ref_html}</li>'
        )
    index = f'<ul class="question-feed">{"".join(entries)}</ul>' if entries else ''
    items = ''.join(render_note_item(note, ko, public=public) for note in unplaced)
    fallback = f'<ul class="reader-note-list">{items}</ul>' if items else ''
    return f'<section class="chapter-questions"><h3>{label}</h3>{index}{fallback}</section>'


def chapter_open_notes(page, number, ko=False, *, notes_path=None, discussions_path=DISCUSSION_NOTES,
                       reviews_directory=DIRECTORY, public=False):
    grouped = defaultdict(list)
    unplaced = []
    edition = 'ko' if ko else 'en'
    for note in load_reader_notes(notes_path, discussions_path=discussions_path, reviews_directory=reviews_directory):
        if note['chapter'] != number:
            continue
        is_issue = note['kind'] == 'issues'
        if not is_issue and note['edition'] != edition:
            continue
        target = resolve_note_anchor(page, note['anchor'], allow_section=is_issue)
        if target is not None:
            grouped[target].append(note)
        elif note['edition'] == edition:
            unplaced.append(note)
    attached = []
    for anchor, items in grouped.items():
        updated = insert_after_target(
            page, anchor, render_open_notes_block(anchor, items, ko, public=public), required=False
        )
        if updated != page:
            page = updated
            attached.extend(items)
        else:
            unplaced.extend(items)
    chapter_path = f'{"ko/" if ko else ""}{unit_slug(number)}/index.html' if '<base href=' in page else ''
    index = render_question_index(attached, unplaced, ko, chapter_path, public=public)
    return page.replace('<!-- approved-reader-questions -->', index)
