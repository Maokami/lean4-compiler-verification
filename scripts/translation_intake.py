"""Select at most one Korean chapter to translate, without calling a model.

The queue comes from verso/translation.py: chapters whose English or terminology
fingerprint changed come first, then untranslated chapters, in chapter order.
An open translation proposal holds the queue while it is reviewed; this book does
not replace or close stale bot drafts automatically (PL #78 is disabled).

An owner's decision survives in the closed pull request itself: when the owner
closed a bot translation PR without merging, its head's header lines record the
English and terminology fingerprints that were rejected (PL #97). The same
fingerprints are not proposed again unless that PR carries `translation: retry`.
PR heads are read through the API as data; no PR code is checked out or run.
"""
import argparse
import base64
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from automation_common import (AUTOMATION_LOGINS, BASE, REPO, TRANSLATION_RETRY_LABEL, api, pages, summary,
                               write_outputs)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
from translation import HEADER, ROOT, chapter_paths, digest, queue, stamps  # noqa: E402

TITLE_PREFIX = '[Korean translation]'
MANUSCRIPT = re.compile(r'verso/ToyJaxBook/Translations/Ch(\d{2})\.lean')
TERM_FILES = ('verso/ToyJaxBook/Glossary.lean', 'verso/term-evidence.json')
# gh-aw writes this identifier into a fallback issue when PR creation is denied.
FALLBACK_MARKER = '<!-- gh-aw-workflow-id: korean-translation -->'
MAX_INPUT_BYTES = 256 * 1024
STAMP_TIMEOUT = 10
CLOSED_PRS_PER_PAGE = 100
MAX_CLOSED_PR_PAGES = 10
MAX_DECISION_REQUESTS = 120
DECISION_LOOKUP_SECONDS = 30
LOOKUP_ERRORS = (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError, RuntimeError)
# Hold reasons shown by the status board and the manual path.
HOLDS = {
    'stale-draft': '원문 변경 · 번역 갱신 대기 (봇 초안을 닫으면 다음 실행에서 새로 제안)',
    'under-review': '번역 검토 중',
    'human-author': '사람이 연 번역 PR 검토 중',
    'multiple-chapters': '여러 장을 바꾸는 번역 PR 검토 중',
    'unknown': '지문 확인 필요',
}


def automation_author(item):
    return (item.get('user') or {}).get('login') in AUTOMATION_LOGINS


def trusted_translation(pr):
    return (automation_author(pr)
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO
            and pr.get('base', {}).get('ref') == BASE
            and pr['title'].startswith(TITLE_PREFIX))


def bounded_content(path, read=None):
    blob = (read or api)(path)
    if blob.get('encoding', 'base64') != 'base64' or blob.get('size', 0) > MAX_INPUT_BYTES:
        raise ValueError('Fingerprint input unavailable or too large')
    encoded = blob['content']
    if len(encoded) > MAX_INPUT_BYTES * 2:
        raise ValueError('Oversize encoded fingerprint input')
    content = base64.b64decode(encoded)
    if len(content) > MAX_INPUT_BYTES:
        raise ValueError('Oversize fingerprint input')
    return content


def read_header(content):
    return HEADER.match(content.decode().replace('\r\n', '\n').replace('\r', '\n'))


def stamps_with_terminology(number, english, term_content):
    """Fingerprints of ENGLISH under other glossary files, using the trusted translation.py."""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'ToyJaxBook').mkdir()
        shutil.copyfile(ROOT / 'translation.py', root / 'translation.py')
        (root / 'ToyJaxBook' / f'Ch{number:02}.lean').write_text(english)
        for path in TERM_FILES:
            (root / Path(path).relative_to('verso')).write_bytes(term_content(path))
        output = subprocess.check_output([sys.executable, '-I', str(root / 'translation.py'),
                                          '--chapter', str(number)], text=True, timeout=STAMP_TIMEOUT,
                                         stderr=subprocess.PIPE)
    header = HEADER.match(output)
    if not header:
        raise ValueError('Canonical translator returned no fingerprints')
    return header.groups()


# --- Open proposals -------------------------------------------------------

def translation_files(pr):
    return [f for f in pages(f'repos/{REPO}/pulls/{pr["number"]}/files')
            if MANUSCRIPT.fullmatch(f['filename']) or f['filename'] in TERM_FILES
            or re.fullmatch(r'verso/ToyJaxBook/Ch\d{2}\.lean', f['filename'])]


def fingerprint(pr, files, read=None):
    """Compare the proposed header with the current English and glossary on the base branch."""
    chapters = [f for f in files if MANUSCRIPT.fullmatch(f['filename'])]
    if len(chapters) != 1 or len(files) != 1 or chapters[0]['status'] == 'removed':
        # English or glossary changes in the same PR need a merge-time fingerprint.
        return 'unknown'
    file = chapters[0]
    number = int(MANUSCRIPT.fullmatch(file['filename'])[1])
    try:
        content = bounded_content(f'repos/{REPO}/contents/{file["filename"]}?ref={pr["head"]["sha"]}', read)
        header = read_header(content)
        expected = stamps(chapter_paths(number)[0].read_text())
    except LOOKUP_ERRORS:
        return 'unknown'
    if not header:
        return 'unknown'
    return 'current' if header.groups() == expected else 'stale'


def hold_reason(pr, files, state):
    chapters = sum(bool(MANUSCRIPT.fullmatch(f['filename'])) for f in files)
    if not trusted_translation(pr):
        return 'human-author'
    if chapters != 1:
        return 'multiple-chapters'
    return {'stale': 'stale-draft', 'current': 'under-review'}.get(state, 'unknown')


def open_proposals(opened, read_files=translation_files):
    """Facts for every open PR that changes a Korean chapter."""
    facts = []
    for pr in opened:
        files = read_files(pr)
        if not any(MANUSCRIPT.fullmatch(f['filename']) for f in files):
            continue
        state = fingerprint(pr, files)
        chapters = sorted(int(m[1]) for f in files if (m := MANUSCRIPT.fullmatch(f['filename'])))
        facts.append({'number': pr['number'], 'url': pr['html_url'], 'state': state, 'chapters': chapters,
                      'draft': pr.get('draft') is True, 'hold': hold_reason(pr, files, state)})
    return facts


def translation_blocker(issue):
    return ('pull_request' not in issue and automation_author(issue)
            and FALLBACK_MARKER in (issue.get('body') or ''))


def open_blocker():
    return next((issue['html_url'] for issue in pages(f'repos/{REPO}/issues?state=open')
                 if translation_blocker(issue)), None)


# --- Closed owner decisions -------------------------------------------------

class DecisionLookupLimit(Exception):
    pass


def owner_closed(pr, read):
    events = read(f'repos/{REPO}/issues/{pr["number"]}/events?per_page=100')
    for event in reversed(events):
        if event['event'] == 'closed' and event['created_at'] == pr['closed_at']:
            # The actor of the current close distinguishes the owner's decision.
            actor = event.get('actor') or {}
            return actor.get('type') == 'User' and actor.get('login') == REPO.split('/')[0]
    return False


def proposal_decisions(pr, fingerprints_by_path, read):
    """Revision keys that the owner rejected by closing this proposal unmerged."""
    if (pr['merged_at'] or not trusted_translation(pr)
            or any(label['name'] == TRANSLATION_RETRY_LABEL for label in pr.get('labels', []))
            or not owner_closed(pr, read)):
        return
    files = read(f'repos/{REPO}/pulls/{pr["number"]}/files?per_page=100')
    changes_terms = any(file['filename'] in TERM_FILES for file in files)
    base_terms = None
    for file in files:
        filename = file['filename']
        if filename not in fingerprints_by_path or file['status'] == 'removed':
            continue
        english, english_sha, key = fingerprints_by_path[filename]
        content = bounded_content(f'repos/{REPO}/contents/{filename}?ref={pr["head"]["sha"]}', read)
        header = read_header(content)
        if not header or header[1] != english_sha:
            continue
        proposal_stamps = header.groups()
        if changes_terms:
            # The header's vocabulary reflects the proposed glossary. Recompute
            # the vocabulary the proposal started from, at its base commit.
            if base_terms is None:
                base = pr['base'].get('sha')
                if not base:
                    raise ValueError('Missing translation proposal base SHA')
                base_terms = {path: bounded_content(f'repos/{REPO}/contents/{path}?ref={base}', read)
                              for path in TERM_FILES}
            number = int(MANUSCRIPT.fullmatch(filename)[1])
            proposal_stamps = stamps_with_terminology(number, english, base_terms.__getitem__)
        if digest(':'.join(proposal_stamps)) == key:
            yield key


class DecisionHistoryUnavailable(Exception):
    """The owner's closed translation decisions could not all be read."""


def closed_translation_decisions(fingerprints_by_path):
    path = (f'repos/{REPO}/pulls?state=closed&base={BASE}'
            f'&sort=updated&direction=desc&per_page={CLOSED_PRS_PER_PAGE}')
    decisions = set()
    incomplete = False
    pending_keys = {key for _, _, key in fingerprints_by_path.values()}
    deadline = monotonic() + DECISION_LOOKUP_SECONDS
    remaining_requests = MAX_DECISION_REQUESTS

    def read(route):
        nonlocal remaining_requests
        if remaining_requests <= 0:
            raise DecisionLookupLimit('request limit')
        remaining_time = deadline - monotonic()
        if remaining_time <= 0:
            raise DecisionLookupLimit('time limit')
        remaining_requests -= 1
        try:
            return api(route, timeout=remaining_time)
        except subprocess.TimeoutExpired as exc:
            raise DecisionLookupLimit('time limit') from exc

    try:
        for page in range(1, MAX_CLOSED_PR_PAGES + 1):
            closed = read(f'{path}&page={page}')
            for pr in closed:
                try:
                    decisions.update(proposal_decisions(pr, fingerprints_by_path, read))
                except LOOKUP_ERRORS:
                    incomplete = True  # Keep decisions verified before an incomplete read.
                if pending_keys <= decisions:
                    return decisions
            if len(closed) < CLOSED_PRS_PER_PAGE:
                if incomplete:
                    raise DecisionHistoryUnavailable('a closed pull request could not be read')
                return decisions
        raise DecisionLookupLimit('page limit')
    except DecisionLookupLimit as exc:
        reason = f'reached its {exc}'
    except LOOKUP_ERRORS as exc:
        reason = f'failed ({type(exc).__name__})'
    # An owner may have closed this very translation. Without the full history, hold
    # every pending chapter rather than pay for a proposal the owner already rejected.
    message = f'Closed translation decision lookup {reason}. Translation proposals are held.'
    print(message, file=sys.stderr)
    summary(message)
    raise DecisionHistoryUnavailable(reason)


def revision_key(n):
    return digest(':'.join(stamps(chapter_paths(n)[0].read_text())))


def available_chapters(pending):
    """Pending chapters, in queue order, whose current revision the owner has not rejected."""
    chapters = []
    fingerprints_by_path = {}
    for n in pending:
        english_path, korean = chapter_paths(n)
        english = english_path.read_text()
        english_sha, terminology_sha = stamps(english)
        key = digest(f'{english_sha}:{terminology_sha}')
        chapters.append((n, key))
        fingerprints_by_path[korean.relative_to(ROOT.parent).as_posix()] = (english, english_sha, key)
    if not chapters:
        return
    try:
        decisions = closed_translation_decisions(fingerprints_by_path)
    except DecisionHistoryUnavailable:
        return
    for n, key in chapters:
        if key not in decisions:
            yield n, key


# --- Decision ---------------------------------------------------------------

def decide(pending, blocker, proposals, selections):
    """Return (selection, hold fact, message)."""
    if not pending:
        return None, None, 'All chapters are up to date.'
    if blocker:
        return None, None, f'Agent reported a blocker: {blocker}'
    if proposals:
        fact = proposals[0]
        return None, fact, (f'Translation proposal #{fact["number"]} holds the queue: '
                            f'hold={fact["hold"]} state={fact["state"]} {fact["url"]}')
    selection = next(iter(selections), None)
    if selection is None:
        return None, None, ('Remaining revisions already have closed proposals. '
                            f'Reopen one or label it {TRANSLATION_RETRY_LABEL}.')
    return selection, None, f'Selected chapter {selection[0]:02}.'


def selection_plan():
    pending = queue()
    blocker, proposals = None, []
    if pending:
        blocker = open_blocker()
        if not blocker:
            proposals = open_proposals(pages(f'repos/{REPO}/pulls?state=open&base={BASE}'))
    return pending, decide(pending, blocker, proposals, available_chapters(pending))


def select():
    _, (result, _, message) = selection_plan()
    return result, message


def main():
    pending, (result, hold, message) = selection_plan()
    print(message)
    summary(message)
    values = {'queue': ' '.join(f'{n:02}' for n in pending)}
    if hold:
        values.update(blocked_by=str(hold['number']), hold=hold['hold'], state=hold['state'])
    if result:
        n, key = result
        values.update(chapter=f'{n:02}', key=key)
    write_outputs(values)


def show_queue():
    """Read-only view of the queue, open proposals and the next selection."""
    pending, (result, hold, message) = selection_plan()
    print(json.dumps({'pending': [f'{n:02}' for n in pending],
                      'hold': hold and dict(hold, label=HOLDS.get(hold['hold'], hold['hold'])),
                      'selection': result and {'chapter': f'{result[0]:02}', 'key': result[1]},
                      'message': message}, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--queue', action='store_true', help='print the decision using GitHub reads only')
    if parser.parse_args().queue:
        show_queue()
    else:
        main()
