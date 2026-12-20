"""Choose one chapter for the continuous chapter review without calling a model.

The input key covers everything the reviewer reads: both manuscripts, the
chapter's learner starters and checks, the glossary rows that the chapter uses
and the review guidance. A key that already produced a completed review is not
reviewed again. Findings carry deterministic fingerprints so that open issues
and findings closed as not planned are not reported twice.

Keys are written as Markdown link fragments, never HTML comments, because
gh-aw strips comments from the agent output.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

from automation_common import (BASE, CHAPTER_REVIEW_LABEL, CHAPTERS, GLOSSARY, MANUSCRIPT, REPO, ROOT,
                               TRANSLATION, api, digest, korean_time, pages, rotation_week, summary,
                               timestamp, write_outputs)

sys.path.insert(0, str(ROOT / 'verso'))
from book_lean import HEADING, TAG  # noqa: E402  (read-only manuscript parser)

WORKFLOW = 'chapter-review.lock.yml'
ARTIFACT_PREFIX = 'chapter-review-input-'
# The local Qwen lane (maintenance.yml) visits chapter (week % len(CHAPTERS)). This lane
# starts three chapters later so the two lanes do not review the same chapter
# in the same week.
ROTATION_OFFSET = 3
GUIDANCE_FILES = ('verso/chapter-review.ko.md', '.github/workflows/chapter-review.md')
OPTIONAL_GUIDANCE = ('docs/curriculum.ko.md',)
CATEGORIES = {
    'translation': 'English and Korean statements differ (quantifier, direction, assumption, number, code).',
    'lean-claim': 'Prose claim differs from the cited Lean declaration, its type or its output.',
    'exercise-check': 'Exercise text differs from what pilot/checks actually requires.',
    'hint-solution': 'A hint or solution leads away from the check, or the solution does not fit the starter.',
    'commands': 'A copy/check command, file name, path or tool version is wrong.',
    'goals': 'A chapter goal is not taught or exercised by the chapter.',
}
FINDING = re.compile(r'#finding-([a-f0-9]{32})\b')
REVIEW = re.compile(r'#chapter-review-([a-f0-9]{64})\b')
# The heading line of a finding, as written by the agent: ### F1 · summary (확신도: …)
FINDING_HEADING = re.compile(r'^###\s+F\d+\s*·\s*(.+)$', re.M)
ROW = re.compile(r'^\*\n  \* (.+)\n  \* (.+)\n  \* (.+)\n  \* (.+)$', re.M)
CHANGED_PATH = re.compile(
    r'^(?:verso/ToyJaxBook/(?:Translations/)?Ch(\d\d)\.lean|pilot/(?:exercises|checks)/(\d\d)/.+)$')
LEARNER_MODULE = re.compile(r'^pilot/Chapter(\d\d)(?:\.lean|/.+\.lean)$')
SHARED_CHECKER = 'pilot/check_exercise.py'
IMPORT = re.compile(r'^import Chapter(\d\d)\b', re.M)


def learner_modules(chapter):
    return sorted(str(p.relative_to(ROOT)) for p in [*(ROOT / 'pilot').glob(f'Chapter{chapter}.lean'),
                                                       *(ROOT / 'pilot' / f'Chapter{chapter}').glob('*.lean')])


def imported_chapters(chapter):
    """The chapter and every earlier chapter its learner modules import, transitively."""
    found, todo = set(), [chapter]
    while todo:
        current = todo.pop()
        if current in found:
            continue
        found.add(current)
        for path in learner_modules(current):
            todo += IMPORT.findall(read_text(path) or '')
    return sorted(found)


def read_text(path):
    file = ROOT / path
    return file.read_text() if file.is_file() else None


def chapter_files(chapter):
    files = [MANUSCRIPT.format(chapter), TRANSLATION.format(chapter)]
    for folder in ('exercises', 'checks'):
        files += sorted(str(p.relative_to(ROOT)) for p in (ROOT / 'pilot' / folder / chapter).glob('*.lean'))
    # The learner modules the exercises import, including earlier chapters reached
    # through Lean imports, and the checker that judges them: a change to any of them
    # is a new input, not an already reviewed one.
    for dependency in imported_chapters(chapter):
        files += learner_modules(dependency)
    files.append(SHARED_CHECKER)
    return files


def glossary_rows(chapter):
    """Glossary rows whose first use is in the chapter or whose term the chapter uses."""
    text = read_text(GLOSSARY)
    english = read_text(MANUSCRIPT.format(chapter)) or ''
    if text is None:
        return []
    rows = []
    for table in re.findall(r':::table \+header\n(.*?)\n:::', text, re.S):
        for row in ROW.findall(table)[1:]:
            term, _, _, first_use = row
            forms = re.sub(r' \([^)]*\)$', '', term).split(' / ')
            used = any(re.search(r'(?<!\w)' + re.escape(form) + r'(?:s|es)?(?!\w)', english, re.I)
                       for form in forms if form)
            if f'chapter-{chapter}/' in first_use or used:
                rows.append(list(row))
    return rows


def guidance():
    found = {}
    for path in GUIDANCE_FILES + OPTIONAL_GUIDANCE:
        text = read_text(path)
        if text is not None:
            found[path] = text
    return found


def input_key(chapter):
    files = {path: (hashlib.sha256(text.encode()).hexdigest() if (text := read_text(path)) is not None else None)
             for path in chapter_files(chapter)}
    docs = {path: hashlib.sha256(text.encode()).hexdigest() for path, text in guidance().items()}
    return digest({'chapter': chapter, 'files': files, 'glossary': glossary_rows(chapter), 'guidance': docs})


DOCUMENT = re.compile(r'^#doc [^\n]*\n%%%\n(?P<meta>[^%]*?)\n%%%$', re.M)


def anchors(chapter):
    """The chapter tag, then the section tags of the English chapter, in order."""
    text = read_text(MANUSCRIPT.format(chapter)) or ''
    heads = [*DOCUMENT.finditer(text), *HEADING.finditer(text)]
    return list(dict.fromkeys(tag[1] for heading in heads if (tag := TAG.search(heading['meta']))))


def finding_key(chapter, anchor, category):
    return hashlib.sha256(f'{chapter}|{anchor}|{category}'.encode()).hexdigest()[:32]


def review_issues():
    label = CHAPTER_REVIEW_LABEL.replace(' ', '%20')
    return [issue for issue in pages(f'repos/{REPO}/issues?state=all&labels={label}')
            if 'pull_request' not in issue]


def suppressed_findings(issues):
    """Fingerprints reported in open issues or in issues closed as not planned."""
    found = {}
    for issue in issues:
        if issue['state'] != 'open' and issue.get('state_reason') != 'not_planned':
            continue
        body = issue.get('body') or ''
        headings = FINDING_HEADING.findall(body)
        for index, key in enumerate(dict.fromkeys(FINDING.findall(body))):
            found.setdefault(key, {'key': key, 'issue': issue['html_url'], 'state': issue['state'],
                                   'summary': headings[index].strip() if index < len(headings) else ''})
    return found


def finding_table(chapter, suppressed):
    table = {}
    for anchor in anchors(chapter):
        keys = {category: finding_key(chapter, anchor, category) for category in CATEGORIES}
        table[anchor] = {category: key for category, key in keys.items() if key not in suppressed}
    return table


def completed_run(run_id, read=None):
    read = read or api
    run = read(f'repos/{REPO}/actions/runs/{int(run_id)}')
    if run.get('conclusion') != 'success':
        return False
    jobs = read(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    return any(job['name'] == 'agent' and job['conclusion'] == 'success' for job in jobs)


def reviewed(key, issues, *, read=None, current_run=None):
    """A key is reviewed when an issue cites it or a completed review retained it."""
    read = read or api
    if any(key in REVIEW.findall(issue.get('body') or '') for issue in issues):
        return True
    artifacts = read(f'repos/{REPO}/actions/artifacts?name={ARTIFACT_PREFIX}{key}&per_page=100')['artifacts']
    for artifact in artifacts:
        run_id = (artifact.get('workflow_run') or {}).get('id')
        if artifact.get('expired') or not run_id or str(run_id) == str(current_run):
            continue
        if completed_run(run_id, read):
            return True
    return False


def rotation_order(moment):
    start = (rotation_week(moment) + ROTATION_OFFSET) % len(CHAPTERS)
    return [CHAPTERS[(start + i) % len(CHAPTERS)] for i in range(len(CHAPTERS))]


def changed_chapters(event, read=None):
    read = read or api
    paths = set()
    for commit in event.get('commits') or []:
        for field in ('added', 'modified', 'removed'):
            paths.update(commit.get(field) or [])
    if not paths and event.get('before') and event.get('after') and set(event['before']) != {'0'}:
        compare = read(f'repos/{REPO}/compare/{event["before"]}...{event["after"]}')
        paths.update(f['filename'] for f in compare.get('files', []))
    chapters = set()
    for path in paths:
        match = CHANGED_PATH.match(path)
        if match:
            chapters.add(match[1] or match[2])
        module = LEARNER_MODULE.match(path)
        if module:
            # Every chapter whose learner modules import the changed one.
            chapters.update(c for c in CHAPTERS if module[1] in imported_chapters(c))
        if path == SHARED_CHECKER:
            chapters.update(CHAPTERS)
    return sorted(c for c in chapters if c in CHAPTERS)


def candidates(name, event, env, now, read=None):
    """Ordered chapters to consider and the selection mode."""
    read = read or api
    if name == 'push':
        return changed_chapters(event, read), 'push'
    chapter = env.get('CHAPTER_INPUT') or 'auto'
    # gh-aw writes the choice 08 without quotes, which a YAML 1.2 reader may hand over as 8.
    if chapter.isdigit():
        chapter = f'{int(chapter):02}'
    if name == 'workflow_dispatch' and chapter != 'auto':
        if chapter not in CHAPTERS:
            raise ValueError(f'Unknown chapter {chapter}')
        return [chapter], 'explicit'
    if name == 'schedule':
        # Re-runs keep the original run's week.
        run = read(f'repos/{REPO}/actions/runs/{int(env["GITHUB_RUN_ID"])}')
        now = timestamp(run['created_at'])
    # The rotation week names one chapter. Once its current input is reviewed, later
    # slots of the same week stop instead of paying for the next chapters.
    return rotation_order(now)[:1], 'rotation'


def select(order, issues, *, force=False, read=None, current_run=None):
    """First chapter with a manuscript whose current input has not been reviewed."""
    skipped = []
    for chapter in order:
        if read_text(MANUSCRIPT.format(chapter)) is None:
            skipped.append((chapter, 'no manuscript'))
            continue
        key = input_key(chapter)
        if not force and reviewed(key, issues, read=read, current_run=current_run):
            skipped.append((chapter, f'input {key[:12]} already reviewed'))
            continue
        return chapter, key, skipped
    return None, '', skipped


def eligible_event(name, env):
    if env.get('GITHUB_REF', f'refs/heads/{BASE}') != f'refs/heads/{BASE}':
        return False
    return name in ('schedule', 'workflow_dispatch', 'push')


def main():
    name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
    event_path = os.environ.get('GITHUB_EVENT_PATH')
    event = json.loads(Path(event_path).read_text()) if event_path else {}
    now = datetime.now(timezone.utc)
    force = os.environ.get('FORCE') == 'true' and name == 'workflow_dispatch'
    run, chapter, key, skipped, mode, values = False, None, '', [], '', {}
    if eligible_event(name, os.environ):
        issues = review_issues()
        order, mode = candidates(name, event, os.environ, now)
        chapter, key, skipped = select(order, issues, force=force, current_run=os.environ.get('GITHUB_RUN_ID'))
        run = chapter is not None
        if run:
            suppressed = suppressed_findings(issues)
            values = {
                'chapter': chapter, 'key': key, 'mode': mode,
                'sha': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                'files': [path for path in chapter_files(chapter) if read_text(path) is not None],
                'glossary': glossary_rows(chapter),
                'guidance': guidance(),
                'findings': finding_table(chapter, suppressed),
                'suppressed': [item for item in suppressed.values()
                               if item['key'] in {finding_key(chapter, a, c) for a in anchors(chapter)
                                                  for c in CATEGORIES}],
            }
    if run and os.environ.get('HAS_KEY') == 'false':
        raise RuntimeError('ANTHROPIC_API_KEY is required when a chapter is ready for review')
    outputs = {'run': str(run).lower(), 'observed_at': korean_time(now)}
    outputs.update({k: v for k, v in values.items()})
    write_outputs(outputs)
    if run and os.environ.get('RUNNER_TEMP'):
        record = {k: values[k] for k in ('chapter', 'key', 'mode', 'sha', 'files')}
        Path(os.environ['RUNNER_TEMP'], 'chapter-review-input.json').write_text(json.dumps(record, indent=2) + '\n')
    lines = [f'Chapter review intake · event `{name}` · mode `{mode or "-"}`']
    lines += [f'- Ch{c}: {why}' for c, why in skipped]
    lines.append(f'- Selected Ch{chapter} · input `{key[:12]}`' if run else '- Nothing to review')
    summary('\n'.join(lines))
    print(json.dumps({'run': run, 'chapter': chapter, 'key': key, 'mode': mode, 'skipped': skipped}))


def queue():
    """Print every chapter's input key and review state using GitHub reads only."""
    issues = review_issues()
    now = datetime.now(timezone.utc)
    result = []
    for chapter in rotation_order(now):
        present = read_text(MANUSCRIPT.format(chapter)) is not None
        key = input_key(chapter)
        result.append({'chapter': chapter, 'manuscript': present, 'key': key,
                       'reviewed': present and reviewed(key, issues)})
    print(json.dumps({'observed_at': korean_time(now), 'chapters': result,
                      'suppressed_findings': len(suppressed_findings(issues))}, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--queue', action='store_true', help='print the review queue with read-only GitHub calls')
    parser.add_argument('--key', metavar='CHAPTER', choices=CHAPTERS, help='print the input key of a chapter')
    args = parser.parse_args()
    if args.key:
        print(input_key(args.key))
    elif args.queue:
        queue()
    else:
        main()
