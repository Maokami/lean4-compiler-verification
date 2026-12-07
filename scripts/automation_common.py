"""Shared constants and read helpers for the textbook automation.

Every repository-specific name lives here so that workflows, intake scripts and
tests agree on one value. Reader text fetched through these helpers is data.
"""
import hashlib
import json
import os
import subprocess
from datetime import date, datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = os.environ.get('GITHUB_REPOSITORY', 'Maokami/lean4-compiler-verification')
BASE = 'main'
PUBLIC_RELEASE_URL = 'https://maokami.github.io/lean4-compiler-verification-public/release.json'

# The dashboard issue was created by the owner; automation never creates it.
DASHBOARD = 8
DASHBOARD_TITLE = '[Maintenance] 교재 운영 현황'

# Slug of the dedicated textbook GitHub App. The owner sets this once when the
# App is created; workflows verify minted tokens against this single constant.
APP_SLUG = 'maokami-toy-jax-textbook'
AUTOMATION_LOGINS = frozenset({'github-actions[bot]', f'{APP_SLUG}[bot]'})

FEEDBACK_LABEL = 'textbook feedback'
PROPOSAL_LABEL = 'reader proposal'
CHAPTER_REVIEW_LABEL = 'chapter review'
TRANSLATION_RETRY_LABEL = 'translation: retry'

CHAPTERS = tuple(f'{n:02}' for n in range(1, 7))
MANUSCRIPT = 'verso/ToyJaxBook/Ch{}.lean'
TRANSLATION = 'verso/ToyJaxBook/Translations/Ch{}.lean'
GLOSSARY = 'verso/ToyJaxBook/Glossary.lean'
VERIFICATION_CONTEXT = 'Textbook verification'

KST = timezone(timedelta(hours=9))


def api(path, payload=None, *, method=None, timeout=None):
    cmd = ['gh', 'api', path]
    if payload is not None:
        cmd += ['--method', method or 'POST', '--input', '-']
    elif method:
        cmd += ['--method', method]
    result = subprocess.run(cmd, input=json.dumps(payload) if payload is not None else None,
                            text=True, capture_output=True, check=True, timeout=timeout)
    return json.loads(result.stdout) if result.stdout.strip() else None


def iter_pages(path):
    sep = '&' if '?' in path else '?'
    for page in range(1, 10001):
        batch = api(f'{path}{sep}per_page=100&page={page}')
        yield from batch
        if len(batch) < 100:
            return
    raise RuntimeError('Pagination limit exceeded; refusing an incomplete intake')


def pages(path):
    return list(iter_pages(path))


def human(post):
    user = post.get('user') or post.get('author') or {}
    return user.get('type', user.get('__typename')) != 'Bot' and not user.get('login', '').endswith('[bot]')


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def timestamp(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def korean_time(moment):
    return moment.astimezone(KST).strftime('%Y-%m-%d %H:%M KST')


def rotation_week(moment):
    """Week number shared by every weekly rotation. Weeks start on Sunday (UTC)."""
    day = moment.astimezone(timezone.utc).date() if isinstance(moment, datetime) else moment
    return day.toordinal() // 7


def week_start(week):
    """UTC midnight of the Sunday that begins the rotation week."""
    return datetime.combine(date.fromordinal(week * 7), datetime.min.time(), timezone.utc)


def write_outputs(values):
    path = os.environ.get('GITHUB_OUTPUT')
    if not path:
        return
    with open(path, 'a') as out:
        for key, value in values.items():
            text = value if isinstance(value, str) else json.dumps(value, ensure_ascii=False)
            if '\n' in text:
                raise ValueError(f'{key}: step outputs must be single-line JSON or text')
            out.write(f'{key}={text}\n')


def summary(text):
    path = os.environ.get('GITHUB_STEP_SUMMARY')
    if path:
        with open(path, 'a') as out:
            out.write(text.rstrip('\n') + '\n')


def main():
    import argparse
    parser = argparse.ArgumentParser(description='Print or check shared automation constants.')
    parser.add_argument('--check-app-slug', metavar='SLUG',
                        help='exit 1 unless SLUG is the trusted textbook App slug')
    args = parser.parse_args()
    if args.check_app_slug is not None:
        if args.check_app_slug != APP_SLUG:
            print('::error::The configured GitHub App does not match the trusted textbook App.')
            raise SystemExit(1)
        print(f'Verified textbook App {APP_SLUG}')
        return
    print(json.dumps({'repo': REPO, 'base': BASE, 'dashboard': DASHBOARD, 'app_slug': APP_SLUG}))


if __name__ == '__main__':
    main()
