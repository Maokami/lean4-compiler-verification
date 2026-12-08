import subprocess
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import pr_event

REPO = 'owner/book'
BASE = pr_event.BASE
SHA, OTHER, MERGE = 'a' * 40, 'b' * 40, 'c' * 40


def run(**changes):
    value = {
        'id': 7, 'path': pr_event.PRODUCER, 'event': 'pull_request', 'conclusion': 'success',
        'repository': {'full_name': REPO}, 'head_sha': SHA, 'head_branch': 'proposal',
        'head_repository': {'id': 1, 'full_name': REPO, 'owner': {'login': 'owner'}},
        'pull_requests': [{'number': 5}], 'created_at': '2026-12-08T00:01:00Z',
    }
    value.update(changes)
    return value


def pull(number=5, **changes):
    value = {
        'number': number, 'base': {'ref': BASE, 'repo': {'full_name': REPO}},
        'head': {'sha': SHA, 'ref': 'proposal', 'repo': {'id': 1, 'full_name': REPO}},
        'merge_commit_sha': None, 'created_at': '2026-12-01T00:00:00Z', 'closed_at': None,
    }
    value.update(changes)
    return value


class Fake:
    def __init__(self, run_value, pulls, events=(), commit_pulls=None, head_pulls=None, producer_runs=None):
        self.run, self.pulls, self.events = run_value, {p['number']: p for p in pulls}, list(events)
        self.commit_pulls, self.head_pulls = commit_pulls, head_pulls
        # PR activity runs of the head branch; by default only the run under test.
        self.producer_runs = [run_value] if producer_runs is None else producer_runs
        self.paths = []

    def __call__(self, path, paginate=False):
        self.paths.append(path)
        if path == f'repos/{REPO}/actions/runs/{self.run["id"]}':
            return self.run
        if path.startswith(f'repos/{REPO}/actions/workflows/pr-activity.yml/runs?'):
            return {'workflow_runs': self.producer_runs}
        if '/commits/' in path:
            if self.commit_pulls is None:
                raise subprocess.CalledProcessError(1, 'gh')
            return [{'number': n} for n in self.commit_pulls]
        if '/pulls?' in path:
            return [{'number': n} for n in (self.head_pulls or [])]
        if '/issues/' in path:
            return self.events
        return self.pulls[int(path.rsplit('/', 1)[1])]


def outputs(fake):
    with patch.object(pr_event, 'api', fake):
        return pr_event.outputs(REPO, '7')


class PrEventTests(unittest.TestCase):
    def test_same_repository_pull_request(self):
        result = outputs(Fake(run(), [pull(created_at='2026-12-08T00:00:40Z')]))
        self.assertEqual(result, {'valid': 'true', 'number': '5', 'same_repo': 'true', 'state_change': 'true'})

    def test_synchronize_is_not_a_state_change(self):
        events = [{'event': 'labeled', 'created_at': '2026-12-08T00:00:50Z'},
                  {'event': 'closed', 'created_at': '2026-12-07T00:00:00Z'}]
        self.assertEqual(outputs(Fake(run(), [pull()], events))['state_change'], 'false')
        for kind in sorted(pr_event.STATE_EVENTS):
            with self.subTest(kind=kind):
                events = [{'event': kind, 'created_at': '2026-12-08T00:00:55Z'}]
                self.assertEqual(outputs(Fake(run(), [pull()], events))['state_change'], 'true')

    def test_only_the_run_of_the_lifecycle_activity_is_a_state_change(self):
        # Opened at 00:00:40, labeled a minute later. Both runs fall in the old time window,
        # but only the first PR activity run after the opening carries that activity.
        opened = pull(created_at='2026-12-08T00:00:40Z')
        opening_run = run(id=6, created_at='2026-12-08T00:00:41Z')
        label_run = run(created_at='2026-12-08T00:01:40Z')
        runs = [label_run, opening_run]
        fake = Fake(label_run, [opened], [{'event': 'labeled', 'created_at': '2026-12-08T00:01:39Z'}], producer_runs=runs)
        self.assertEqual(outputs(fake)['state_change'], 'false')
        with patch.object(pr_event, 'api', Fake(opening_run, [opened], producer_runs=runs)):
            self.assertEqual(pr_event.outputs(REPO, '6')['state_change'], 'true')
        # A synchronize run right after ready_for_review does not dispatch twice either.
        ready = [{'event': 'ready_for_review', 'created_at': '2026-12-08T00:00:55Z'}]
        ready_run = run(id=6, created_at='2026-12-08T00:00:56Z')
        sync_run = run(created_at='2026-12-08T00:00:59Z')
        fake = Fake(sync_run, [pull()], ready, producer_runs=[sync_run, ready_run])
        self.assertEqual(outputs(fake)['state_change'], 'false')
        # Runs of another head repository with the same branch name are not this PR's.
        fork_run = run(id=5, created_at='2026-12-08T00:00:55Z',
                       head_repository={'id': 2, 'full_name': 'reader/book', 'owner': {'login': 'reader'}})
        fake = Fake(sync_run, [pull()], ready, producer_runs=[sync_run, fork_run])
        self.assertEqual(outputs(fake)['state_change'], 'true')

    def test_fork_found_by_head_label_only(self):
        fork = {'id': 2, 'full_name': 'reader/book', 'owner': {'login': 'reader'}}
        fake = Fake(run(head_repository=fork, pull_requests=[]),
                    [pull(head={'sha': SHA, 'ref': 'proposal', 'repo': {'id': 2, 'full_name': 'reader/book'}})], head_pulls=[5])
        result = outputs(fake)
        self.assertEqual((result['valid'], result['number'], result['same_repo']), ('true', '5', 'false'))
        self.assertTrue(any('head=reader%3Aproposal' in p for p in fake.paths))

    def test_merged_run_may_carry_the_merge_commit(self):
        merged = pull(merge_commit_sha=MERGE, closed_at='2026-12-08T00:00:58Z')
        result = outputs(Fake(run(head_sha=MERGE, pull_requests=[]), [merged], commit_pulls=[5]))
        self.assertEqual((result['valid'], result['state_change']), ('true', 'true'))

    def test_untrusted_runs_and_mismatches_are_skipped(self):
        fork = {'id': 2, 'full_name': 'reader/book', 'owner': {'login': 'reader'}}
        for label, fake in [
            ('other workflow', Fake(run(path='.github/workflows/copy.yml'), [pull()])),
            ('other event', Fake(run(event='push'), [pull()])),
            ('other repository', Fake(run(repository={'full_name': 'reader/book'}), [pull()])),
            ('failed producer', Fake(run(conclusion='failure'), [pull()])),
            ('deleted fork', Fake(run(head_repository=None), [pull()])),
            ('moved head', Fake(run(), [pull(head={'sha': OTHER, 'ref': 'proposal', 'repo': {'id': 1, 'full_name': REPO}})])),
            # Another branch of the same repository that only shares the head commit.
            ('other head branch', Fake(run(), [pull(head={'sha': SHA, 'ref': 'copy', 'repo': {'id': 1, 'full_name': REPO}})])),
            ('other base', Fake(run(), [pull(base={'ref': 'other', 'repo': {'full_name': REPO}})])),
            ('fork claims base PR', Fake(run(head_repository=fork, pull_requests=[]), [pull()], commit_pulls=[5])),
            ('two matches', Fake(run(pull_requests=[{'number': 5}, {'number': 6}]), [pull(), pull(6)])),
            ('nothing linked', Fake(run(pull_requests=[]), [pull()])),
        ]:
            with self.subTest(label=label):
                self.assertEqual(outputs(fake)['valid'], 'false')

    def test_run_id_must_be_numeric(self):
        with self.assertRaises(ValueError):
            pr_event.outputs(REPO, '7; echo')


if __name__ == '__main__':
    unittest.main()
