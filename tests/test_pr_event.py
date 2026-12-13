import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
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
        'pull_requests': [{'number': 5}], 'created_at': '2026-12-08T00:01:00Z', 'status': 'completed',
    }
    value.update(changes)
    value.setdefault('updated_at', value['created_at'])
    return value


def pull(number=5, **changes):
    value = {
        'number': number, 'base': {'ref': BASE, 'repo': {'full_name': REPO}},
        'head': {'sha': SHA, 'ref': 'proposal', 'repo': {'id': 1, 'full_name': REPO}},
        'merge_commit_sha': None, 'created_at': '2026-12-01T00:00:00Z', 'closed_at': None,
    }
    value.update(changes)
    value['head'].setdefault('ref', 'proposal')
    return value


class Fake:
    def __init__(self, run_value, pulls, events=(), commit_pulls=None, head_pulls=None,
                 producer_runs=None, consumers=(), jobs=None):
        self.run, self.pulls, self.events = run_value, {p['number']: p for p in pulls}, list(events)
        self.commit_pulls, self.head_pulls = commit_pulls, head_pulls
        # PR activity runs of the head branch; by default only the run under test.
        self.producer_runs = [run_value] if producer_runs is None else producer_runs
        self.consumers, self.jobs = consumers, jobs or {}
        self.paths = []

    def __call__(self, path, paginate=False, collection=None):
        self.paths.append(path)
        if path == f'repos/{REPO}/actions/runs/{self.run["id"]}':
            return self.run
        if path.startswith(f'repos/{REPO}/actions/workflows/pr-activity.yml/runs?'):
            return {'workflow_runs': self.producer_runs}
        if path.startswith(f'repos/{REPO}/actions/workflows/maintenance-dispatch.yml/runs?'):
            if not paginate or collection != 'workflow_runs':
                raise AssertionError(path)
            return self.consumers
        if path.endswith('/jobs?filter=all&per_page=100'):
            if not paginate or collection != 'jobs':
                raise AssertionError(path)
            return self.jobs[int(path.split('/')[-2])]
        if '/commits/' in path:
            if self.commit_pulls is None:
                raise subprocess.CalledProcessError(1, 'gh')
            return [{'number': n} for n in self.commit_pulls]
        if '/pulls?' in path:
            return [{'number': n} for n in (self.head_pulls or [])]
        if '/issues/' in path:
            return self.events
        return self.pulls[int(path.rsplit('/', 1)[1])]

    def check_output(self, command, *, text):
        _, _, path, *options = command
        if options != ['--paginate', '--slurp']:
            return json.dumps(self(path))
        if '/actions/workflows/' in path:
            collection = 'workflow_runs'
        elif '/jobs?' in path:
            collection = 'jobs'
        else:
            return json.dumps([self(path, paginate=True)])
        return json.dumps([{collection: []}, {collection: self(path, paginate=True, collection=collection)}])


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

    def test_other_branch_sharing_the_commit_is_not_the_signal(self):
        # Review of PR #74: two branches point at one commit. The run's own PR is
        # missing from run.pull_requests (or its head moved on), and the commit
        # lookup returns only the other branch's PR. It must not be adopted.
        sibling = pull(6, head={'sha': SHA, 'ref': 'sibling', 'repo': {'id': 1, 'full_name': REPO}})
        moved = pull(head={'sha': OTHER, 'repo': {'id': 1, 'full_name': REPO}})
        for label, fake in [
            ('no direct PR', Fake(run(pull_requests=[]), [sibling], commit_pulls=[6])),
            ('own head moved', Fake(run(), [moved, sibling], commit_pulls=[6])),
            ('merged sibling', Fake(run(head_sha=MERGE, pull_requests=[]),
                                    [pull(6, head={'sha': OTHER, 'ref': 'sibling', 'repo': {'id': 1, 'full_name': REPO}},
                                          merge_commit_sha=MERGE)], commit_pulls=[6])),
        ]:
            with self.subTest(label=label):
                self.assertEqual(outputs(fake)['valid'], 'false')
        # The run's own branch still resolves alongside the sibling: squash merge and plain close.
        merged = pull(merge_commit_sha=MERGE, closed_at='2026-12-08T00:00:58Z')
        for label, fake in [
            ('both linked', Fake(run(pull_requests=[]), [pull(), sibling], commit_pulls=[5, 6])),
            ('squash merge', Fake(run(head_sha=MERGE, pull_requests=[]), [merged, sibling], commit_pulls=[5, 6])),
            ('closed', Fake(run(), [pull(closed_at='2026-12-08T00:00:58Z'), sibling], commit_pulls=[5, 6])),
        ]:
            with self.subTest(label=label):
                result = outputs(fake)
                self.assertEqual((result['valid'], result['number']), ('true', '5'))

    def test_push_right_after_opening_hands_the_opening_over_once(self):
        # CV issue #28: the PR opens at 00:00:40 and a commit is pushed at once. The
        # opening run (head SHA) finishes after the push, so its follow-ups see a moved
        # head and cannot resolve it. The push run (head OTHER) carries the opening.
        opened = '2026-12-08T00:00:40Z'
        opening = run(id=6, created_at='2026-12-08T00:00:41Z', updated_at='2026-12-08T00:01:20Z')
        push = run(id=7, head_sha=OTHER, created_at='2026-12-08T00:00:50Z', updated_at='2026-12-08T00:01:10Z')
        moved = pull(created_at=opened, head={'sha': OTHER, 'repo': {'id': 1, 'full_name': REPO}})
        with patch.object(pr_event, 'api', Fake(push, [moved], producer_runs=[opening, push])):
            self.assertEqual(pr_event.outputs(REPO, '7')['state_change'], 'true')
        with patch.object(pr_event, 'api', Fake(opening, [moved], producer_runs=[opening, push])):
            self.assertEqual(pr_event.outputs(REPO, '6')['valid'], 'false')

    @patch.dict('os.environ', {'GITHUB_WORKFLOW_REF': f'{REPO}/.github/workflows/maintenance-dispatch.yml@refs/heads/main'})
    def test_push_hands_over_opening_only_without_a_prior_dispatch_receipt(self):
        opened = '2026-12-08T00:00:40Z'
        opening = run(id=6, created_at='2026-12-08T00:00:41Z', updated_at='2026-12-08T00:00:45Z')
        push = run(id=7, head_sha=OTHER, created_at='2026-12-08T00:00:50Z', updated_at='2026-12-08T00:01:10Z')
        moved = pull(created_at=opened, head={'sha': OTHER, 'repo': {'id': 1, 'full_name': REPO}})
        runs = [opening, push]
        with patch.object(pr_event, 'api', Fake(opening, [moved], producer_runs=runs)):
            result = pr_event.outputs(REPO, '6')
        self.assertEqual((result['valid'], result['state_change']), ('false', 'false'))

        consumer = {'id': 60, 'display_title': 'PR activity run 6', 'created_at': '2026-12-08T00:00:46Z'}
        receipt = {'name': 'dispatch', 'conclusion': 'success', 'completed_at': '2026-12-08T00:00:49Z'}
        before_push = {'name': 'pr_event', 'conclusion': 'success', 'completed_at': '2026-12-08T00:00:48Z'}
        for description, title, jobs, expected in (
            ('consumer has yet to run', consumer, [], 'true'),
            ('dispatch succeeded after push', consumer,
             [before_push, receipt | {'completed_at': '2026-12-08T00:00:55Z'}], 'false'),
            ('dispatch failed', consumer, [receipt | {'conclusion': 'failure'}], 'true'),
            ('dispatch skipped', consumer, [receipt | {'conclusion': 'skipped'}], 'true'),
            ('dispatch still running', consumer, [receipt | {'conclusion': None, 'completed_at': None}], 'true'),
            ('only identification succeeded', consumer, [before_push], 'true'),
            ('other producer', consumer | {'display_title': 'PR activity run 66'}, [receipt], 'true'),
            ('dispatch succeeded at :49', consumer, [receipt], 'false'),
            ('dispatch succeeded in the push second', consumer, [receipt | {'completed_at': push['created_at']}], 'false'),
        ):
            with self.subTest(description=description):
                fake = Fake(push, [moved], producer_runs=runs, consumers=[title], jobs={60: jobs})
                with tempfile.TemporaryDirectory() as temp:
                    output = Path(temp) / 'output'
                    env = {'GITHUB_REPOSITORY': REPO, 'RUN_ID': '7', 'GITHUB_OUTPUT': str(output)}
                    with (patch.dict('os.environ', env),
                          patch.object(pr_event.subprocess, 'check_output', side_effect=fake.check_output),
                          patch('builtins.print')):
                        pr_event.main()
                    result = dict(line.split('=', 1) for line in output.read_text().splitlines())
                    self.assertEqual((result['valid'], result['state_change']), ('true', expected))
                self.assertIn(
                    f'repos/{REPO}/actions/workflows/maintenance-dispatch.yml/runs?event=workflow_run'
                    '&created=2026-12-08T00%3A00%3A41Z..2026-12-08T00%3A00%3A50Z&per_page=100',
                    fake.paths,
                )

    def test_an_opening_is_carried_by_one_run_only(self):
        opened = '2026-12-08T00:00:40Z'
        opening = run(id=6, created_at='2026-12-08T00:00:41Z', updated_at='2026-12-08T00:00:45Z')
        push = run(id=7, head_sha=OTHER, created_at='2026-12-08T00:00:50Z', updated_at='2026-12-08T00:01:10Z')
        # The opening consumer can still resolve the PR while the opening head is current.
        with patch.object(pr_event, 'api', Fake(opening, [pull(created_at=opened)], producer_runs=[opening])):
            self.assertEqual(pr_event.outputs(REPO, '6')['state_change'], 'true')
        moved = pull(created_at=opened, head={'sha': OTHER, 'repo': {'id': 1, 'full_name': REPO}})
        # Reversed completion order (CV #28): the push run finishes first while the
        # opening run of head SHA is still running. The opening run is already superseded
        # and can never resolve the moved PR, so the push run carries the opening once;
        # the opening run later fails resolve() and a following label run stays false.
        opening_running = run(**{**opening, 'status': 'in_progress', 'conclusion': None, 'updated_at': opening['created_at']})
        opening_late = run(**{**opening, 'updated_at': '2026-12-08T00:01:20Z'})
        label_after = run(id=8, head_sha=OTHER, created_at='2026-12-08T00:01:25Z', updated_at='2026-12-08T00:01:30Z')
        with patch.object(pr_event, 'api', Fake(push, [moved], producer_runs=[opening_running, push])):
            self.assertEqual(pr_event.outputs(REPO, '7')['state_change'], 'true')
        with patch.object(pr_event, 'api', Fake(opening_late, [moved], producer_runs=[opening_late, push])):
            self.assertEqual(pr_event.outputs(REPO, '6')['valid'], 'false')
        with patch.object(pr_event, 'api', Fake(label_after, [moved], producer_runs=[opening_late, push, label_after])):
            self.assertEqual(pr_event.outputs(REPO, '8')['state_change'], 'false')
        # Same-head unfinished run still keeps the opening undecided until it completes;
        # a failed earlier run hands the event over.
        same_head_label = run(id=7, head_sha=SHA, created_at='2026-12-08T00:00:50Z', updated_at='2026-12-08T00:01:00Z')
        with patch.object(pr_event, 'api', Fake(same_head_label, [pull(created_at=opened)],
                                                producer_runs=[opening_running, same_head_label])):
            self.assertEqual(pr_event.outputs(REPO, '7')['state_change'], 'false')
        with patch.object(pr_event, 'api', Fake(push, [moved],
                                                producer_runs=[run(**{**opening, 'conclusion': 'failure'}), push])):
            self.assertEqual(pr_event.outputs(REPO, '7')['state_change'], 'true')
        # Deferred label run before push: opening #6 (A) still running when label #7 (A)
        # completes and defers, then push #8 (B) supersedes #6 before #6 finishes. #8 must
        # carry the opening once instead of attributing it to the deferred #7.
        open_slow = run(id=6, head_sha=SHA, created_at='2026-12-08T00:00:41Z', status='in_progress', conclusion=None)
        open_done = run(id=6, head_sha=SHA, created_at='2026-12-08T00:00:41Z', updated_at='2026-12-08T00:01:50Z')
        early_label = run(id=7, head_sha=SHA, created_at='2026-12-08T00:00:45Z', updated_at='2026-12-08T00:00:55Z')
        late_push = run(id=8, head_sha=OTHER, created_at='2026-12-08T00:01:15Z', updated_at='2026-12-08T00:01:25Z')
        with patch.object(pr_event, 'api', Fake(early_label, [pull(created_at=opened)],
                                                producer_runs=[open_slow, early_label])):
            self.assertEqual(pr_event.outputs(REPO, '7')['state_change'], 'false')
        with patch.object(pr_event, 'api', Fake(late_push, [moved],
                                                producer_runs=[open_slow, early_label, late_push])):
            self.assertEqual(pr_event.outputs(REPO, '8')['state_change'], 'true')
        with patch.object(pr_event, 'api', Fake(open_done, [moved],
                                                producer_runs=[open_done, early_label, late_push])):
            self.assertEqual(pr_event.outputs(REPO, '6')['valid'], 'false')
        # A merge closing right after the opening does not supersede the opening run,
        # and the closing belongs to the closing run.
        merged = pull(created_at=opened, merge_commit_sha=MERGE, closed_at='2026-12-08T00:00:49Z')
        slow = run(id=6, created_at='2026-12-08T00:00:41Z', updated_at='2026-12-08T00:01:20Z')
        closing = run(id=7, head_sha=MERGE, pull_requests=[], created_at='2026-12-08T00:00:50Z')
        runs = [slow, closing]
        with patch.object(pr_event, 'api', Fake(slow, [merged], producer_runs=runs)):
            self.assertEqual(pr_event.outputs(REPO, '6')['state_change'], 'true')
        with patch.object(pr_event, 'api', Fake(closing, [merged], producer_runs=runs, commit_pulls=[5])):
            self.assertEqual(pr_event.outputs(REPO, '7')['state_change'], 'true')
        # The opening stays with the opening run: the closing run does not carry it a second time.
        self.assertEqual(pr_event.owner(runs, closing, merged)['id'], 6)

    def test_run_id_must_be_numeric(self):
        with self.assertRaises(ValueError):
            pr_event.outputs(REPO, '7; echo')


if __name__ == '__main__':
    unittest.main()
