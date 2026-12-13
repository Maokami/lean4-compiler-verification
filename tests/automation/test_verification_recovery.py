"""Verification recovery of open bot PRs by the reconciler (issue #38, template v0.4.1 needs_followup).

Follow-ups whose producer started from a public event only send notices, so the
schedule or a manual reconcile run verifies an open bot PR that has no
`Textbook verification` status or a stale pending one.
"""
from contextlib import redirect_stdout
from datetime import datetime, timezone
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / 'scripts'))
import automation_reconcile as reconcile  # noqa: E402
import feedback_actions as actions  # noqa: E402

REPO = reconcile.REPO
NOW = datetime(2026, 12, 13, 12, 0, tzinfo=timezone.utc)
BASE_SHA = 'b' * 40
RUN_IDS = iter(range(1000, 100000))
FOLLOWUP_RUNS = f'repos/{REPO}/actions/workflows/reader-feedback-followup.yml/runs?event=workflow_dispatch&per_page=100'


def proposal(number=40, sha='c' * 40, updated='2026-12-13T10:00:00Z', **changes):
    value = {'number': number, 'state': 'open', 'title': '[Reader feedback] [Chapter 02] Fix notation',
             'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
             'author_association': 'NONE', 'updated_at': updated, 'created_at': updated,
             'base': {'ref': 'main', 'sha': BASE_SHA}, 'head': {'ref': 'reader-feedback/x', 'sha': sha, 'repo': {'full_name': REPO}}}
    value.update(changes)
    return value


def receipt(conclusion='success', status='completed', created='2026-12-13T11:00:00Z', head_sha=BASE_SHA, run_id=None,
            **changes):
    value = {'id': run_id or next(RUN_IDS), 'display_title': reconcile.VERIFY_TITLE, 'event': 'workflow_dispatch', 'status': status,
             'conclusion': conclusion, 'created_at': created, 'head_sha': head_sha,
             'actor': {'login': 'github-actions[bot]'}}
    value.update(changes)
    return value


def verdict(prs, runs=(), statuses=None):
    """Run verification_recovery against fixed API answers.

    statuses maps a head SHA to its Textbook verification statuses, newest first; the
    combined status shows the newest.
    """
    statuses = statuses or {}
    reads = []

    def read(path):
        reads.append(path)
        if path == FOLLOWUP_RUNS:
            return {'workflow_runs': list(runs)}
        if path == f'repos/{REPO}/commits/main':
            return {'sha': BASE_SHA}
        if path.startswith(f'repos/{REPO}/commits/') and path.endswith('/status'):
            return {'statuses': statuses.get(path.split('/')[-2], [])[:1]}
        if path.startswith(f'repos/{REPO}/commits/') and path.endswith('/statuses?per_page=100'):
            return statuses.get(path.split('/')[-2], [])  # every status, newest first
        if path.startswith(f'repos/{REPO}/actions/runs/'):
            return {'status': 'completed'}
        raise AssertionError(path)
    with patch.object(reconcile, 'iter_pages', return_value=iter(prs)) as pages, \
            patch('feedback_actions.api', side_effect=read):
        dispatch, why = reconcile.verification_recovery(NOW, read)
    if prs:
        assert pages.call_args.args[0] == f'repos/{REPO}/pulls?state=open&base=main&per_page=100'
    return dispatch, why, reads


def verification(state, run_id=7):
    return {'context': 'Textbook verification', 'state': state,
            'target_url': f'https://github.com/{REPO}/actions/runs/{run_id}', 'updated_at': '2026-12-13T10:30:00Z'}


class VerificationRecoveryTests(unittest.TestCase):
    def test_a_bot_proposal_without_verification_is_recovered(self):
        dispatch, why, _ = verdict([proposal()])
        self.assertTrue(dispatch)
        self.assertIn('#40', why)

    def test_a_translation_draft_is_recovered_too(self):
        draft = proposal(41, labels=[], title='[Korean translation] Chapter 02')
        self.assertTrue(verdict([draft])[0])

    def test_a_stale_pending_status_is_recovered(self):
        # needs_book_check reads the pending status's run: completed means interrupted.
        dispatch, _, reads = verdict([proposal()], statuses={'c' * 40: [verification('pending')]})
        self.assertTrue(dispatch)
        self.assertIn(f'repos/{REPO}/actions/runs/7', reads)

    def test_recorded_results_are_not_rebuilt(self):
        # A failing SHA is not rebuilt: the dispatch uses retry_failed=false.
        for state in ('success', 'failure', 'error'):
            with self.subTest(state=state):
                self.assertFalse(verdict([proposal()], statuses={'c' * 40: [verification(state)]})[0])

    def test_human_fork_and_unlabelled_pull_requests_are_skipped(self):
        for pr in (proposal(user={'login': 'reader'}),
                   proposal(head={'ref': 'x', 'sha': 'c' * 40, 'repo': {'full_name': 'reader/fork'}}),
                   proposal(labels=[]),
                   proposal(base={'ref': 'other'})):
            with self.subTest(pr=pr):
                self.assertFalse(verdict([pr])[0])

    def test_a_recent_pull_request_waits_for_its_own_follow_up(self):
        self.assertFalse(verdict([proposal(updated='2026-12-13T11:55:00Z')])[0])

    def test_receipts_bound_the_requests(self):
        cases = [
            ([receipt()], False),  # recovered after the PR last changed
            ([receipt(created='2026-12-13T09:00:00Z')], True),  # before the PR changed
            ([receipt(None, 'in_progress')], False),
            ([receipt('failure') for _ in range(3)], True),  # failures of runs that never verified this head
            ([receipt('failure')] * 2, True),
            ([receipt(actor={'login': 'Maokami'})], True),  # a person's dispatch is no receipt
            ([receipt(display_title='Reader feedback checks and decisions')], True),
        ]
        for runs, expected in cases:
            with self.subTest(runs=runs):
                self.assertEqual(verdict([proposal()], runs)[0], expected)

    def test_earlier_failures_do_not_block_a_new_pull_request(self):
        # Independent review of c8cf6a7: three recoveries failed for an older proposal on the
        # same main commit; a proposal opened afterwards still gets its first verification.
        failed = [receipt('failure', created=f'2026-12-13T0{h}:00:00Z', run_id=500 + h) for h in (7, 8, 9)]
        old = proposal(38, sha='d' * 40, updated='2026-12-13T06:00:00Z')
        new = proposal(40, sha='c' * 40, updated='2026-12-13T10:00:00Z')
        mine = {'d' * 40: [verification('pending', r['id']) for r in reversed(failed)]}
        dispatch, why, reads = verdict([old, new], failed, mine)
        self.assertTrue(dispatch)
        self.assertIn('#40', why)
        self.assertNotIn(f'repos/{REPO}/commits/{"d" * 40}/status', reads)
        # The older PR, whose own head the three runs tried, stays stopped, and the reason names it.
        dispatch, why, _ = verdict([old], failed, mine)
        self.assertFalse(dispatch)
        self.assertIn('PR #38', why)

    def test_failures_count_only_for_the_head_they_tried(self):
        # Fix check of 8b62eac: PR #41's own verification (run 7) was running, so three
        # recoveries that failed on PR #40 skipped it. Run 7 then ended without a final
        # status. The stale pending of #41 is still recovered: those failures are not its own.
        failed = [receipt('failure', created=f'2026-12-13T1{m}:00:00Z', run_id=600 + m) for m in (0, 1, 2)]
        skipped = proposal(41, sha='e' * 40, updated='2026-12-13T09:30:00Z')
        dispatch, why, reads = verdict([skipped], failed, {'e' * 40: [verification('pending', 7)]})
        self.assertTrue(dispatch)
        self.assertIn('PR #41 has a stale pending verification', why)
        self.assertIn(f'repos/{REPO}/commits/{"e" * 40}/statuses?per_page=100', reads)
        # Had those three runs written statuses on #41's head, they would stop it.
        tried = {'e' * 40: [verification('pending', r['id']) for r in reversed(failed)] + [verification('pending', 7)]}
        self.assertFalse(verdict([skipped], failed, tried)[0])
        # A push gives a new head, which none of them tried.
        self.assertTrue(verdict([skipped | {'head': skipped['head'] | {'sha': 'f' * 40}}], failed, tried)[0])

class ReconcileMainTests(unittest.TestCase):
    def run_main(self, event, dry_run='false', recovery=(True, 'PR #40 has no verification')):
        calls, asked = [], []

        def recover(now):
            asked.append(now)
            return recovery
        with patch.object(reconcile, 'api', side_effect=lambda *a, **k: calls.append(a)), \
                patch.object(reconcile, 'decisions', return_value=iter([])), \
                patch.object(reconcile, 'closed_pr_recoveries', return_value=iter([])), \
                patch.object(reconcile, 'verification_recovery', side_effect=recover), \
                patch.dict(os.environ, {'RECONCILE_DRY_RUN': dry_run, 'GITHUB_EVENT_NAME': event}, clear=True), \
                redirect_stdout(StringIO()) as out:
            reconcile.main()
        return calls, asked, [json.loads(line) for line in out.getvalue().splitlines()]

    def test_the_schedule_and_a_manual_run_dispatch_one_recovery(self):
        for event in ('schedule', 'workflow_dispatch'):
            calls, asked, _ = self.run_main(event)
            self.assertEqual(len(asked), 1, event)
            self.assertEqual(calls, [(f'repos/{REPO}/actions/workflows/reader-feedback-followup.yml/dispatches',
                                      {'ref': 'main', 'inputs': {'retry_failed': 'false'}})], event)

    def test_public_wake_ups_never_request_verification(self):
        # Same-repository runs can start from public events, so only the schedule and a
        # manual run may request it (paid_wakeup).
        for event in ('workflow_run', 'issues', 'issue_comment'):
            calls, asked, _ = self.run_main(event)
            self.assertEqual((calls, asked), ([], []), event)

    def test_dry_run_reports_without_dispatching(self):
        calls, _, report = self.run_main('workflow_dispatch', dry_run='true')
        self.assertEqual(calls, [])
        self.assertIn({'workflow': 'reader-feedback-followup.yml', 'verification_recovery': True, 'dispatch': True,
                       'dry_run': True, 'reason': 'PR #40 has no verification'}, report)

    def test_the_dispatch_carries_the_receipt_title(self):
        # The follow-up's run-name names a bot dispatch with retry_failed=false as the receipt.
        followup = (REPO_ROOT / '.github/workflows/reader-feedback-followup.yml').read_text()
        self.assertIn("github.event_name == 'workflow_dispatch' && github.actor == 'github-actions[bot]' && "
                      "!github.event.inputs.published_sha && github.event.inputs.retry_failed == 'false' && "
                      f"'{reconcile.VERIFY_TITLE}'", followup)



class RecoveryFollowUpTests(unittest.TestCase):
    """The follow-up that a recovery dispatch starts applies the same per-head limit."""

    # PR A: three recoveries wrote statuses on its head and failed; its last status is a stale
    # pending. PR B: new, no status. Codex review of 5f950ee: the reconciler skipped A but
    # requested a recovery for B, and the follow-up rebuilt A a fourth time.
    FAILED = [receipt('failure', created=f'2026-12-13T0{h}:00:00Z', run_id=700 + h) for h in (7, 8, 9)]
    A = proposal(38, sha='a' * 40, updated='2026-12-13T06:00:00Z')
    B = proposal(40, sha='c' * 40, updated='2026-12-13T10:00:00Z')
    A_STATUSES = [verification('pending', r['id']) for r in reversed(FAILED)]

    def plan(self, retry_failed='false', actor='github-actions[bot]'):
        writes = []

        def api(path, payload=None):
            if payload is not None:
                writes.append(path)
                return {}
            if path == FOLLOWUP_RUNS:
                return {'workflow_runs': self.FAILED}
            if path.endswith('/status'):
                return {'statuses': self.A_STATUSES[:1] if '/' + 'a' * 40 + '/' in path else []}
            if path.endswith('/statuses?per_page=100'):
                return self.A_STATUSES if '/' + 'a' * 40 + '/' in path else []
            if path.startswith(f'repos/{REPO}/actions/runs/'):
                return {'status': 'completed'}
            raise AssertionError(path)
        with TemporaryDirectory() as tmp:
            event_path, output = Path(tmp, 'event.json'), Path(tmp, 'output')
            event_path.write_text(json.dumps({'inputs': {'retry_failed': retry_failed}}))
            with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event_path), 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                                         'GITHUB_OUTPUT': str(output), 'GITHUB_RUN_ID': '77', 'PR_NUMBER': '',
                                         'GITHUB_ACTOR': actor}), \
                    patch.object(actions, 'api', side_effect=api), \
                    patch.object(actions, 'pages', return_value=[self.A, self.B]), \
                    patch.object(actions, 'notify'), redirect_stdout(StringIO()):
                actions.main()
            values = dict(line.split('=', 1) for line in output.read_text().splitlines())
        return [item['number'] for item in json.loads(values['matrix'])['include']], writes

    def test_the_reconciler_requests_a_recovery_for_b_only(self):
        dispatch, why, _ = verdict([self.A, self.B], self.FAILED, {'a' * 40: self.A_STATUSES})
        self.assertTrue(dispatch)
        self.assertIn('PR #40', why)

    def test_that_recovery_builds_b_and_leaves_the_stopped_head_of_a(self):
        built, writes = self.plan()
        self.assertEqual(built, [40])
        self.assertEqual(writes, [f'repos/{REPO}/statuses/{"c" * 40}'])

    def test_a_manual_retry_still_rebuilds_a(self):
        built, _ = self.plan(retry_failed='true', actor='Maokami')
        self.assertEqual(built, [38, 40])

    def test_a_new_head_of_a_is_built(self):
        pushed = self.A | {'head': self.A['head'] | {'sha': 'f' * 40}}
        with patch.object(self, 'A', pushed):
            self.assertEqual(self.plan()[0], [38, 40])


if __name__ == '__main__':
    unittest.main()
