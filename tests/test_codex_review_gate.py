"""Exercise the same evaluator loaded by the Codex review workflow."""

import json
import os
import subprocess
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

import yaml

WORKFLOW = Path(__file__).resolve().parents[1] / ".github/workflows/codex-review-gate.yml"
HEAD, OLD = "a" * 40, "b" * 40
CODEX = {"__typename": "Bot", "login": "chatgpt-codex-connector"}
HUMAN = {"__typename": "User", "login": "maintainer"}
PR = {"state": "OPEN", "headRefOid": HEAD, "isDraft": False, "author": HUMAN}


def load_gate():
    workflow = yaml.load(WORKFLOW.read_text(encoding="utf-8"), Loader=yaml.BaseLoader)
    evaluator = next(step for step in workflow["jobs"]["publish"]["steps"] if step["id"] == "evaluate")
    gate = types.ModuleType("codex_review_gate")
    exec(compile(evaluator["run"], str(WORKFLOW), "exec"), gate.__dict__)  # noqa: S102
    return gate


def comment(commit=HEAD, status="completed", unresolved=False, **fields):
    payload = {"code_review": {"commit_sha": commit, "status": status, "has_unresolved_findings": unresolved}}
    return {"author": CODEX, "editor": None, "body": f"<!-- codex-review-state:v1 {json.dumps(payload)} -->",
            "updatedAt": "2026-12-13T00:01:00Z", "lastEditedAt": None} | fields


def graphql_pr(pr):
    return {"data": {"repository": {"pullRequest": pr}}}


def connection_page(connection, nodes, cursor=None):
    page = {"nodes": nodes, "pageInfo": {"hasNextPage": cursor is not None, "endCursor": cursor}}
    return graphql_pr({connection: page})


def thread(*, resolved=False, outdated=False, author=CODEX):
    return {"isResolved": resolved, "isOutdated": outdated,
            "comments": {"nodes": [{"author": author}]}}


class CodexReviewGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gate = load_gate()

    def test_workflow_contract(self):
        workflow = yaml.load(WORKFLOW.read_text(encoding="utf-8"), Loader=yaml.BaseLoader)
        self.assertEqual(set(workflow["on"]), {
            "pull_request", "pull_request_review", "issue_comment", "workflow_dispatch", "schedule",
        })
        self.assertEqual(workflow["on"]["schedule"], [{"cron": "*/30 * * * *"}])
        self.assertEqual(workflow["jobs"]["publish"]["permissions"]["statuses"], "write")
        for job in workflow["jobs"].values():
            for step in job["steps"]:
                self.assertNotIn("uses", step)

    def test_decision(self):
        human = HUMAN
        automation = {"login": "maokami-pl-textbook", "__typename": "Bot"}
        clean = comment()
        without_findings = json.dumps({"code_review": {"commit_sha": HEAD, "status": "completed"}})
        cases = [
            ("draft", True, automation, [clean], [thread()], False, "pending"),
            ("pending", False, human, [], [], False, "pending"),
            ("in progress", False, human, [comment(status="in_progress")], [], False, "pending"),
            ("stale commit", False, human, [comment(OLD)], [], False, "pending"),
            ("unresolved findings", False, human, [comment(unresolved=True)], [], False, "failure"),
            ("unresolved thread", False, human, [clean], [thread()], False, "failure"),
            ("clean completed", False, human, [clean], [thread(resolved=True), thread(outdated=True),
                                                         thread(author=CODEX | {"login": "unrelated"})], False, "success"),
            ("automation PR", False, automation, [], [], False, "success"),
            ("actions automation", False, {"login": "github-actions", "__typename": "Bot"},
             [], [], False, "success"),
            ("unrelated textbook bot", False, {"login": "maokami-other-textbook", "__typename": "Bot"},
             [], [], False, "pending"),
            ("automation reviewed", False, automation, [], [], True, "pending"),
            ("automation with outdated thread", False, automation, [], [thread(outdated=True)], False, "pending"),
            ("automation lookalike", False, {"login": automation["login"], "__typename": "User"},
             [], [], False, "pending"),
            ("lookalike thread", False, human, [clean], [thread(author=CODEX | {"__typename": "User"})],
             False, "success"),
            ("lookalike marker", False, human, [comment(author=CODEX | {"__typename": "User"})],
             [], False, "pending"),
            ("lookalike editor", False, human, [comment(editor=CODEX | {"__typename": "User"})],
             [], False, "pending"),
            ("forged marker", False, human,
             [comment(author={"__typename": "User", "login": "maintainer"})], [], False, "pending"),
            ("user edited marker", False, human,
             [comment(editor={"__typename": "User", "login": "someone"})], [], False, "pending"),
            ("user edit cannot restore an older passing summary", False, human,
             [clean, comment(editor={"__typename": "User", "login": "someone"}, updatedAt="2026-12-13T00:02:00Z")],
             [], False, "pending"),
            ("other bot edited marker", False, human,
             [comment(editor={"__typename": "Bot", "login": "other-app"})], [], False, "pending"),
            ("connector edited marker", False, human, [comment(editor=CODEX)], [], False, "success"),
            ("completed marker without findings field", False, human,
             [comment(body=f"<!-- codex-review-state:v1 {without_findings} -->")],
             [], False, "pending"),
            ("broken JSON", False, human, [comment(body="<!-- codex-review-state:v1 {broken} -->")],
             [], False, "pending"),
            ("unclosed marker", False, human, [comment(body="<!-- codex-review-state:v1 {}")],
             [], False, "pending"),
            ("malformed latest summary", False, human,
             [clean, comment(body="<!-- codex-review-state:v1 {} -->")],
             [], False, "pending"),
            ("latest edit wins", False, human,
             [comment(editor=CODEX, lastEditedAt="2026-12-13T00:01:00Z"), comment(unresolved=True)],
             [], False, "success"),
        ]
        for name, draft, user, comments, threads, reviewed, expected in cases:
            with self.subTest(name=name):
                self.assertEqual(self.gate.decision(draft, HEAD, user, comments, threads, reviewed)[0], expected)

    def test_codex_login_requires_bot_type(self):
        self.assertFalse(self.gate.is_codex({"__typename": "User", "login": "chatgpt-codex-connector"}))

    def test_status_permission_denial(self):
        for stderr, allowed in (
            ("gh: Resource not accessible by integration (HTTP 403)", True),
            ("gh: API rate limit exceeded (HTTP 403)", False),
            ("gh: Unprocessable Entity (HTTP 422)", False),
        ):
            with self.subTest(stderr=stderr), patch.object(self.gate.subprocess, "run") as run:
                run.return_value = subprocess.CompletedProcess([], 1, stdout="", stderr=stderr)
                if allowed:
                    with patch("builtins.print") as notice:
                        self.gate.publish("owner/repo", 5, HEAD, "pending", "Waiting")
                        self.assertIn("::notice::", notice.call_args.args[0])
                else:
                    with self.assertRaises(subprocess.CalledProcessError):
                        self.gate.publish("owner/repo", 5, HEAD, "pending", "Waiting")
                self.assertIn(f"repos/owner/repo/statuses/{HEAD}", run.call_args.args[0])
                self.assertIn("context=Codex review", run.call_args.args[0])

    def test_publish_sends_status_to_current_commit(self):
        with (patch.object(self.gate.subprocess, "run", return_value=subprocess.CompletedProcess([], 0)) as run,
              patch("builtins.print")):
            self.gate.publish("owner/repo", 5, HEAD, "success", "Review completed")
        self.assertEqual(run.call_args.args[0], [
            "gh", "api", "--method", "POST", f"repos/owner/repo/statuses/{HEAD}",
            "-f", "context=Codex review", "-f", "state=success", "-f", "description=Review completed",
        ])

    def test_review_threads_pagination(self):
        first = {"nodes": [thread(resolved=True)], "pageInfo": {"hasNextPage": True, "endCursor": "next"}}
        final = {"nodes": [thread()], "pageInfo": {"hasNextPage": False, "endCursor": "last"}}
        responses = [{"data": {"repository": {"pullRequest": {"reviewThreads": page}}}} for page in (first, final)]
        with patch.object(self.gate, "api", side_effect=responses) as api:
            threads = self.gate.review_threads("owner/repo", 5)
        self.assertEqual(threads, first["nodes"] + final["nodes"])
        self.assertIn("cursor=next", api.call_args.args)

    def test_refresh_reads_comment_editor_across_graphql_pages(self):
        pr = graphql_pr(PR)
        edited = comment(editor={"__typename": "User", "login": "someone"}, updatedAt="2026-12-13T00:02:00Z")
        responses = [pr, connection_page("comments", [comment()], "next"),
                     connection_page("comments", [edited]), connection_page("reviewThreads", []), pr]
        with (patch.object(self.gate.subprocess, "check_output", side_effect=map(json.dumps, responses)) as gh,
              patch.object(self.gate, "publish") as publish):
            self.gate.refresh("owner/repo", 5)
        publish.assert_called_once_with("owner/repo", 5, HEAD, "pending", "Waiting for Codex review on current HEAD")
        first, first_page, next_page = (call.args[0] for call in gh.call_args_list[:3])
        self.assertEqual(first[:3], ["gh", "api", "graphql"])
        self.assertIn("isDraft", first[4])
        self.assertIn("headRefOid", first[4])
        self.assertIn("comments(first: 100, after: $cursor)", first_page[4])
        self.assertIn("editor { __typename login }", first_page[4])
        self.assertIn("cursor=next", next_page)

    def test_refresh_distinguishes_draft_closed_and_reviewed_automation_prs(self):
        draft = graphql_pr(PR | {"isDraft": True})
        closed = graphql_pr(PR | {"state": "MERGED"})
        automation = graphql_pr(PR | {"author": {"__typename": "Bot", "login": "maokami-pl-textbook"}})
        comments = connection_page("comments", [])
        threads = connection_page("reviewThreads", [])
        reviews = [[{"user": {"type": "Bot", "login": "chatgpt-codex-connector[bot]"}}]]
        for name, responses, expected in (
            ("closed", [closed], None),
            ("draft", [draft, draft], "pending"),
            ("reviewed automation", [automation, comments, threads, reviews, automation], "pending"),
            ("unreviewed automation", [automation, comments, threads, [[]], automation], "success"),
        ):
            with (self.subTest(name=name),
                  patch.object(self.gate, "api", side_effect=responses) as api,
                  patch.object(self.gate, "publish") as publish):
                self.gate.refresh("owner/repo", 5)
                self.assertEqual(api.call_count, len(responses))
                if expected is None:
                    publish.assert_not_called()
                else:
                    self.assertEqual(publish.call_args.args[3], expected)

    def test_refresh_stays_on_current_head_and_recovers_read_failure(self):
        pr = graphql_pr(PR)
        for replacement in ({"headRefOid": OLD}, {"isDraft": True}, {"state": "CLOSED"}):
            with (self.subTest(replacement=replacement),
                  patch.object(self.gate, "api", side_effect=[pr, connection_page("comments", [comment()]), graphql_pr(PR | replacement)]),
                  patch.object(self.gate, "review_threads", return_value=[]),
                  patch.object(self.gate, "publish") as publish):
                self.gate.refresh("owner/repo", 5)
                publish.assert_not_called()

        api_error = subprocess.CalledProcessError(1, ["gh", "api"])
        with patch.object(self.gate, "api", side_effect=[pr, api_error, pr]), patch.object(self.gate, "publish") as publish:
            with self.assertRaises(subprocess.CalledProcessError):
                self.gate.refresh("owner/repo", 5)
            publish.assert_called_once_with("owner/repo", 5, HEAD, "pending", "Could not read Codex review evidence")

        with (patch.object(self.gate, "api", side_effect=[pr, connection_page("comments", [comment()]), pr]),
              patch.object(self.gate, "review_threads", return_value=[]),
              patch.object(self.gate, "publish") as publish):
            self.gate.refresh("owner/repo", 5)
            publish.assert_called_once_with("owner/repo", 5, HEAD, "success", "Codex review completed on current HEAD")

    def test_event_entry_points(self):
        with tempfile.TemporaryDirectory() as temp:
            event = Path(temp) / "event.json"
            env = {"GITHUB_EVENT_PATH": str(event), "GITHUB_REPOSITORY": "owner/repo"}
            for name, payload, requested, number in (
                ("pull_request", {"pull_request": {"number": 5}}, "", 5),
                ("pull_request_review", {"pull_request": {"number": 6}}, "", 6),
                ("issue_comment", {"issue": {"number": 7, "pull_request": {}}}, "", 7),
                ("workflow_dispatch", {}, "8", 8),
            ):
                event.write_text(json.dumps(payload), encoding="utf-8")
                with (self.subTest(event=name),
                      patch.dict(os.environ, env | {"GITHUB_EVENT_NAME": name, "REQUESTED_PR": requested}),
                      patch.object(self.gate, "refresh") as refresh):
                    self.gate.main()
                    refresh.assert_called_once_with("owner/repo", number)

            event.write_text("{}", encoding="utf-8")
            with (patch.dict(os.environ, env | {"GITHUB_EVENT_NAME": "workflow_dispatch", "REQUESTED_PR": "0"}),
                  self.assertRaisesRegex(SystemExit, "positive pull request number")):
                self.gate.main()
            with (patch.dict(os.environ, env | {"GITHUB_EVENT_NAME": "pull_request"}),
                  patch.object(self.gate, "refresh") as refresh):
                self.gate.main()
                refresh.assert_not_called()

    def test_scheduled_refresh_reconciles_status_without_reposting_unchanged_results(self):
        repo, number = "owner/repo", 5
        failure = "Unresolved Codex review findings"
        success = "Codex review completed on current HEAD"
        posted = {"context": "Codex review", "state": "failure", "description": failure}
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        event = Path(temp.name) / "event.json"
        event.write_text('{"schedule": "*/30 * * * *"}', encoding="utf-8")
        env = {"GITHUB_EVENT_PATH": str(event), "GITHUB_REPOSITORY": repo,
               "GITHUB_EVENT_NAME": "schedule", "REQUESTED_PR": str(number)}
        for name, resolved, previous, latest, expected in (
            ("unchanged failure", False, [posted], PR, None),
            ("resolved thread", True, [posted], PR, ("success", success)),
            ("changed state", False, [posted | {"state": "pending"}], PR, ("failure", failure)),
            ("changed description", False, [posted | {"description": "Previous failure"}], PR, ("failure", failure)),
            ("missing status", True, [], PR, ("success", success)),
            ("head changed", True, [posted], PR | {"headRefOid": OLD}, None),
        ):
            statuses = [{"statuses": [posted | {"context": "Other check"}]}, {"statuses": previous}]
            responses = [graphql_pr(PR), connection_page("comments", [comment()]),
                         connection_page("reviewThreads", [thread(resolved=resolved)]), statuses, graphql_pr(latest)]
            with (self.subTest(name=name), patch.dict(os.environ, env),
                  patch.object(self.gate, "api", side_effect=responses) as api,
                  patch.object(self.gate, "publish") as publish):
                self.gate.main()
                api.assert_any_call(f"repos/{repo}/commits/{HEAD}/status?per_page=100", "--paginate", "--slurp")
                if expected is None:
                    publish.assert_not_called()
                else:
                    publish.assert_called_once_with(repo, number, HEAD, *expected)
