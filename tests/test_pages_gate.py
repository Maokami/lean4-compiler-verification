import itertools
import os
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class PagesGateTest(unittest.TestCase):
    def test_publish_matrix(self):
        for event, ref, repo, enabled in itertools.product(
            ("push", "pull_request", "workflow_dispatch"),
            ("refs/heads/main", "refs/pull/1/merge", "refs/heads/topic"),
            ("1484306040", "1"),
            ("true", "false", ""),
        ):
            with self.subTest(event=event, ref=ref, repo=repo, enabled=enabled):
                result = subprocess.check_output(
                    ["sh", ROOT / "tools/pages-eligible.sh"],
                    text=True,
                    env={
                        **os.environ,
                        "GITHUB_EVENT_NAME": event,
                        "GITHUB_REF": ref,
                        "GITHUB_REPOSITORY_ID": repo,
                        "BOOK_PUBLIC_PAGES_ENABLED": enabled,
                    },
                )
                allowed = event in ("push", "workflow_dispatch") and (ref, repo, enabled) == (
                    "refs/heads/main",
                    "1484306040",
                    "true",
                )
                self.assertEqual(result.strip(), "publish=" + str(allowed).lower())
