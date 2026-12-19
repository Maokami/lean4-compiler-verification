"""tools/retry_network.sh retries network failures only and never hides a failure."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "tools" / "retry_network.sh"

# Prints the next line of $PLAN (one "exit-status message" per run) and exits with it.
STEP = r"""
n=$(($(cat "$DIR/runs" 2>/dev/null || echo 0) + 1))
echo "$n" > "$DIR/runs"
line=$(sed -n "${n}p" "$PLAN")
echo "${line#* }" >&2
exit "${line%% *}"
"""


class RetryNetworkTest(unittest.TestCase):
    def run_plan(self, *plan, cleanup=None, delay="0"):
        with tempfile.TemporaryDirectory() as work:
            Path(work, "plan").write_text("".join(line + "\n" for line in plan))
            env = dict(os.environ, DIR=work, PLAN=str(Path(work, "plan")),
                       RETRY_DELAY=delay, RETRY_ATTEMPTS="3")
            env.pop("RETRY_CLEANUP", None)
            if cleanup:
                env["RETRY_CLEANUP"] = cleanup
            result = subprocess.run(["sh", str(SCRIPT), "sh", "-c", STEP], env=env,
                                    capture_output=True, text=True)
            runs = int(Path(work, "runs").read_text())
            cleaned = Path(work, "cleaned").read_text() if Path(work, "cleaned").exists() else ""
            return result, runs, cleaned

    def test_success_runs_once(self):
        result, runs, _ = self.run_plan("0 done")
        self.assertEqual((result.returncode, runs), (0, 1))
        self.assertIn("done", result.stdout)

    def test_build_failure_is_not_retried(self):
        result, runs, _ = self.run_plan("1 error: ToyJaxBook/Ch05.lean:3:0: unknown identifier",
                                        "0 never reached")
        self.assertEqual((result.returncode, runs), (1, 1))
        self.assertIn("unknown identifier", result.stdout)

    def test_network_failures_are_retried_until_success(self):
        result, runs, cleaned = self.run_plan(
            "128 fatal: unable to access 'https://github.com/leanprover/lean4-cli/': SSL connection timeout",
            "7 curl: (7) Failed to connect to github.com port 443 after 25 ms: Couldn't connect to server",
            "0 fetched", cleanup='echo x >> "$DIR/cleaned"')
        self.assertEqual((result.returncode, runs, cleaned), (0, 3, "x\nx\n"))
        self.assertIn("attempt 2 of 3", result.stderr)

    def test_persistent_network_failure_keeps_its_status(self):
        result, runs, _ = self.run_plan(*["128 fatal: unable to access 'https://github.com/x/': "
                                          "Failed to connect to github.com port 443"] * 4)
        self.assertEqual((result.returncode, runs), (128, 3))
        self.assertIn("after 3 attempts", result.stderr)

    def test_build_failure_after_a_network_retry_is_not_retried(self):
        result, runs, _ = self.run_plan("128 fatal: unable to access 'https://github.com/x/': early EOF",
                                        "2 error: build failed", "0 never reached")
        self.assertEqual((result.returncode, runs), (2, 2))

    def test_http_5xx_answers_are_retried(self):
        # elan prints this for a 5xx answer of releases.lean-lang.org or GitHub Releases.
        result, runs, _ = self.run_plan(
            "1 error: could not download file from 'https://releases.lean-lang.org/lean4/v4.36.0/"
            "lean-4.36.0-linux.tar.zst' caused by: http request returned an unsuccessful status code: 503",
            "22 curl: (22) The requested URL returned error: 502",
            "0 installed")
        self.assertEqual((result.returncode, runs), (0, 3))

    def test_missing_urls_are_not_retried(self):
        for message in [
            "1 caused by: http request returned an unsuccessful status code: 404",
            "22 curl: (22) The requested URL returned error: 404",
            "128 fatal: unable to access 'https://github.com/leanprover/nope/': "
            "The requested URL returned error: 403",
        ]:
            with self.subTest(message=message):
                result, runs, _ = self.run_plan(message, "0 never reached")
                self.assertEqual((result.returncode, runs), (int(message.split()[0]), 1))

    def test_the_delay_doubles(self):
        result, runs, _ = self.run_plan(*["7 curl: (7) Failed to connect to github.com port 443"] * 3,
                                        delay="1")
        self.assertEqual((result.returncode, runs), (7, 3))
        self.assertIn("attempt 1 of 3; retrying in 1s", result.stderr)
        self.assertIn("attempt 2 of 3; retrying in 2s", result.stderr)

    def test_failing_cleanup_stops_the_retries(self):
        result, runs, _ = self.run_plan("128 Could not resolve host: github.com", "0 never reached",
                                        cleanup="exit 9")
        self.assertEqual((result.returncode, runs), (9, 1))


if __name__ == "__main__":
    unittest.main()
