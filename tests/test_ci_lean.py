"""tools/ci_lean.sh, run with stand-in elan and lake on a copy of its directory layout."""

import json
import os
import shutil
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Fails once on the network, as the clone of run 50427022958 did, then lists the packages
# the retry left in place.
LAKE = """#!/bin/sh
if [ ! -e "$STATE/failed" ]; then
    touch "$STATE/failed"
    echo "fatal: unable to access 'https://github.com/leanprover/lean4-cli/': SSL connection timeout"
    exit 1
fi
ls .lake/packages > "$STATE/left"
echo "$*" > "$STATE/args"
"""
ELAN = """#!/bin/sh
echo "$*" >> "$STATE/elan"
"""


def executable(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)


def git(*args, cwd):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                   cwd=cwd, check=True, capture_output=True)


class CiLeanTest(unittest.TestCase):
    def setUp(self):
        self.work = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.work)
        self.repo = self.work / "repo"
        for name in ["ci_lean.sh", "retry_network.sh"]:
            (self.repo / "tools").mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / "tools" / name, self.repo / "tools" / name)
        self.state = self.work / "state"
        self.state.mkdir()
        self.elan = self.work / "elan"
        self.env = dict(os.environ, STATE=str(self.state), ELAN_HOME=str(self.elan),
                        RETRY_DELAY="0")
        self.env.pop("GITHUB_PATH", None)

    def run_script(self, mode):
        return subprocess.run(["sh", str(self.repo / "tools" / "ci_lean.sh"), mode],
                              env=self.env, capture_output=True, text=True)

    def test_a_retry_drops_only_the_packages_not_at_their_revision(self):
        verso = self.repo / "verso"
        packages = verso / ".lake" / "packages"
        good = packages / "verso"
        good.mkdir(parents=True)
        git("init", "-q", cwd=good)
        git("commit", "-q", "--allow-empty", "-m", "pinned", cwd=good)
        rev = subprocess.run(["git", "rev-parse", "HEAD"], cwd=good, check=True,
                             capture_output=True, text=True).stdout.strip()
        cut = packages / "Cli"  # cloned, never checked out: HEAD is unborn
        cut.mkdir()
        git("init", "-q", cwd=cut)
        (packages / "local").mkdir()  # a path dependency has no revision to compare
        (verso / "lake-manifest.json").write_text(json.dumps({"packages": [
            {"type": "git", "name": "verso", "rev": rev},
            {"type": "git", "name": "Cli", "rev": "50810f72af7618bee62fe9800dc26e806c188703"},
            {"type": "git", "name": "subverso", "rev": "f9c40d40521bc71f0c33bff422d085dd86d359bd"},
            {"type": "path", "name": "local", "dir": "../local"},
        ]}))
        executable(self.elan / "bin" / "lake", LAKE)
        result = self.run_script("verso-deps")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.state / "left").read_text().split(), ["local", "verso"])
        self.assertEqual((self.state / "args").read_text().strip(), "env true")
        self.assertIn("removing the incomplete package .lake/packages/Cli", result.stdout)

    def test_the_build_error_of_lake_is_not_retried(self):
        (self.repo / "verso").mkdir()
        (self.repo / "verso" / "lake-manifest.json").write_text('{"packages": []}')
        executable(self.elan / "bin" / "lake", "#!/bin/sh\necho 'error: lakefile.toml: bad'\nexit 3\n")
        result = self.run_script("verso-deps")
        self.assertEqual(result.returncode, 3)
        self.assertNotIn("retrying", result.stderr)

    def test_toolchain_installs_each_pinned_toolchain_once_and_sets_the_path(self):
        (self.repo / "verso").mkdir()
        (self.repo / "pilot").mkdir()
        # One file without its final newline must not run into the next.
        (self.repo / "verso" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0")
        (self.repo / "pilot" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        executable(self.elan / "bin" / "elan", ELAN)
        github_path = self.work / "github-path"
        self.env["GITHUB_PATH"] = str(github_path)
        result = self.run_script("toolchain")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.state / "elan").read_text().splitlines(),
                         ["toolchain install leanprover/lean4:v4.36.0", "toolchain list"])
        self.assertEqual(github_path.read_text(), f"{self.elan / 'bin'}\n")

    def test_an_unknown_mode_is_refused(self):
        self.assertEqual(self.run_script("build").returncode, 2)


if __name__ == "__main__":
    unittest.main()
