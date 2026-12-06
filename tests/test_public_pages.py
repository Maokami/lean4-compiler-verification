import hashlib
import http.server
import json
import os
import subprocess
import sys
import tempfile
import threading
import unittest
from functools import partial
from pathlib import Path
from unittest.mock import patch
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import public_pages as pages
import release_site as release


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


class QuietHTTP(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


class PublicPagesTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.remote = self.root / "remote.git"
        subprocess.run(
            ["git", "init", "-q", "--bare", "-b", "main", self.remote], check=True
        )
        self.site = self.root / pages.PROJECT
        self.site.mkdir()
        with patch.object(release.build_book, "audit"):
            for number, (sources, ids) in release.build_book.CHAPTERS.items():
                release.build_book.render_chapter(
                    self.site,
                    number,
                    sources,
                    ids,
                    render_feedback=release.public_feedback,
                )
        release.finish(self.site)
        self.source = self.root / "private"
        self.source.mkdir()
        git(self.source, "init", "-q", "-b", "main")
        git(self.source, "config", "user.name", "Test author")
        git(self.source, "config", "user.email", "test@example.invalid")
        (self.source / "pilot").mkdir()
        (self.source / "pilot/lean-toolchain").write_bytes(
            (ROOT / "pilot/lean-toolchain").read_bytes()
        )
        (self.source / "private-notes").write_text("Private source marker")
        git(self.source, "add", ".")
        git(self.source, "commit", "-qm", "Private source A")
        self.sha = git(self.source, "rev-parse", "HEAD")
        patcher = patch.object(release, "ROOT", self.source)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.seal()

    def seal(self):
        (self.site / "release.json").write_text(
            json.dumps(release.manifest(self.site), indent=2) + "\n"
        )

    def digest(self):
        return hashlib.sha256((self.site / "release.json").read_bytes()).hexdigest()

    def test_publish_retry_and_rejected_push_preserve_public_history(self):
        pages.publish(self.site, str(self.remote), self.digest())
        first = git(self.remote, "rev-parse", "main")
        self.assertEqual(git(self.remote, "rev-list", "--parents", "main"), first)
        names = git(self.remote, "ls-tree", "-r", "--name-only", "main").splitlines()
        self.assertEqual(len(names), 108)
        self.assertEqual(set(names), release.PUBLIC | {"release.json"})
        for private_object in [
            self.sha,
            git(self.source, "rev-parse", "HEAD:private-notes"),
        ]:
            missing = subprocess.run(
                ["git", "-C", self.remote, "cat-file", "-e", private_object],
                capture_output=True,
                check=False,
            )
            self.assertNotEqual(missing.returncode, 0)
        for name in names:
            blob = subprocess.check_output(
                ["git", "-C", self.remote, "show", f"main:{name}"]
            )
            self.assertEqual(blob, (self.site / name).read_bytes(), name)
        pages.publish(self.site, str(self.remote), self.digest())
        self.assertEqual(git(self.remote, "rev-parse", "main"), first)

        original = (self.site / "index.html").read_bytes()
        (self.source / "private-notes").write_text("Private change B")
        git(self.source, "commit", "-qam", "Private source B")
        second_source = git(self.source, "rev-parse", "HEAD")
        with (self.site / "index.html").open("ab") as stream:
            stream.write(b"\n")
        self.seal()
        with self.assertRaisesRegex(ValueError, "digest"):
            pages.publish(self.site, str(self.remote), "0" * 64)
        (self.site / ".env").touch()
        with self.assertRaisesRegex(ValueError, "inventory"):
            pages.publish(self.site, str(self.remote), self.digest())
        (self.site / ".env").unlink()
        hook = self.remote / "hooks/pre-receive"
        hook.write_text("#!/bin/sh\nexit 1\n")
        hook.chmod(0o755)
        with self.assertRaises(subprocess.CalledProcessError):
            pages.publish(self.site, str(self.remote), self.digest())
        self.assertEqual(git(self.remote, "rev-parse", "main"), first)

        hook.unlink()
        pages.publish(self.site, str(self.remote), self.digest())
        second = git(self.remote, "rev-parse", "main")
        self.assertEqual(git(self.remote, "rev-parse", "main^"), first)
        self.assertEqual(
            json.loads(git(self.remote, "show", "main:release.json"))["source_commit"],
            second_source,
        )
        git(self.source, "revert", "--no-edit", "HEAD")
        revert = git(self.source, "rev-parse", "HEAD")
        (self.site / "index.html").write_bytes(original)
        self.seal()
        pages.publish(self.site, str(self.remote), self.digest())
        self.assertEqual(git(self.remote, "rev-parse", "main^"), second)
        self.assertEqual(
            git(self.remote, "diff", "--name-only", first, "main"), "release.json"
        )
        self.assertEqual(
            json.loads(git(self.remote, "show", "main:release.json"))["source_commit"],
            revert,
        )

    def test_concurrent_public_commit_survives_a_late_push(self):
        pages.publish(self.site, str(self.remote), self.digest())
        editor = self.root / "editor"
        subprocess.run(["git", "clone", "-q", self.remote, editor], check=True)
        with (editor / "index.html").open("ab") as stream:
            stream.write(b"\n<!-- concurrent public edit -->\n")
        git(editor, "config", "user.name", "Editor")
        git(editor, "config", "user.email", "editor@example.invalid")
        git(editor, "commit", "-qam", "Concurrent public edit")
        competing = git(editor, "rev-parse", "HEAD")
        with (self.site / "index.html").open("ab") as stream:
            stream.write(b"\n")
        self.seal()
        check_output = subprocess.check_output

        def advance_before_push(command, **kwargs):
            if command[3:4] == ["push"]:
                subprocess.run(
                    ["git", "-C", editor, "push", "origin", "main"], check=True
                )
            return check_output(command, **kwargs)

        with (
            patch.object(subprocess, "check_output", side_effect=advance_before_push),
            self.assertRaises(subprocess.CalledProcessError) as rejected,
        ):
            pages.publish(self.site, str(self.remote), self.digest())
        self.assertIn("push", rejected.exception.cmd)
        self.assertEqual(git(self.remote, "rev-parse", "main"), competing)

    def test_file_changed_after_directory_check_is_not_pushed(self):
        def change_after_verify(site):
            release.verify(site)
            (site / "chapter01-en.html").write_bytes(b"unverified content")

        with (
            patch.object(pages, "verify", side_effect=change_after_verify),
            self.assertRaisesRegex(ValueError, "artifact changed.*chapter01-en"),
        ):
            pages.publish(self.site, str(self.remote), self.digest())
        self.assertEqual(git(self.remote, "for-each-ref"), "")

    def test_private_git_index_cannot_add_paths_to_public_tree(self):
        # Simulate a caller with its own index and object directory in the environment.
        index = self.root / "private-index"
        env = {
            "GIT_INDEX_FILE": str(index),
            "GIT_ALTERNATE_OBJECT_DIRECTORIES": str(self.source / ".git/objects"),
        }
        with patch.dict(os.environ, env):
            git(self.source, "read-tree", "HEAD")
            saved_index = index.read_bytes()
            pages.publish(self.site, str(self.remote), self.digest())
            names = git(
                self.remote, "ls-tree", "-r", "--name-only", "main"
            ).splitlines()
            self.assertEqual(set(names), release.PUBLIC | {"release.json"})
            self.assertEqual(index.read_bytes(), saved_index)

    def test_served_project_path_sha_and_bilingual_bytes(self):
        server = http.server.ThreadingHTTPServer(
            ("127.0.0.1", 0), partial(QuietHTTP, directory=self.root)
        )
        self.addCleanup(server.server_close)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.shutdown)
        project_path = "/learning-lean4-by-verifying-a-compiler-public/"
        self.assertEqual(urlsplit(pages.SITE_URL).path, project_path)
        base = f"http://127.0.0.1:{server.server_port}{project_path}"
        pages.smoke(base, self.sha, self.digest())
        pages.publish(self.site, str(self.remote), self.digest())
        pages.audit(self.remote.as_uri(), base)
        with self.assertRaisesRegex(ValueError, "source_commit"):
            pages.smoke(base, "1" * 40, self.digest())
        with self.assertRaisesRegex(ValueError, "digest"):
            pages.smoke(base, self.sha, "0" * 64)

        def serve_wrong_root(handler):
            if urlsplit(handler.path).path == project_path:
                handler.path = f"/{pages.PROJECT}/chapter01-en.html"
            http.server.SimpleHTTPRequestHandler.do_GET(handler)

        with (
            patch.object(QuietHTTP, "do_GET", serve_wrong_root),
            self.assertRaisesRegex(
                ValueError, r"hosted file differs from manifest: /$"
            ),
        ):
            pages.smoke(base, self.sha, self.digest())
        manifest = self.site / "release.json"
        saved = manifest.read_bytes()
        wrong = json.loads(saved)
        del wrong["sha256"]["chapter01-en.html"]
        manifest.write_text(json.dumps(wrong))
        with self.assertRaisesRegex(ValueError, "inventory"):
            pages.smoke(base, self.sha, self.digest())
        manifest.write_bytes(saved)
        (self.site / "hints01-ko.html").write_bytes(b"stale response")
        with self.assertRaisesRegex(ValueError, "hints01-ko.html"):
            pages.smoke(base, self.sha, self.digest())
        drift = self.root / "unapproved"
        subprocess.run(["git", "clone", "-q", self.remote, drift], check=True)
        (drift / "unlisted.txt").write_text("unexpected file")
        git(drift, "add", "unlisted.txt")
        git(
            drift,
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "-qm",
            "Unexpected public change",
        )
        git(drift, "push", "origin", "main")
        with self.assertRaisesRegex(ValueError, "inventory"):
            pages.audit(self.remote.as_uri(), base)
