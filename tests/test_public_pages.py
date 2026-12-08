import hashlib
import http.server
import json
import runpy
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

from public_site import ROOT, seal, write_site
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
        self.site = self.root / pages.PROJECT
        self.source = self.root / "private"
        self.source.mkdir()
        git(self.source, "init", "-q", "-b", "main")
        git(self.source, "config", "user.name", "Test author")
        git(self.source, "config", "user.email", "test@example.invalid")
        (self.source / "private-notes").write_text("Private source marker")
        git(self.source, "add", ".")
        git(self.source, "commit", "-qm", "Private source A")
        self.sha = git(self.source, "rev-parse", "HEAD")
        for patcher in (
            patch.object(release, "ROOT", self.source),
            # The stand-in has the published layout but no book pages to check.
            patch.object(release, "check_structure"),
        ):
            patcher.start()
            self.addCleanup(patcher.stop)
        write_site(self.site, self.sha)
        self.names = sorted(p.relative_to(self.site).as_posix()
                            for p in self.site.rglob("*") if p.is_file())

    def seal(self):
        seal(self.site, git(self.source, "rev-parse", "HEAD"))

    def digest(self):
        return hashlib.sha256((self.site / "release.json").read_bytes()).hexdigest()

    def test_check_accepts_only_the_verified_build(self):
        pages.check(self.site, self.digest())
        with self.assertRaisesRegex(ValueError, "digest"):
            pages.check(self.site, "0" * 64)
        # A file changed after the verify job sealed the build is refused.
        digest = self.digest()
        (self.site / "index.html").write_text("changed after verification")
        with self.assertRaisesRegex(ValueError, "release manifest mismatch: index.html"):
            pages.check(self.site, digest)

    def test_served_project_path_sha_and_bilingual_bytes(self):
        server = http.server.ThreadingHTTPServer(
            ("127.0.0.1", 0), partial(QuietHTTP, directory=self.root)
        )
        self.addCleanup(server.server_close)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.shutdown)
        project_path = "/lean4-compiler-verification/"
        self.assertEqual(urlsplit(pages.SITE_URL).path, project_path)
        base = f"http://127.0.0.1:{server.server_port}{project_path}"
        pages.smoke(base, self.sha, self.digest())
        pages.audit(base)
        with self.assertRaisesRegex(ValueError, "source_commit"):
            pages.smoke(base, "1" * 40, self.digest())
        with self.assertRaisesRegex(ValueError, "digest"):
            pages.smoke(base, self.sha, "0" * 64)

        def serve_wrong_root(handler):
            if urlsplit(handler.path).path == project_path:
                handler.path = f"/{pages.PROJECT}/chapter-01/index.html"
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
        del wrong["sha256"]["pilot/Chapter01/First.lean"]
        manifest.write_text(json.dumps(wrong))
        with self.assertRaisesRegex(ValueError, "inventory"):
            pages.smoke(base, self.sha, self.digest())
        wrong = json.loads(saved)
        wrong["sha256"][".env"] = wrong["sha256"]["index.html"]
        manifest.write_text(json.dumps(wrong))
        with self.assertRaisesRegex(ValueError, "inventory"):
            pages.smoke(base, self.sha, self.digest())
        manifest.write_bytes(saved)
        (self.site / "ko/chapter-01/index.html").write_bytes(b"stale response")
        with self.assertRaisesRegex(ValueError, "ko/chapter-01/"):
            pages.smoke(base, self.sha, self.digest())

    def test_command_line_runs_each_mode(self):
        # book.yml and pages-audit.yml call the script, not the functions.
        script = Path(pages.__file__)

        def run(*args):
            with patch.object(sys, "argv", [str(script), *args]):
                runpy.run_path(str(script), run_name="__main__")

        with patch("builtins.print") as printed:
            run("check", str(self.site), self.digest())
        self.assertIn("Checked", printed.call_args.args[0])
        with self.assertRaisesRegex(ValueError, "digest"):
            run("check", str(self.site), "0" * 64)
        for mode, args in (("smoke", (self.sha, self.digest())), ("audit", ())):
            with self.subTest(mode=mode), patch("urllib.request.urlopen", side_effect=OSError("offline")):
                # Each mode reaches its own function, which fetches release.json first.
                with self.assertRaisesRegex(OSError, "offline"):
                    run(mode, *args)

    def test_audit_requires_the_release_of_the_current_checkout(self):
        server = http.server.ThreadingHTTPServer(
            ("127.0.0.1", 0), partial(QuietHTTP, directory=self.root)
        )
        self.addCleanup(server.server_close)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.shutdown)
        base = f"http://127.0.0.1:{server.server_port}/{pages.PROJECT}/"
        pages.audit(base)
        # A newer main commit that Pages does not serve yet fails the audit.
        (self.source / "private-notes").write_text("Private source B")
        git(self.source, "commit", "-qam", "Private source B")
        with self.assertRaisesRegex(ValueError, "source_commit"):
            pages.audit(base)
