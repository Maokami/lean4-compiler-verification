"""Publish the verified reader edition to its dedicated repository and check Pages."""

import argparse
import hashlib
import json
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlopen

from release_site import PUBLIC, verify

REPOSITORY = "Maokami/learning-lean4-by-verifying-a-compiler-public"
REMOTE = f"git@github.com:{REPOSITORY}.git"
OWNER, PROJECT = REPOSITORY.split("/")
SITE_URL = f"https://{OWNER.lower()}.github.io/{PROJECT}/"


def publish(site: Path, remote: str, expected_digest: str) -> None:
    verify(site)
    manifest = (site / "release.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != expected_digest:
        raise ValueError("downloaded manifest digest differs from verified build")
    sha = json.loads(manifest)["source_commit"]
    names = sorted(PUBLIC | {"release.json"})
    with tempfile.TemporaryDirectory() as work:
        # An empty object database has no references or alternates to the source repo.
        subprocess.run(["git", "init", "-q", "--bare", work], check=True)

        def git(*args: str, stdin: str | None = None) -> str:
            return subprocess.check_output(
                ["git", "-C", work, *args], input=stdin, text=True
            ).strip()

        # Store literal bytes without working-tree clean filters or newline conversion.
        paths = [str((site / name).resolve()) for name in names]
        blobs = git("hash-object", "-w", "--no-filters", "--", *paths).splitlines()
        index = "".join(
            f"100644 {blob}\t{name}\n" for name, blob in zip(names, blobs, strict=True)
        )
        git("update-index", "--index-info", stdin=index)
        tree = git("write-tree")
        parents = []
        if git("ls-remote", remote, "refs/heads/main"):
            git("fetch", "--quiet", "--no-tags", "--depth=1", remote, "refs/heads/main")
            if git("rev-parse", "FETCH_HEAD^{tree}") == tree:
                print(f"Public main already contains {sha}")
                return
            parents = ["-p", git("rev-parse", "FETCH_HEAD")]
        commit = git(
            "-c",
            "user.name=github-actions[bot]",
            "-c",
            "user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit-tree",
            tree,
            *parents,
            "-m",
            f"Publish textbook {sha}",
        )
        git("push", remote, f"{commit}:refs/heads/main")
        print(f"Published source {sha} as public commit {commit}")


def smoke(base: str, sha: str, expected_digest: str) -> None:
    def get(path: str) -> bytes:
        with urlopen(f"{base.rstrip('/')}/{path}?sha={sha}", timeout=15) as response:
            return response.read()

    raw = get("release.json")
    if hashlib.sha256(raw).hexdigest() != expected_digest:
        raise ValueError("hosted manifest digest differs from expected release")
    release = json.loads(raw)
    if release["source_commit"] != sha:
        raise ValueError(
            f"expected source_commit {sha}, served {release['source_commit']}"
        )
    hashes = release["sha256"]
    if set(hashes) != PUBLIC:
        raise ValueError("hosted file inventory differs from public allowlist")

    def check_file(name: str) -> None:
        if hashlib.sha256(get(name)).hexdigest() != hashes[name or "index.html"]:
            raise ValueError(f"hosted file differs from manifest: {name or '/'}")

    # Branch Pages may process files. Check its root route and the actual public bytes.
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(check_file, ["", *sorted(PUBLIC)]))
    print(f"Verified {sha} at {base}")


def audit(remote: str, base: str) -> None:
    with tempfile.TemporaryDirectory() as work:
        site = Path(work) / "main"
        subprocess.run(
            [
                "git",
                "clone",
                "--quiet",
                "--depth=1",
                "--single-branch",
                "--branch",
                "main",
                "--no-tags",
                "--separate-git-dir",
                str(Path(work) / "objects"),
                remote,
                site,
            ],
            check=True,
        )
        (
            site / ".git"
        ).unlink()  # Audit the public tree, excluding Git's worktree pointer.
        verify(site)
        raw = (site / "release.json").read_bytes()
        smoke(base, json.loads(raw)["source_commit"], hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("audit")
    upload = commands.add_parser("publish")
    upload.add_argument("directory", type=Path)
    upload.add_argument("manifest_digest")
    check = commands.add_parser("smoke")
    check.add_argument("source_commit")
    check.add_argument("manifest_digest")
    args = parser.parse_args()
    if args.mode == "publish":
        publish(args.directory, REMOTE, args.manifest_digest)
    elif args.mode == "audit":
        audit(f"https://github.com/{REPOSITORY}.git", SITE_URL)
    else:
        smoke(SITE_URL, args.source_commit, args.manifest_digest)
