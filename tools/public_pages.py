"""Publish the verified reader edition to its dedicated repository and check Pages."""

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen

from release_site import check_names, verify

REPOSITORY = "Maokami/lean4-compiler-verification-public"
REMOTE = f"git@github.com:{REPOSITORY}.git"
OWNER, PROJECT = REPOSITORY.split("/")
SITE_URL = f"https://{OWNER.lower()}.github.io/{PROJECT}/"


def separate_git_environment() -> dict[str, str]:
    # Git's repository-local overrides include the caller's index and object stores.
    env = os.environ.copy()
    local = subprocess.check_output(["git", "rev-parse", "--local-env-vars"], text=True)
    for key in local.splitlines():
        env.pop(key, None)
    return env


def publish(site: Path, remote: str, expected_digest: str) -> None:
    verify(site)
    manifest = (site / "release.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != expected_digest:
        raise ValueError("downloaded manifest digest differs from verified build")
    metadata = json.loads(manifest)
    sha = metadata["source_commit"]
    hashes = {**metadata["sha256"], "release.json": expected_digest}
    env = separate_git_environment()
    # verify() matched release.json to the directory, so it lists every published file.
    names = sorted(hashes)
    with tempfile.TemporaryDirectory() as work:
        # An empty object database has no references or alternates to the source repo.
        subprocess.run(["git", "init", "-q", "--bare", work], env=env, check=True)

        def git(*args: str, stdin: bytes | None = None) -> str:
            return (
                subprocess.check_output(
                    ["git", "-C", work, *args], input=stdin, env=env
                )
                .decode()
                .strip()
            )

        # Check the exact buffer stored by Git; never stage a working directory.
        index = []
        for name in names:
            content = (site / name).read_bytes()
            if hashlib.sha256(content).hexdigest() != hashes[name]:
                raise ValueError(f"artifact changed before publication: {name}")
            blob = git("hash-object", "-w", "--stdin", stdin=content)
            index.append(f"100644 {blob}\t{name}\n")
        git("read-tree", "--empty")
        git("update-index", "--index-info", stdin="".join(index).encode())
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
        with urlopen(f"{base.rstrip('/')}/{quote(path)}?sha={sha}", timeout=15) as response:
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
    try:
        check_names({*hashes, "release.json"})
    except ValueError as error:
        raise ValueError(f"hosted file inventory differs from public allowlist: {error}") from None
    # Readers follow directory links such as chapter-01/, which Pages serves as index.html.
    routes = {name.removesuffix("index.html"): name for name in hashes if name.endswith("index.html")}

    def check_file(route: str) -> None:
        if hashlib.sha256(get(route)).hexdigest() != hashes[routes.get(route, route)]:
            raise ValueError(f"hosted file differs from manifest: {route or '/'}")

    # Branch Pages may process files. Check the directory routes and the actual public bytes.
    with ThreadPoolExecutor(max_workers=8) as pool:
        list(pool.map(check_file, sorted({*routes, *hashes})))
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
            env=separate_git_environment(),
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
