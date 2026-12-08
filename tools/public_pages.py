"""Check the reader edition before and after GitHub Pages serves it.

    check DIR DIGEST     re-verify a downloaded build and its release.json digest
    smoke SHA DIGEST     check that Pages serves exactly that release
    audit                check that Pages serves the current checkout's release

book.yml uploads the checked directory with actions/upload-pages-artifact and
deploys it with actions/deploy-pages to this repository's Pages site.
"""

import argparse
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote
from urllib.request import Request, urlopen

from release_site import check_names, source_commit, verify

REPOSITORY = "Maokami/lean4-compiler-verification"
OWNER, PROJECT = REPOSITORY.split("/")
SITE_URL = f"https://{OWNER.lower()}.github.io/{PROJECT}/"


def check(site: Path, expected_digest: str) -> None:
    """The downloaded artifact is the verified build: same inventory, hashes and manifest."""
    verify(site)
    if hashlib.sha256((site / "release.json").read_bytes()).hexdigest() != expected_digest:
        raise ValueError("downloaded manifest digest differs from verified build")
    print(f"Checked {site} against manifest {expected_digest}")


def smoke(base: str, sha: str, expected_digest: str) -> None:
    def get(path: str) -> bytes:
        request = Request(f"{base.rstrip('/')}/{quote(path)}?sha={sha}", headers={"Cache-Control": "no-cache"})
        with urlopen(request, timeout=15) as response:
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

    # Check the directory routes and the bytes that Pages actually serves.
    with ThreadPoolExecutor(max_workers=8) as pool:
        list(pool.map(check_file, sorted({*routes, *hashes})))
    print(f"Verified {sha} at {base}")


def audit(base: str) -> None:
    """Pages serves the release built from this checkout (main in pages-audit.yml)."""
    sha = source_commit()
    request = Request(f"{base.rstrip('/')}/release.json?audit={sha}", headers={"Cache-Control": "no-cache"})
    with urlopen(request, timeout=15) as response:
        raw = response.read()
    smoke(base, sha, hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("audit")
    local = commands.add_parser("check")
    local.add_argument("directory", type=Path)
    local.add_argument("manifest_digest")
    hosted = commands.add_parser("smoke")
    hosted.add_argument("source_commit")
    hosted.add_argument("manifest_digest")
    args = parser.parse_args()
    if args.mode == "check":
        check(args.directory, args.manifest_digest)
    elif args.mode == "audit":
        audit(SITE_URL)
    else:
        smoke(SITE_URL, args.source_commit, args.manifest_digest)
