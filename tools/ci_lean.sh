#!/bin/sh
# Lean for the "Textbook verification" job, with every download retried on network
# failures (tools/retry_network.sh). book.yml and reader-feedback-followup.yml restore
# ~/.elan and verso/.lake from the Actions cache first, so a warm run downloads nothing.
#
#   sh tools/ci_lean.sh toolchain   elan (unless restored) and the pinned toolchains
#   sh tools/ci_lean.sh verso-deps  the Lake packages of verso/lake-manifest.json
#
# CI_LEAN_ROOT names the checkout to set up when this script and retry_network.sh run
# from elsewhere: reader-feedback-followup.yml takes them from its own revision, so a
# pull request opened before they existed is still verified.
set -eu
helpers=$(cd "$(dirname "$0")" && pwd)
cd "${CI_LEAN_ROOT:-$helpers/..}"
retry() { sh "$helpers/retry_network.sh" "$@"; }
elan_home=${ELAN_HOME:-$HOME/.elan}

case "${1:-}" in
toolchain)
    if [ ! -x "$elan_home/bin/elan" ]; then
        # What elan-init.sh and lean-action fetch, with the download retried.
        work=$(mktemp -d)
        trap 'rm -rf "$work"' EXIT
        retry curl -sSfL --connect-timeout 30 -o "$work/elan.tar.gz" \
            https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz
        tar -xzf "$work/elan.tar.gz" -C "$work"
        "$work/elan-init" -y --no-modify-path --default-toolchain none
    fi
    export PATH="$elan_home/bin:$PATH"
    [ -z "${GITHUB_PATH:-}" ] || echo "$elan_home/bin" >> "$GITHUB_PATH"
    for toolchain in $(awk '{ print }' verso/lean-toolchain pilot/lean-toolchain | sort -u); do
        retry elan toolchain install "$toolchain"
    done
    elan toolchain list
    ;;
verso-deps)
    export PATH="$elan_home/bin:$PATH"
    # Before a retry (run in verso/), drop each package that is not checked out at its manifest
    # revision, so a clone cut off midway is fetched again from scratch.
    RETRY_CLEANUP='python3 -I - <<"EOF"
import json, shutil, subprocess
from pathlib import Path
root = Path(".lake/packages")
for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    if package.get("type", "git") != "git":
        continue
    path = root / package["name"]
    head = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    if path.exists() and head != package["rev"]:
        print("retry_network: removing the incomplete package", path)
        shutil.rmtree(path)
EOF'
    export RETRY_CLEANUP
    # Loading the workspace materializes every package at its manifest revision and
    # builds nothing; the Verso build in tools/verify.sh then needs no network.
    (cd verso && retry lake env true)
    ;;
*)
    echo "usage: sh tools/ci_lean.sh toolchain|verso-deps" >&2
    exit 2
    ;;
esac
