"""Build the two public Pages files from this checkout."""

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path


def build(out):
    root = Path(__file__).resolve().parents[1]
    source = root / "book/index.html"
    if source.parent.is_symlink() or source.is_symlink() or not source.is_file():
        raise ValueError("expected regular book/index.html")
    html = source.read_bytes()
    if not html.decode("utf-8").strip():
        raise ValueError("empty manuscript")
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", "HEAD^{commit}"], cwd=root, text=True
    ).strip()
    if not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("invalid HEAD")
    if out.exists() or out.is_symlink():
        raise ValueError("output already exists")
    with tempfile.TemporaryDirectory(dir=out.parent) as work:
        stage = Path(work) / "site"
        stage.mkdir()
        (stage / "index.html").write_bytes(html)
        (stage / "release.json").write_text(
            json.dumps({"source_commit": commit}) + "\n"
        )
        stage.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    try:
        build(parser.parse_args().out)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"{error}\n")
