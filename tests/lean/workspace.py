"""Copy release inputs into an isolated workspace for destructive mutation tests."""
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def copy_workspace(destination):
    for folder in ("pilot", "book", "tools", "tests/fixtures"):
        shutil.copytree(ROOT / folder, destination / folder,
                        ignore=shutil.ignore_patterns(".lake", "__pycache__", "My*.lean"))
    return destination / "pilot"
