"""Copy the learner project, and optionally the Verso book, for destructive tests."""
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
IGNORE = shutil.ignore_patterns("__pycache__", "My*.lean", "site")


def copy_workspace(destination, verso=False):
    """Return the copied pilot/ directory. Both copies keep their warm Lake builds.

    The Verso copy links .lake/packages to the checkout: the dependencies are
    built once and never change. It copies .lake/build so that rebuilding a
    mutated chapter cannot touch the checkout's outputs.
    """
    destination = Path(destination)
    shutil.copytree(ROOT / "pilot", destination / "pilot", ignore=IGNORE, symlinks=True)
    shutil.copytree(ROOT / "tests/fixtures", destination / "tests/fixtures")
    if verso:
        (destination / "tools").mkdir()
        shutil.copyfile(ROOT / "tools/practice-files.txt", destination / "tools/practice-files.txt")
        # verso/book_lean.py reads the chapter numbers (chapter_zero) from the book settings.
        (destination / ".github").mkdir()
        shutil.copyfile(ROOT / ".github/book.json", destination / ".github/book.json")
        for name in ("LICENSE", "LICENSE-CC-BY-4.0.txt"):
            shutil.copyfile(ROOT / name, destination / name)
        if (ROOT / "feedback").is_dir():
            shutil.copytree(ROOT / "feedback", destination / "feedback", ignore=IGNORE)
        shutil.copytree(ROOT / "verso", destination / "verso",
                        ignore=shutil.ignore_patterns(".lake", "__pycache__", "site"))
        lake = ROOT / "verso/.lake"
        if not (lake / "packages").is_dir():
            raise FileNotFoundError("build the book once with (cd verso && lake build) before copying it")
        (destination / "verso/.lake").mkdir()
        (destination / "verso/.lake/packages").symlink_to(lake / "packages", target_is_directory=True)
        for folder in ("build", "config"):
            if (lake / folder).is_dir():
                shutil.copytree(lake / folder, destination / "verso/.lake" / folder, symlinks=True)
    return destination / "pilot"
