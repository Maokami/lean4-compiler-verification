"""Unit tests for verso/print_book.py publication groups, link rewriting, and PDF smoke rendering."""
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))
import print_book  # noqa: E402


class PrintBookUnitTest(unittest.TestCase):
    def test_publication_groups_cover_all_volumes_and_editions(self):
        en_full = print_book.publication_groups("full", False)
        ko_full = print_book.publication_groups("full", True)
        self.assertEqual(len(en_full), 5)  # Getting Started, Part 1, Part 2, Part 3, Reference materials
        self.assertEqual(len(ko_full), 5)
        en_keys = [src.key for _, srcs in en_full for src in srcs]
        self.assertEqual(
            en_keys,
            [
                "preface", "chapter-00",
                "part-1", "chapter-01", "chapter-02", "chapter-03", "chapter-04", "chapter-05",
                "part-2", "chapter-06", "chapter-07",
                "part-3", "chapter-08", "chapter-09", "chapter-10",
                "glossary",
            ],
        )

        p2 = print_book.publication_groups("part2", False)
        self.assertEqual(len(p2), 1)
        self.assertEqual([s.key for s in p2[0][1]], ["part-2", "chapter-06", "chapter-07"])

        smoke = print_book.publication_groups("full", True, smoke=6)
        self.assertEqual(len(smoke), 1)
        self.assertEqual([s.key for s in smoke[0][1]], ["chapter-06"])
        self.assertEqual(smoke[0][1][0].fallback_path, "/chapter-06/index.html")

    def test_print_link_resolves_local_and_external_links(self):
        src = print_book.Source("/chapter-01/index.html", "chapter-01", "Chapter 1")
        art = print_book.Article(
            source=src,
            title="Matrix Expressions",
            markup="<article></article>",
            ids={"ch01": "print-chapter-01-id-0", "matrices-and-shapes": "print-chapter-01-id-2"},
            links=[],
            sections=[],
            styles=[],
        )
        articles = {"/chapter-01/index.html": art}
        base = "http://127.0.0.1:8123"
        self.assertEqual(
            print_book.print_link("http://127.0.0.1:8123/chapter-01/index.html#matrices-and-shapes", base, articles),
            "#print-chapter-01-id-2",
        )
        self.assertEqual(
            print_book.print_link("http://127.0.0.1:8123/chapter-02/index.html#ch02", base, articles),
            "https://maokami.github.io/lean4-compiler-verification/chapter-02/index.html#ch02",
        )


if __name__ == "__main__":
    unittest.main()
