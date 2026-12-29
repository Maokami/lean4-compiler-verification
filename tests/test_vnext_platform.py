"""Unit tests for vNext platform features: v2 SVG diagrams, licenses, term popovers, and review cards."""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))
import check_licenses  # noqa: E402
import review_index  # noqa: E402
import term_popovers  # noqa: E402

BUILT = os.environ.get("TOYJAX_TEST_SITE")


class LicenseAndGlossaryTest(unittest.TestCase):
    def test_bundled_fonts_and_third_party_notices_pass(self):
        self.assertEqual(check_licenses.main([]), 0)

    def test_glossary_index_covers_all_terms_with_bilingual_meanings(self):
        idx = term_popovers.glossary_index()
        self.assertEqual(idx["schema_version"], 1)
        terms = idx["terms"]
        self.assertGreaterEqual(len(terms), 55)
        for slug, row in terms.items():
            self.assertTrue(row["en"], slug)
            self.assertTrue(row["ko"], slug)
            self.assertTrue(row["meaning_en"], slug)
            self.assertTrue(row["meaning_ko"], slug)
            self.assertTrue(row["glossary_href"].endswith(f"#term-{slug}"), slug)
            self.assertEqual(row["glossary_href_ko"], f"ko/glossary/index.html#term-{slug}")


class ReviewIndexTest(unittest.TestCase):
    def test_public_open_note_renders_4_state_card_without_leaking_private_issue_url(self):
        with tempfile.TemporaryDirectory() as tmp:
            notes_path = Path(tmp) / "open-notes.json"
            notes_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "notes": [
                            {
                                "number": 12,
                                "url": "https://github.com/Maokami/lean4-compiler-verification/issues/12",
                                "chapter": 5,
                                "edition": "ko",
                                "anchor": "ch05",
                                "contributor": "김독자",
                                "title": "opt_normal 귀납가정 질문",
                                "excerpt": "왜 보조정리를 둘로 나누나요?",
                                "created_at": "2026-12-29T12:00:00Z",
                            }
                        ],
                    },
                    ensure_ascii=False,
                ),
                encoding="utf-8",
            )
            page = (
                '<!doctype html><html lang="ko"><head><base href="../../"></head>'
                '<body><main><section><h1 id="ch05">5. 최적화기</h1><p id="ch05-p-1" data-passage>본문.</p></section>'
                '<aside class="reader-feedback study"><div id="chapter-discussion"><!-- approved-reader-questions --></div>'
                '</aside></main></body></html>'
            )
            rendered_public = review_index.chapter_open_notes(
                page, 5, ko=True, notes_path=notes_path, public=True
            )
            self.assertIn('class="reader-notes"', rendered_public)
            self.assertIn("검토 중", rendered_public)
            self.assertIn("김독자", rendered_public)
            self.assertNotIn("lean4-compiler-verification/issues", rendered_public)

            rendered_private = review_index.chapter_open_notes(
                page, 5, ko=True, notes_path=notes_path, public=False
            )
            self.assertIn("lean4-compiler-verification/issues/12", rendered_private)


@unittest.skipUnless(BUILT, "set TOYJAX_TEST_SITE to a public build")
class BuiltVNextPlatformTest(unittest.TestCase):
    def test_built_site_has_v2_diagrams_indexes_and_bilingual_routes(self):
        site = Path(BUILT)
        self.assertEqual(check_licenses.main([str(site)]), 0)
        for index_name in ("glossary-index.json", "command-index.json", "xref-index.json"):
            path = site / "static" / index_name
            self.assertTrue(path.is_file(), index_name)
            data = json.loads(path.read_text(encoding="utf-8"))
            self.assertTrue(data, index_name)

        for part in ("part-1", "part-2", "part-3"):
            self.assertTrue((site / part / "index.html").is_file(), part)
            self.assertTrue((site / "ko" / part / "index.html").is_file(), f"ko/{part}")

        self.assertTrue((site / "contributions/index.html").is_file())
        self.assertTrue((site / "ko/contributions/index.html").is_file())

        # Interactive radio trace steppers in chapters 6, 7, and 10.
        for ch, fig_id in ((6, "fig-ch06-stack-trace"), (7, "fig-ch07-compile-contract"), (10, "fig-ch10-simulation-pipeline")):
            en_text = (site / f"chapter-{ch:02}/index.html").read_text(encoding="utf-8")
            self.assertIn(f'id="{fig_id}"', en_text)
            self.assertIn('class="diagram-trace"', en_text)


if __name__ == "__main__":
    unittest.main()
