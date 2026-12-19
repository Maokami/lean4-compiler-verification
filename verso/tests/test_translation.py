"""Unit tests for the Korean translation checks in translation.py."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import translation  # noqa: E402

ENGLISH = '''import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Ch01

open Verso.Genre Manual

#doc (Manual) "Values and proofs" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

Run a file with Lean 4.36.0. The term `rfl` proves `n + 0 = n` for a number `n`.

* Read the goal after `⊢`.
* Compare a shape with [its definition](chapter-01/index.html#ch01-s2).

```lean (name := first)
#eval (2 + 3 : Nat)
```

```leanOutput first
5
```

```
cd pilot
lake build
```

## C02-PROBE · Find a counterexample
%%%
tag := "C02-PROBE"
%%%

In PowerShell, use `Copy-Item source destination`. [Solution](chapter-02/index.html#sol-C02-PROBE)

:::disclosure
Hint 1 · Start small

Which input has the wrong shape?
:::

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%
'''

KOREAN = '''import VersoManual
import ToyJaxBook.Disclosure
import ToyJaxBook.Translations.Ch01

open Verso.Genre Manual

#doc (Manual) "값과 증명" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

Lean 4.36.0으로 파일을 실행한다. 항 `rfl`은 수 `n`에 대해 `n + 0 = n`을 증명한다.

* `⊢` 뒤의 목표를 읽는다.
* 모양을 [정의](chapter-01/index.html#ch01-s2)와 비교한다.

```lean (name := first)
#eval (2 + 3 : Nat)
```

```leanOutput first
5
```

```
cd pilot
lake build
```

## C02-PROBE · 반례 찾기
%%%
tag := "C02-PROBE"
%%%

PowerShell에서는 `Copy-Item 원본 사본`을 쓴다. [풀이](chapter-02/index.html#sol-C02-PROBE)

:::disclosure
힌트 1 · 작은 입력부터

어느 입력의 모양이 틀렸을까?
:::

## C02-PROBE
%%%
tag := "sol-C02-PROBE"
%%%
'''


class CheckPairTest(unittest.TestCase):
    def assertRejected(self, korean, message):
        with self.assertRaisesRegex(ValueError, message):
            translation.check_pair(ENGLISH, korean)

    def test_aligned_translation_passes(self):
        translation.check_pair(ENGLISH, KOREAN)

    def test_changed_lean_fence_fails(self):
        self.assertRejected(KOREAN.replace('#eval (2 + 3 : Nat)', '#eval (3 + 2 : Nat)'), 'changed formula, code')

    def test_changed_lean_output_fails(self):
        self.assertRejected(KOREAN.replace('```leanOutput first\n5\n```', '```leanOutput first\n6\n```'),
                            'changed formula, code')

    def test_changed_shell_fence_fails(self):
        self.assertRejected(KOREAN.replace('lake build\n```', 'lake build Chapter02\n```'), 'changed formula, code')

    def test_changed_link_target_fails(self):
        self.assertRejected(KOREAN.replace('index.html#ch01-s2)', 'index.html#ch01-s3)'), 'link destination')

    def test_dropped_inline_code_fails(self):
        self.assertRejected(KOREAN.replace('`n + 0 = n`을', 'n + 0 = n을'), 'changed formula, code')

    def test_new_inline_code_fails(self):
        self.assertRejected(KOREAN.replace('수 `n`에', '수 `m`에'), 'changed formula, code')

    def test_translated_command_template_is_allowed_only_as_listed(self):
        self.assertRejected(KOREAN.replace('`Copy-Item 원본 사본`', '`Copy-Item 원본`'), 'changed formula, code')

    def test_missing_korean_prose_fails(self):
        self.assertRejected(KOREAN.replace('어느 입력의 모양이 틀렸을까?', 'Which input has the wrong shape?'),
                            'missing Korean prose')

    def test_exercise_heading_needs_no_korean(self):
        # `## C02-PROBE` is the same in both editions.
        translation.check_pair(ENGLISH, KOREAN)

    def test_unit_count_mismatch_fails(self):
        self.assertRejected(KOREAN.replace('* `⊢` 뒤의 목표를 읽는다.\n', ''), 'Different number of manuscript units')

    def test_english_chapter_import_fails(self):
        self.assertRejected(KOREAN.replace('import ToyJaxBook.Translations.Ch01', 'import ToyJaxBook.Ch01'),
                            'must import Korean chapter modules')

    def test_import_of_another_chapter_fails(self):
        self.assertRejected(KOREAN.replace('import ToyJaxBook.Translations.Ch01', 'import ToyJaxBook.Translations.Ch03'),
                            'changed Verso structure')

    def test_changed_open_line_fails(self):
        self.assertRejected(KOREAN.replace('open Verso.Genre Manual', 'open Verso.Genre'), 'changed Verso structure')

    def test_changed_tag_fails(self):
        self.assertRejected(KOREAN.replace('tag := "C02-PROBE"', 'tag := "C02-TRACE"'), 'changed Verso structure')

    def test_changed_list_structure_fails(self):
        self.assertRejected(KOREAN.replace('* 모양을', '모양을'), 'heading or list structure')

    def test_changed_version_number_fails(self):
        self.assertRejected(KOREAN.replace('Lean 4.36.0으로', 'Lean 4.35.0으로'), 'version or section number')

    def test_changed_exercise_id_fails(self):
        self.assertRejected(KOREAN.replace('## C02-PROBE · 반례 찾기', '## C02-TRACE · 반례 찾기'), 'exercise ID')

    def test_forbidden_glossary_variant_fails(self):
        forbidden = translation.terms()['expression tree']['forbidden'][0]
        self.assertRejected(KOREAN.replace('어느 입력의', f'어느 {forbidden}의'), 'glossary forbids')

    def test_exercise_id_word_does_not_trigger_glossary_term(self):
        # C08-ERROR contains the word "error" (required term: 오류), but an exercise ID is not prose.
        en = ENGLISH.replace('C02-PROBE', 'C08-ERROR')
        ko = KOREAN.replace('C02-PROBE', 'C08-ERROR')
        self.assertNotIn('오류', ko)
        translation.check_pair(en, ko)


class GlossaryTest(unittest.TestCase):
    def test_glossary_parses_with_policy(self):
        records = translation.terms()
        self.assertGreaterEqual(len(records), 20)
        for name, entry in records.items():
            self.assertTrue(entry['ko'] and entry['meaning'] and entry['first_use'], name)
            self.assertNotIn(entry['ko'], entry['forbidden'], name)

    def test_terminology_stamp_follows_relevant_terms(self):
        _, with_term = translation.stamps('An expression tree.')
        _, without = translation.stamps('Nothing relevant here.')
        self.assertNotEqual(with_term, without)
        self.assertEqual(translation.stamps('An expression tree.'), translation.stamps('An expression tree.'))

    def test_header_matches_fingerprint_pattern(self):
        self.assertTrue(translation.HEADER.match(translation.header(ENGLISH)))

    def test_home_stamp_covers_the_preface_only(self):
        root = '#doc (Manual) "Book" =>\n\nPreface.\n\n{include 1 A}\n\nMore.'
        self.assertEqual(translation.preface(root), '#doc (Manual) "Book" =>\n\nPreface.')


class CurrentChapterTest(unittest.TestCase):
    def test_chapter_list_matches_the_book_settings(self):
        # book_lean.py and translation.py run alone, so each keeps the literal of book.json's chapters.
        import json
        import book_lean
        from polish import chapter_numbers
        book = json.loads((Path(translation.ROOT).parent / '.github/book.json').read_text())
        self.assertEqual(list(translation.CHAPTERS), list(chapter_numbers(book)))
        self.assertEqual(list(book_lean.CHAPTERS), list(chapter_numbers(book)))

    def test_missing_korean_preface_waits(self):
        # Like a chapter without a translation: the default run reports it and passes.
        from contextlib import redirect_stdout
        from io import StringIO
        from unittest import mock
        english = translation.preface_paths()[0]
        missing = Path(translation.KOREAN) / 'NoSuchPreface.lean'
        out = StringIO()
        with mock.patch.object(translation, 'preface_paths', return_value=(english, missing)), \
                mock.patch.object(sys, 'argv', ['translation.py']), redirect_stdout(out):
            translation.main()
        self.assertIn('Korean preface (missing, waiting)', out.getvalue())

    def test_current_translations_pass(self):
        for n in translation.CHAPTERS:
            if translation.state(n) == 'current':
                translation.verify(n)

    def chapter_one(self):
        english, korean = translation.chapter_paths(1)
        return english.read_text(), translation.HEADER.sub('', korean.read_text(), count=1)

    def test_changed_coordinate_fails(self):
        english, korean = self.chapter_one()
        cell = '  * (0,1)\n  * $`A[1,0]`'
        self.assertIn(cell, korean)
        with self.assertRaisesRegex(ValueError, 'coordinate, shape or matrix'):
            translation.check_pair(english, korean.replace(cell, '  * (0,2)\n  * $`A[1,0]`', 1))

    def test_changed_row_index_fails(self):
        english, korean = self.chapter_one()
        self.assertIn('원소가 1과 2로 다르다', korean)
        with self.assertRaisesRegex(ValueError, 'number 2 missing'):
            translation.check_pair(english, korean.replace('원소가 1과 2로 다르다', '원소가 1과 3으로 다르다'))

    def test_changed_matrix_row_fails(self):
        english, korean = self.chapter_one()
        row = r'\[−2, 1\], \[−1, 2\], \[0, 3\]이다'
        self.assertIn(row, korean)
        with self.assertRaisesRegex(ValueError, 'coordinate, shape or matrix'):
            translation.check_pair(english, korean.replace(row, r'\[−2, 1\], \[1, 2\], \[0, 3\]이다', 1))

if __name__ == '__main__':
    unittest.main()
