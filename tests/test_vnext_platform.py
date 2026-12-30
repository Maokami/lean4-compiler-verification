"""Unit tests for vNext platform features: v2 SVG diagrams, licenses, term popovers, and review cards."""
import json
import os
from pathlib import Path
import subprocess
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


class LegacyComposerMigrationTest(unittest.TestCase):
    def test_legacy_toyjax_feedback_draft_and_attempt_migrate_to_composer_storage(self):
        script = r"""
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');

function makeStorage(seed = {}) {
  const store = Object.assign(Object.create(null), seed);
  return new Proxy(store, {
    get(target, prop) {
      if (prop === 'getItem') return (k) => (Object.prototype.hasOwnProperty.call(target, k) ? target[k] : null);
      if (prop === 'setItem') return (k, v) => { target[String(k)] = String(v); };
      if (prop === 'removeItem') return (k) => { delete target[k]; };
      return target[prop];
    },
  });
}

function makeEl(tag, extra = {}) {
  const children = [];
  const attrs = Object.create(null);
  const el = {
    tagName: tag.toUpperCase(),
    dataset: {},
    style: {},
    classList: { toggle() {}, add() {}, remove() {} },
    children,
    hidden: false,
    disabled: false,
    checked: false,
    open: false,
    value: '',
    textContent: '',
    selectionStart: 0,
    selectionEnd: 0,
    isConnected: true,
    setAttribute(k, v) { attrs[k] = String(v); },
    getAttribute(k) { return attrs[k] ?? null; },
    hasAttribute(k) { return Object.prototype.hasOwnProperty.call(attrs, k); },
    addEventListener() {},
    append(...nodes) { children.push(...nodes); },
    after() {},
    remove() {},
    replaceChildren(...nodes) { children.length = 0; children.push(...nodes); },
    focus() {},
    setCustomValidity() {},
    contains(other) { return other === el; },
    closest(sel) { return sel === 'main' ? mainEl : null; },
    matches() { return false; },
    showModal() { el.open = true; },
    close() { el.open = false; },
    querySelector(sel) { return el._q ? el._q(sel) : makeEl('div'); },
    querySelectorAll() { return []; },
  };
  return Object.assign(el, extra);
}

const heading = makeEl('h1', { id: 'ch07', textContent: '7. Correctness of Code Generation' });
const actionsBar = makeEl('div');
const studyPanel = makeEl('aside', {
  dataset: {
    chapter: '07',
    revision: 'deadbeef',
    destination: 'copy',
    intakeEndpoint: 'https://pl-reader-intake.example.workers.dev/submit',
    intakeSitekey: 'sitekey-test',
  },
  _q(sel) {
    if (sel === '.study-actions') return actionsBar;
    return null;
  },
});
const mainEl = makeEl('main', {
  querySelectorAll() { return [heading]; },
});

let draftListEl = null;
let dialogEl = null;
const namedInputs = {
  subject: makeEl('input'),
  section: Object.assign(makeEl('select'), {
    options: [],
    selectedIndex: 0,
    add(opt) { this.options.push(opt); if (!this.value) this.value = opt.value; },
  }),
  message: makeEl('textarea'),
  credit: makeEl('input'),
  consent: makeEl('input'),
  draft: makeEl('textarea'),
};
const submitBtn = makeEl('button');
const statusEl = makeEl('p');
const guardEl = makeEl('div', { hidden: true });
const receiptEl = makeEl('section', { hidden: true });
const footerEl = makeEl('footer', {
  _q(sel) {
    if (sel === '.composer-close-guard') return guardEl;
    return makeEl('div');
  },
});
const formEl = makeEl('form', {
  elements: { namedItem(name) { return namedInputs[name]; } },
  _q(sel) {
    if (sel === '[type=submit]') return submitBtn;
    if (sel === 'footer') return footerEl;
    if (sel === '.composer-receipt') return receiptEl;
    return makeEl('div');
  },
});

const legacyAttempt = {
  id: '22222222-3333-4444-8555-666666666666',
  book: 'lean4-compiler-verification',
  mode: 'correction',
  edition: 'ko',
  chapter: '07',
  revision: 'deadbeef',
  anchor: 'ch07',
  quote: '정리 7.2는 거꾸로도 읽힌다.',
  title: '시뮬레이션 보충 제안',
  text: 'GlitchRun 두 갈래 예시 확인',
  consent: true,
};

const sessionStorage = makeStorage({
  'toyjax-feedback:ko07:question:chapter': JSON.stringify({
    subject: '후속 코드 일반화 질문',
    message: '왜 s와 k를 함께 일반화하나요?',
    section: 'ch07',
    quote: '',
    passage: '',
  }),
  'toyjax-feedback:ko07:correction:chapter': JSON.stringify({
    subject: '시뮬레이션 보충 제안',
    message: 'GlitchRun 두 갈래 예시 확인',
    section: 'ch07',
    quote: '정리 7.2는 거꾸로도 읽힌다.',
    passage: '',
    attempt: legacyAttempt,
  }),
  'toyjax-feedback:ko07:question:empty': JSON.stringify({
    subject: '',
    message: '',
    section: 'ch07',
    quote: '',
    passage: '',
  }),
});
const localStorage = makeStorage();

const document = {
  documentElement: {
    lang: 'ko',
    dataset: { bookId: 'lean4-compiler-verification' },
    hasAttribute() { return false; },
  },
  activeElement: null,
  body: makeEl('body'),
  head: makeEl('head'),
  querySelector(sel) { return sel === '.study' ? studyPanel : null; },
  getElementById() { return null; },
  dispatchEvent() {},
  createElement(tag) {
    if (tag === 'dialog') {
      dialogEl = makeEl('dialog', {
        _q(sel) {
          if (sel === 'form') return formEl;
          if (sel === '.intake-status') return statusEl;
          return makeEl('div');
        },
      });
      return dialogEl;
    }
    const el = makeEl(tag);
    if (tag === 'div') {
      Object.defineProperty(el, 'className', {
        set(v) {
          this._cls = v;
          if (v === 'reader-draft-resume') draftListEl = el;
        },
        get() { return this._cls || ''; },
      });
    }
    return el;
  },
};

const window = {
  document,
  localStorage,
  sessionStorage,
  navigator: { onLine: true },
  addEventListener() {},
  Option: function Option(text, value) { this.text = text; this.value = value || ''; },
  Element: function Element() {},
  HTMLElement: function HTMLElement() {},
  URL,
  CustomEvent: function CustomEvent(type, init) { this.type = type; this.detail = init?.detail; },
};

const ctx = vm.createContext({
  window,
  document,
  localStorage,
  sessionStorage,
  navigator: window.navigator,
  Option: window.Option,
  Element: window.Element,
  HTMLElement: window.HTMLElement,
  URL,
  CustomEvent: window.CustomEvent,
  studyMath: { typeset() {}, render() { return []; } },
  crypto: { randomUUID: () => '99999999-9999-4999-8999-999999999999' },
  AbortSignal,
});

vm.runInContext(fs.readFileSync('verso/static/composer.js', 'utf8'), ctx);

// All three legacy keys (question, correction+attempt, and empty) were removed from sessionStorage.
assert.deepEqual(Object.keys(sessionStorage), []);

const qRaw = localStorage.getItem('lean4-compiler-verification-reader:composer:ko/07:question:chapter');
const cRaw = localStorage.getItem('lean4-compiler-verification-reader:composer:ko/07:correction:chapter');
const eRaw = localStorage.getItem('lean4-compiler-verification-reader:composer:ko/07:question:empty');
assert.ok(qRaw, 'migrated question draft exists');
assert.ok(cRaw, 'migrated correction draft exists');
assert.equal(eRaw, null, 'empty legacy draft is discarded cleanly');

const qDraft = JSON.parse(qRaw);
assert.equal(qDraft.subject, '후속 코드 일반화 질문');
assert.equal(qDraft.text, '왜 s와 k를 함께 일반화하나요?');

const cDraft = JSON.parse(cRaw);
assert.equal(cDraft.subject, '시뮬레이션 보충 제안');
assert.equal(cDraft.text, 'GlitchRun 두 갈래 예시 확인');
assert.deepEqual(cDraft.attempt, legacyAttempt);
assert.ok(draftListEl && draftListEl.children.length === 2, 'two resume buttons rendered');

// Clicking the migrated attempt resume button restores pending attempt state with consent checked and retry label.
draftListEl.children[1].onclick();
assert.equal(namedInputs.subject.value, '시뮬레이션 보충 제안');
assert.equal(namedInputs.message.value, 'GlitchRun 두 갈래 예시 확인');
assert.equal(namedInputs.consent.checked, true);
assert.equal(submitBtn.textContent, '이 접수 다시 확인');
"""
        proc = subprocess.run(
            ["node", "-e", script],
            cwd=ROOT,
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)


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
