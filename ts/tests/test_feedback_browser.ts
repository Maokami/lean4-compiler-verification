// Unified vNext feedback composer (verso/static/composer.js) in Chrome for the three delivery modes:
// the public copy-only draft, the private GitHub issue form, and the reader intake Worker,
// plus math helper chips, 3-choice unsent close guard, idempotent retry, and instant local receipts.
// Usage: NODE_PATH=<dir with playwright> node tests/test_feedback_browser.cjs SITE
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { after, before, test, type TestContext } from 'node:test';
import type { PlaywrightBrowser, PlaywrightPage, PlaywrightRoute } from 'playwright';
import { guardedContext, launchBrowser, serve } from './browser.ts';

const site = resolve(process.argv[2] || 'site');
const CURRENT_KO: string[] = (
  JSON.parse(
    execFileSync('python3', [join(__dirname, 'site_states.py'), site], { encoding: 'utf8' }),
  ) as number[]
).map((n) => `ko/chapter-${String(n).padStart(2, '0')}/index.html`);

assert.ok(existsSync(join(site, 'release.json')), `not a built site: ${site}`);
const commit: string = JSON.parse(readFileSync(join(site, 'release.json'), 'utf8')).source_commit;
const SITE_URL = 'https://maokami.github.io/lean4-compiler-verification/';
const ISSUE_FORM =
  'https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md';
const ENDPOINT = 'https://pl-reader-intake.example.workers.dev/submit';
const SITEKEY = 'test-sitekey-0123';
const TURNSTILE = 'https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit';

const work = mkdtempSync(join(tmpdir(), 'toyjax-feedback-'));
after(() => rmSync(work, { recursive: true, force: true }));

function variant(name: string, ...args: string[]): string {
  const out = join(work, name);
  execFileSync('python3', [join(__dirname, 'feedback_variant.py'), site, out, ...args], {
    stdio: 'inherit',
  });
  return out;
}

const sites = {
  public: variant('public', 'copy'),
  private: variant('private', 'issue'),
  intake: variant('intake', 'copy', ENDPOINT, SITEKEY),
} as const;

let browser: PlaywrightBrowser;
before(async () => {
  browser = await launchBrowser();
});
after(async () => {
  await browser?.close();
});

async function openChapter(
  t: TestContext,
  which: keyof typeof sites,
  chapter: string,
  options: Parameters<PlaywrightBrowser['newContext']>[0] = {},
  external?: (route: PlaywrightRoute) => Promise<void> | void,
) {
  const base = await serve(sites[which], t);
  const guard = await guardedContext(
    browser,
    base,
    { permissions: ['clipboard-read', 'clipboard-write'], ...options },
    external,
  );
  t.after(() => guard.context.close());
  const page = await guard.context.newPage();
  await page.goto(new URL(chapter, base).href);
  return { page, base, ...guard };
}

async function compose(
  page: PlaywrightPage,
  subjectText: string,
  messageText: string,
  kind: 'correction' | 'question' = 'correction',
) {
  const panel = page.locator('aside.reader-feedback');
  assert.equal(await panel.locator('.feedback-script-off').count(), 0, 'script fallback is removed');
  await panel.locator(`[data-compose="${kind}"]`).click();
  const dialog = page.locator('dialog.reader-composer');
  await dialog.waitFor();
  const submit = dialog.locator('button[type="submit"].primary');
  assert.equal(await submit.isDisabled(), true, 'an empty draft cannot be sent');
  await dialog.locator('input[name="subject"]').fill(subjectText);
  await dialog.locator('textarea[name="message"]').fill(messageText);
  return {
    dialog,
    submit,
    draft: () => dialog.locator('textarea[name="draft"]').inputValue(),
  };
}

for (const [chapter, label, copied] of [
  ['chapter-01/index.html', 'Copy draft', 'Draft copied.'],
  ...CURRENT_KO.slice(-1).map((name): [string, string, string] => [
    name,
    '초안 복사',
    '초안을 복사했습니다.',
  ]),
] as const) {
  test(`public ${chapter}: the draft stays on the device`, async (t) => {
    const { page, outside, errors } = await openChapter(t, 'public', chapter);
    const message = '    #check Nat  \n\n전치 & shapes';
    const { dialog, submit, draft } = await compose(page, 'Clarify the shape', message);
    assert.equal(await submit.innerText(), label);
    await submit.click();
    await dialog.locator('.status').filter({ hasText: copied }).waitFor();
    const body = await draft();
    assert.equal(await page.evaluate(() => navigator.clipboard.readText()), body);
    const match = chapter.match(/chapter-(\d\d)/);
    assert.ok(match);
    const n = match[1];
    assert.ok(body.startsWith('## 본문 위치\n'), body);
    assert.match(body, new RegExp(`^Chapter ${n} · .+ \\((en|ko)\\)$`, 'm'));
    assert.ok(body.includes(`${SITE_URL}${chapter}#ch${n}`), body);
    assert.ok(body.includes('    #check Nat  \n\n전치 & shapes'), 'the message keeps indentation');
    assert.ok(
      body.endsWith(
        `book-source-commit: ${commit}\nEdition: ${chapter.startsWith('ko/') ? 'ko' : 'en'}`,
      ),
      body,
    );
    assert.deepEqual(outside, [], 'writing and copying stay local');
    assert.deepEqual(errors, []);
  });
}

test('public: compiler-verification math chips, preview, and 3-choice close guard', async (t) => {
  const { page, outside, errors } = await openChapter(t, 'public', 'chapter-02/index.html');
  const panel = page.locator('aside.reader-feedback');
  assert.equal(await panel.locator('h2').innerText(), 'Questions and feedback');
  const { dialog, submit, draft } = await compose(
    page,
    'Why Except here?',
    'Which step needs the error case? ',
    'question',
  );
  assert.equal(await dialog.locator('h2#composer-title').innerText(), 'Ask a question');
  assert.equal(await submit.innerText(), 'Copy draft');

  // Insert compiler-verification math chip and check live KaTeX preview.
  await dialog.locator('details.math-help summary').click();
  const chips = dialog.locator('.math-examples button');
  assert.equal(await chips.count(), 5);
  await chips.first().click();
  assert.equal(await dialog.locator('.math-preview').isVisible(), true);

  const body = await draft();
  assert.ok(body.includes('## 질문\n\nWhich step needs the error case?'), body);
  assert.ok(!body.includes('## 수정 제안과 근거'), body);

  // Closing an unsent draft triggers the 3-choice guard (Keep writing / Save draft / Discard).
  await dialog.locator('button.cancel').click();
  const guard = dialog.locator('.composer-close-guard');
  assert.equal(await guard.isVisible(), true);
  await guard.locator('.save-draft').click();
  assert.equal(await panel.locator('.reader-draft-resume button').count(), 1);

  assert.deepEqual(outside, []);
  assert.deepEqual(errors, []);
});

test('public: a chosen passage is quoted and linked', async (t) => {
  const { page, outside, errors } = await openChapter(t, 'public', 'chapter-02/index.html');
  await page.locator('aside.reader-feedback .passage-picker').click();
  const passage = page.locator('main [data-passage]').nth(2);
  const id = await passage.getAttribute('id');
  await passage.click();
  const menu = page.locator('.study-selection');
  await menu.waitFor();
  await menu.getByRole('button', { name: 'Suggest a correction' }).click();
  const dialog = page.locator('dialog.reader-composer');
  await dialog.waitFor();
  const quote = await dialog.locator('blockquote').innerText();
  assert.ok(quote.length > 0, quote);
  const body = await dialog.locator('textarea[name="draft"]').inputValue();
  assert.ok(body.includes(`${SITE_URL}chapter-02/index.html#${id}`), body);
  assert.ok(body.includes('> ' + quote.split('\n')[0]), body);
  assert.deepEqual(outside, []);
  assert.deepEqual(errors, []);
});

test('private: the draft opens the prefilled GitHub issue form', async (t) => {
  const { page, context, outside, errors } = await openChapter(
    t,
    'private',
    'chapter-02/index.html',
    {},
    (route) => route.fulfill({ status: 404, contentType: 'text/plain', body: 'Access denied' }),
  );
  const before = page.url();
  const { dialog, submit, draft } = await compose(
    page,
    'Name the missing case',
    'The left error case.',
  );
  assert.equal(await submit.innerText(), 'Open GitHub issue form ↗');
  const [popup] = await Promise.all([context.waitForEvent('page'), submit.click()]);
  await popup.waitForLoadState();
  const target = new URL(popup.url());
  assert.equal(
    target.origin + target.pathname,
    'https://github.com/Maokami/lean4-compiler-verification/issues/new',
  );
  assert.equal(target.searchParams.get('template'), 'correction.md');
  assert.equal(target.searchParams.get('title'), '[Chapter 02] Name the missing case');
  assert.equal(target.searchParams.get('body'), await draft());
  assert.equal(await popup.evaluate(() => window.opener), null, 'opens without opener');
  await popup.close();
  assert.equal(page.url(), before);
  assert.equal(await dialog.locator('textarea[name="message"]').inputValue(), 'The left error case.');
  assert.match(await dialog.locator('.status').first().innerText(), /issue form opened/);
  assert.deepEqual(outside, [popup.url()]);
  assert.deepEqual(
    errors.filter((e) => !e.startsWith('https://github.com/')),
    [],
  );
});

test('private without JavaScript: the panel links the correction form', async (t) => {
  const { page } = await openChapter(t, 'private', CURRENT_KO[0] ?? 'chapter-02/index.html', {
    javaScriptEnabled: false,
  });
  const panel = page.locator('aside.reader-feedback');
  assert.equal(await panel.locator('.feedback-actions').isVisible(), false);
  assert.ok(await panel.locator('.feedback-script-off').isVisible());
  assert.equal(await panel.locator(`.feedback-script-off a[href="${ISSUE_FORM}"]`).count(), 1);
});

test('public without JavaScript: no private link', async (t) => {
  const { page } = await openChapter(t, 'public', 'chapter-01/index.html', {
    javaScriptEnabled: false,
  });
  const panel = page.locator('aside.reader-feedback');
  assert.ok(await panel.locator('.feedback-script-off').isVisible());
  assert.equal(await panel.locator('a[href*="lean4-compiler-verification/issues"]').count(), 0);
});

test('intake: unknown result is rechecked with the same ID and renders instant local receipt', async (t) => {
  const requests: Array<Record<string, unknown>> = [];
  const replies = [
    { status: 503, body: { status: 'unknown' } },
    { status: 200, body: { status: 'received', number: 42 } },
  ];
  const cors = {
    'access-control-allow-origin': '*',
    'access-control-allow-headers': 'content-type',
    'access-control-allow-methods': 'POST',
  };
  const { page, outside, errors } = await openChapter(
    t,
    'intake',
    'chapter-01/index.html',
    {},
    async (route) => {
      const request = route.request();
      if (request.url() === TURNSTILE) {
        return route.fulfill({
          contentType: 'text/javascript',
          body: `
            let issued = 0, callback;
            window.turnstile = {
              render(element, options) { callback = options.callback; setTimeout(() => callback('token-' + ++issued)); return 'w'; },
              reset() { setTimeout(() => callback('token-' + ++issued)); },
            };`,
        });
      }
      if (request.url() !== ENDPOINT) return route.abort();
      if (request.method() === 'OPTIONS') return route.fulfill({ status: 204, headers: cors });
      requests.push(JSON.parse(request.postData() || '{}') as Record<string, unknown>);
      const reply = replies.shift()!;
      return route.fulfill({
        status: reply.status,
        headers: cors,
        contentType: 'application/json',
        body: JSON.stringify(reply.body),
      });
    },
  );
  const { dialog, submit } = await compose(page, 'Typo in the example', 'The row is [2, 1, 0].');
  assert.equal(await submit.innerText(), 'Submit feedback');
  assert.equal(await submit.isDisabled(), true, 'consent is required');
  await dialog.locator('input[name="consent"]').check();
  await page.waitForFunction(
    () => !(document.querySelector('dialog.reader-composer button[type="submit"]') as HTMLButtonElement).disabled,
  );
  await submit.click();
  await dialog.locator('.intake-status').filter({ hasText: 'The result is unknown' }).waitFor();
  assert.equal(await submit.innerText(), 'Check this submission again');
  await page.waitForFunction(
    () => !(document.querySelector('dialog.reader-composer button[type="submit"]') as HTMLButtonElement).disabled,
  );
  await submit.click();
  await dialog.locator('.composer-receipt-status').filter({ hasText: 'Feedback received. Submission #42' }).waitFor();

  // Instant 30-day local paragraph receipt is mounted on the chapter immediately!
  assert.equal(await page.locator('.reader-local-receipt').count(), 1);
  assert.match(await page.locator('.reader-local-receipt').innerText(), /#42/);

  assert.equal(requests.length, 2);
  const [first, second] = requests;
  assert.match(String(first.id), /^[0-9a-f-]{36}$/);
  assert.deepEqual(
    { ...first, token: undefined, retry: undefined },
    { ...second, token: undefined, retry: undefined },
  );
  assert.deepEqual(
    [first.token, first.retry, second.token, second.retry],
    ['token-1', false, 'token-2', true],
  );
  assert.deepEqual(
    [
      first.book,
      first.mode,
      first.edition,
      first.chapter,
      first.revision,
      first.anchor,
      first.title,
      first.text,
      first.consent,
    ],
    [
      'lean4-compiler-verification',
      'correction',
      'en',
      '01',
      commit,
      'ch01',
      'Typo in the example',
      'The row is [2, 1, 0].',
      true,
    ],
  );
  assert.ok(
    outside.every((url) => url === TURNSTILE || url === ENDPOINT),
    outside.join('\n'),
  );
  assert.deepEqual(
    errors.filter((e) => !e.includes('503')),
    [],
  );
});

test('intake: a question is sent as a question', async (t) => {
  const requests: Array<Record<string, unknown>> = [];
  const cors = {
    'access-control-allow-origin': '*',
    'access-control-allow-headers': 'content-type',
    'access-control-allow-methods': 'POST',
  };
  const { page, outside, errors } = await openChapter(
    t,
    'intake',
    'chapter-01/index.html',
    {},
    async (route) => {
      const request = route.request();
      if (request.url() === TURNSTILE) {
        return route.fulfill({
          contentType: 'text/javascript',
          body: `window.turnstile = { render(element, options) { setTimeout(() => options.callback('token-1')); return 'w'; }, reset() {} };`,
        });
      }
      if (request.url() !== ENDPOINT) return route.abort();
      if (request.method() === 'OPTIONS') return route.fulfill({ status: 204, headers: cors });
      requests.push(JSON.parse(request.postData() || '{}') as Record<string, unknown>);
      return route.fulfill({
        status: 200,
        headers: cors,
        contentType: 'application/json',
        body: JSON.stringify({ status: 'received', number: 7 }),
      });
    },
  );
  const { dialog, submit } = await compose(
    page,
    'Why transpose twice?',
    'What does rfl check here?',
    'question',
  );
  await dialog.locator('input[name="consent"]').check();
  await page.waitForFunction(
    () => !(document.querySelector('dialog.reader-composer button[type="submit"]') as HTMLButtonElement).disabled,
  );
  await submit.click();
  await dialog.locator('.composer-receipt-status').filter({ hasText: 'Feedback received. Submission #7' }).waitFor();
  assert.equal(requests.length, 1);
  assert.deepEqual(
    [requests[0].mode, requests[0].title, requests[0].text],
    ['question', 'Why transpose twice?', 'What does rfl check here?'],
  );
  assert.ok(
    outside.every((url) => url === TURNSTILE || url === ENDPOINT),
    outside.join('\n'),
  );
  assert.deepEqual(errors, []);
});

test('intake: legacy toyjax-feedback sessionStorage drafts and unconfirmed attempt migrate cleanly', async (t) => {
  const requests: Array<Record<string, unknown>> = [];
  const legacyAttemptId = '11111111-2222-4333-8444-555555555555';
  const cors = {
    'access-control-allow-origin': '*',
    'access-control-allow-headers': 'content-type',
    'access-control-allow-methods': 'POST',
  };
  const base = await serve(sites.intake, t);
  const guard = await guardedContext(
    browser,
    base,
    { permissions: ['clipboard-read', 'clipboard-write'] },
    async (route) => {
      const request = route.request();
      if (request.url() === TURNSTILE) {
        return route.fulfill({
          contentType: 'text/javascript',
          body: `window.turnstile = { render(element, options) { setTimeout(() => options.callback('token-legacy-1')); return 'w'; }, reset() {} };`,
        });
      }
      if (request.url() !== ENDPOINT) return route.abort();
      if (request.method() === 'OPTIONS') return route.fulfill({ status: 204, headers: cors });
      requests.push(JSON.parse(request.postData() || '{}') as Record<string, unknown>);
      return route.fulfill({
        status: 200,
        headers: cors,
        contentType: 'application/json',
        body: JSON.stringify({ status: 'received', number: 99 }),
      });
    },
  );
  t.after(() => guard.context.close());
  const page = await guard.context.newPage();
  await page.goto(new URL('index.html', base).href);
  await page.evaluate(
    ({ rev, attemptId }: { rev: string; attemptId: string }) => {
      sessionStorage.setItem(
        'toyjax-feedback:en01:question:chapter',
        JSON.stringify({
          subject: 'Legacy question title',
          message: 'Legacy question body from feedback.js',
          section: 'ch01',
          quote: '',
          passage: '',
        }),
      );
      sessionStorage.setItem(
        'toyjax-feedback:en01:correction:chapter',
        JSON.stringify({
          subject: 'Legacy retry title',
          message: 'Legacy retry body.',
          section: 'ch01',
          quote: 'A matrix has rows and columns.',
          passage: '',
          attempt: {
            book: 'lean4-compiler-verification',
            id: attemptId,
            mode: 'correction',
            edition: 'en',
            chapter: '01',
            revision: rev,
            anchor: 'ch01',
            quote: 'A matrix has rows and columns.',
            title: 'Legacy retry title',
            text: 'Legacy retry body.',
            consent: true,
          },
        }),
      );
    },
    { rev: commit, attemptId: legacyAttemptId },
  );
  await page.goto(new URL('chapter-01/index.html', base).href);

  // Legacy keys are removed and migrated into the new composer storage.
  const remainingLegacy = await page.evaluate(() =>
    Object.keys(sessionStorage).filter((k) => k.startsWith('toyjax-feedback:')),
  );
  assert.deepEqual(remainingLegacy, []);
  const migratedQuestion = await page.evaluate(() =>
    JSON.parse(
      localStorage.getItem('lean4-compiler-verification-reader:composer:01:question:chapter') ||
        'null',
    ),
  );
  assert.equal(migratedQuestion?.subject, 'Legacy question title');
  assert.equal(migratedQuestion?.text, 'Legacy question body from feedback.js');

  const panel = page.locator('aside.reader-feedback');
  assert.equal(await panel.locator('.reader-draft-resume button').count(), 2);

  // Open the migrated question draft and verify message -> text mapping in the UI.
  await panel
    .locator('.reader-draft-resume button')
    .filter({ hasText: 'Legacy question title' })
    .click();
  const dialog = page.locator('dialog.reader-composer');
  await dialog.waitFor();
  assert.equal(await dialog.locator('input[name="subject"]').inputValue(), 'Legacy question title');
  assert.equal(
    await dialog.locator('textarea[name="message"]').inputValue(),
    'Legacy question body from feedback.js',
  );
  await dialog.locator('button.cancel').click();
  await dialog.locator('.composer-close-guard .save-draft').click();

  // Open the migrated unconfirmed correction attempt and verify idempotent retry preserves UUID + payload.
  await panel
    .locator('.reader-draft-resume button')
    .filter({ hasText: 'Legacy retry title' })
    .click();
  await dialog.waitFor();
  const submit = dialog.locator('button[type="submit"].primary');
  assert.equal(await dialog.locator('input[name="subject"]').inputValue(), 'Legacy retry title');
  assert.equal(await dialog.locator('textarea[name="message"]').inputValue(), 'Legacy retry body.');
  assert.equal(
    await dialog
      .locator('input[name="consent"]')
      .evaluate((el: HTMLInputElement) => el.checked),
    true,
  );
  assert.match(await dialog.locator('.intake-status').innerText(), /The result is unknown/);
  assert.equal(await submit.innerText(), 'Check this submission again');

  await page.waitForFunction(
    () => !(document.querySelector('dialog.reader-composer button[type="submit"]') as HTMLButtonElement).disabled,
  );
  await submit.click();
  await dialog.locator('.composer-receipt-status').filter({ hasText: 'Feedback received. Submission #99' }).waitFor();

  assert.equal(requests.length, 1);
  assert.deepEqual(
    [
      requests[0].id,
      requests[0].retry,
      requests[0].mode,
      requests[0].title,
      requests[0].text,
      requests[0].quote,
    ],
    [
      legacyAttemptId,
      true,
      'correction',
      'Legacy retry title',
      'Legacy retry body.',
      'A matrix has rows and columns.',
    ],
  );
  assert.ok(
    guard.outside.every((url) => url === TURNSTILE || url === ENDPOINT),
    guard.outside.join('\n'),
  );
  assert.deepEqual(guard.errors, []);
});
