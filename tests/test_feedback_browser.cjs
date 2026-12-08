// Correction drafts (verso/static/feedback.js) in Chrome for the three ways a build can deliver them:
// the public copy-only draft, the private GitHub issue form and the reader intake Worker.
// Usage: NODE_PATH=<dir with playwright> node tests/test_feedback_browser.cjs SITE
// SITE is a public build. Each variant is a copy whose panels tests/feedback_variant.py
// regenerates with build_site.feedback_panel.
const assert = require('node:assert/strict');
const { execFileSync } = require('node:child_process');
const { existsSync, mkdtempSync, readFileSync, rmSync } = require('node:fs');
const { tmpdir } = require('node:os');
const { join, resolve } = require('node:path');
const { after, before, test } = require('node:test');
const { chromium } = require('playwright');
const { serve, guardedContext } = require('./browser.cjs');

const site = resolve(process.argv[2] || 'site');
// Korean chapters published in full. After an English-only merge a stale chapter is a
// waiting page without a feedback panel, so the Korean cases use current chapters. After
// a terminology change every chapter may wait; the Korean cases then run on the other sites.
// tests/site_states.py first checks the six Korean pages against the manuscript.
const CURRENT_KO = JSON.parse(execFileSync('python3', [join(__dirname, 'site_states.py'), site], { encoding: 'utf8' }))
    .map(n => `ko/chapter-${String(n).padStart(2, '0')}/index.html`);
assert.ok(existsSync(join(site, 'release.json')), `not a built site: ${site}`);
const commit = JSON.parse(readFileSync(join(site, 'release.json'), 'utf8')).source_commit;
const SITE_URL = 'https://maokami.github.io/lean4-compiler-verification/';
const ISSUE_FORM = 'https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md';
const ENDPOINT = 'https://pl-reader-intake.example.workers.dev/submit';
const SITEKEY = 'test-sitekey-0123';
const TURNSTILE = 'https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit';

const work = mkdtempSync(join(tmpdir(), 'toyjax-feedback-'));
after(() => rmSync(work, { recursive: true, force: true }));
function variant(name, ...args) {
    const out = join(work, name);
    execFileSync('python3', [join(__dirname, 'feedback_variant.py'), site, out, ...args], { stdio: 'inherit' });
    return out;
}
// Regenerate every variant, including the copy-only one, so the CI build's intake settings do not matter.
const sites = {
    public: variant('public', 'copy'),
    private: variant('private', 'issue'),
    intake: variant('intake', 'copy', ENDPOINT, SITEKEY),
};

let browser;
before(async () => { browser = await chromium.launch({ channel: 'chrome' }); });
after(async () => { await browser?.close(); });

async function openChapter(t, which, chapter, options = {}, external) {
    const base = await serve(sites[which], t);
    const guard = await guardedContext(browser, base,
        { permissions: ['clipboard-read', 'clipboard-write'], ...options }, external);
    t.after(() => guard.context.close());
    const page = await guard.context.newPage();
    await page.goto(new URL(chapter, base).href);
    return { page, base, ...guard };
}

async function compose(page, subject, message, kind = 'correction') {
    const panel = page.locator('aside.reader-feedback');
    assert.equal(await panel.locator('.feedback-script-off').count(), 0, 'script fallback is removed');
    await panel.locator(`[data-compose="${kind}"]`).click();
    const dialog = page.locator('dialog.feedback-composer');
    await dialog.waitFor();
    const submit = dialog.locator('button.primary');
    assert.equal(await submit.isDisabled(), true, 'an empty draft cannot be sent');
    await dialog.locator('input[name="subject"]').fill(subject);
    await dialog.locator('textarea[name="message"]').fill(message);
    return { dialog, submit, draft: () => dialog.locator('textarea[name="draft"]').inputValue() };
}

for (const [chapter, label, copied] of [
    ['chapter-01/index.html', 'Copy draft', 'Draft copied.'],
    ...CURRENT_KO.slice(-1).map(name => [name, '초안 복사', '초안을 복사했습니다.']),
]) {
    test(`public ${chapter}: the draft stays on the device`, async t => {
        const { page, outside, errors } = await openChapter(t, 'public', chapter);
        const message = '    #check Nat  \n\n전치 & shapes';
        const { dialog, submit, draft } = await compose(page, 'Clarify the shape', message);
        assert.equal(await dialog.locator('button.handoff').count(), 0);
        assert.equal(await submit.innerText(), label);
        await submit.click();
        await dialog.locator('.status').filter({ hasText: copied }).waitFor();
        const body = await draft();
        assert.equal(await page.evaluate(() => navigator.clipboard.readText()), body);
        const n = chapter.match(/chapter-(\d\d)/)[1];
        assert.ok(body.startsWith('## 본문 위치\n'), body);
        assert.match(body, new RegExp(`^Chapter ${n} · .+ \\((en|ko)\\)$`, 'm'));
        assert.ok(body.includes(`${SITE_URL}${chapter}#ch${n}`), body);
        // The draft keeps leading indentation and inner spacing; feedback.js drops only blank edges.
        assert.ok(body.includes('    #check Nat  \n\n전치 & shapes'), 'the message keeps its leading indentation');
        assert.ok(body.endsWith(`book-source-commit: ${commit}\nEdition: ${chapter.startsWith('ko/') ? 'ko' : 'en'}`), body);
        assert.deepEqual(outside, [], 'writing and copying stay local');
        assert.deepEqual(errors, []);
    });
}

test('public: a question draft names itself and keeps the passage', async t => {
    const { page, outside, errors } = await openChapter(t, 'public', 'chapter-02/index.html');
    const panel = page.locator('aside.reader-feedback');
    assert.equal(await panel.locator('h2').innerText(), 'Questions and feedback');
    const { dialog, submit, draft } = await compose(page, 'Why Except here?', 'Which step needs the error case?', 'question');
    assert.equal(await dialog.locator('h2').innerText(), 'Ask a question');
    assert.equal(await submit.innerText(), 'Copy draft');
    const body = await draft();
    assert.ok(body.includes('## 질문\n\nWhich step needs the error case?'), body);
    assert.ok(!body.includes('## 수정 제안과 근거'), body);
    await submit.click();
    await dialog.locator('.status').filter({ hasText: 'Draft copied.' }).waitFor();
    assert.deepEqual(outside, []);
    assert.deepEqual(errors, []);
});

test('public: a chosen passage is quoted and linked', async t => {
    const { page, outside, errors } = await openChapter(t, 'public', 'chapter-02/index.html');
    await page.locator('aside.reader-feedback .passage-picker').click();
    const passage = page.locator('main [data-passage]').nth(2);
    const id = await passage.getAttribute('id');
    await passage.click();
    const menu = page.locator('.passage-menu');
    await menu.waitFor();
    await menu.getByRole('button', { name: 'Suggest a correction' }).click();
    const dialog = page.locator('dialog.feedback-composer');
    await dialog.waitFor();
    const quote = await dialog.locator('blockquote').innerText();
    // The passage text as a reader would quote it: each formula once, as its TeX source.
    const source = await passage.evaluate(block => {
        const copy = block.cloneNode(true);
        for (const hover of copy.querySelectorAll('.hover-info')) hover.remove();
        for (const math of copy.querySelectorAll('.katex')) {
            const tex = math.querySelector('annotation[encoding="application/x-tex"]');
            math.replaceWith(tex ? tex.textContent : math.textContent);
        }
        return copy.textContent;
    });
    assert.ok(quote.length > 0 && source.includes(quote.split('\n')[0]), quote);
    assert.ok(quote.length <= source.trim().length, 'the quote repeats rendered formulas: ' + quote);
    const body = await dialog.locator('textarea[name="draft"]').inputValue();
    assert.ok(body.includes(`${SITE_URL}chapter-02/index.html#${id}`), body);
    assert.ok(body.includes('> ' + quote.split('\n')[0]), body);
    assert.deepEqual(outside, []);
    assert.deepEqual(errors, []);
});

test('private: the draft opens the prefilled GitHub issue form', async t => {
    const { page, context, outside, errors } = await openChapter(t, 'private', 'chapter-02/index.html', {},
        route => route.fulfill({ status: 404, contentType: 'text/plain', body: 'Access denied' }));
    const before = page.url();
    const { dialog, submit, draft } = await compose(page, 'Name the missing case', 'The left error case.');
    assert.equal(await submit.innerText(), 'Open GitHub issue form ↗');
    const [popup] = await Promise.all([context.waitForEvent('page'), submit.click()]);
    await popup.waitForLoadState();
    const target = new URL(popup.url());
    assert.equal(target.origin + target.pathname, 'https://github.com/Maokami/lean4-compiler-verification/issues/new');
    assert.equal(target.searchParams.get('template'), 'correction.md');
    assert.equal(target.searchParams.get('title'), '[Chapter 02] Name the missing case');
    assert.equal(target.searchParams.get('body'), await draft());
    assert.equal(await popup.evaluate(() => window.opener), null, 'the form opens without an opener');
    await popup.close();
    assert.equal(page.url(), before);
    assert.equal(await dialog.locator('textarea[name="message"]').inputValue(), 'The left error case.');
    assert.match(await dialog.locator('.status').innerText(), /issue form opened/);
    assert.deepEqual(outside, [popup.url()]);
    // Only the stand-in GitHub tab reports its 404.
    assert.deepEqual(errors.filter(e => !e.startsWith('https://github.com/')), []);
});

test('private without JavaScript: the panel links the correction form', async t => {
    const { page } = await openChapter(t, 'private', CURRENT_KO[0] ?? 'chapter-02/index.html', { javaScriptEnabled: false });
    const panel = page.locator('aside.reader-feedback');
    assert.equal(await panel.locator('.feedback-actions').isVisible(), false);
    assert.ok(await panel.locator('.feedback-script-off').isVisible());
    assert.equal(await panel.locator(`.feedback-script-off a[href="${ISSUE_FORM}"]`).count(), 1);
});

test('public without JavaScript: no private link', async t => {
    const { page } = await openChapter(t, 'public', 'chapter-01/index.html', { javaScriptEnabled: false });
    const panel = page.locator('aside.reader-feedback');
    assert.ok(await panel.locator('.feedback-script-off').isVisible());
    assert.equal(await panel.locator('a[href*="lean4-compiler-verification/issues"]').count(), 0);
});

test('intake: a submission with an unknown result is rechecked with the same ID', async t => {
    const requests = [];
    const replies = [
        { status: 503, body: { status: 'unknown' } },
        { status: 200, body: { status: 'received', number: 42 } },
    ];
    const cors = { 'access-control-allow-origin': '*', 'access-control-allow-headers': 'content-type',
        'access-control-allow-methods': 'POST' };
    const { page, outside, errors } = await openChapter(t, 'intake', 'chapter-01/index.html', {}, async route => {
        const request = route.request();
        if (request.url() === TURNSTILE) {
            // A stand-in for Cloudflare Turnstile that issues a fresh token after each reset.
            return route.fulfill({ contentType: 'text/javascript', body: `
                let issued = 0, callback;
                window.turnstile = {
                    render(element, options) { callback = options.callback; setTimeout(() => callback('token-' + ++issued)); return 'w'; },
                    reset() { setTimeout(() => callback('token-' + ++issued)); },
                };` });
        }
        if (request.url() !== ENDPOINT) return route.abort();
        if (request.method() === 'OPTIONS') return route.fulfill({ status: 204, headers: cors });
        requests.push(JSON.parse(request.postData()));
        const reply = replies.shift();
        return route.fulfill({ status: reply.status, headers: cors, contentType: 'application/json',
            body: JSON.stringify(reply.body) });
    });
    const { dialog, submit } = await compose(page, 'Typo in the example', 'The row is [2, 1, 0].');
    assert.equal(await submit.innerText(), 'Submit feedback');
    assert.equal(await submit.isDisabled(), true, 'consent is required');
    await dialog.locator('input[name="consent"]').check();
    await page.waitForFunction(() => !document.querySelector('dialog.feedback-composer button.primary').disabled);
    await submit.click();
    await dialog.locator('.status').filter({ hasText: 'The result is unknown' }).waitFor();
    assert.equal(await submit.innerText(), 'Check this submission again');
    await page.waitForFunction(() => !document.querySelector('dialog.feedback-composer button.primary').disabled);
    await submit.click();
    await dialog.locator('.status').filter({ hasText: 'Feedback received. Submission #42' }).waitFor();

    assert.equal(requests.length, 2);
    const [first, second] = requests;
    assert.match(first.id, /^[0-9a-f-]{36}$/);
    assert.deepEqual({ ...first, token: undefined, retry: undefined }, { ...second, token: undefined, retry: undefined });
    assert.deepEqual([first.token, first.retry, second.token, second.retry], ['token-1', false, 'token-2', true]);
    assert.deepEqual(
        [first.book, first.mode, first.edition, first.chapter, first.revision, first.anchor, first.title, first.text, first.consent],
        ['lean4-compiler-verification', 'correction', 'en', '01', commit, 'ch01', 'Typo in the example', 'The row is [2, 1, 0].', true]);
    assert.ok(outside.every(url => url === TURNSTILE || url === ENDPOINT), outside.join('\n'));
    assert.deepEqual(errors.filter(e => !e.includes('503')), []);
});

test('intake: a question is sent as a question', async t => {
    const requests = [];
    const cors = { 'access-control-allow-origin': '*', 'access-control-allow-headers': 'content-type',
        'access-control-allow-methods': 'POST' };
    const { page, outside, errors } = await openChapter(t, 'intake', 'chapter-01/index.html', {}, async route => {
        const request = route.request();
        if (request.url() === TURNSTILE) {
            return route.fulfill({ contentType: 'text/javascript', body: `
                window.turnstile = { render(element, options) { setTimeout(() => options.callback('token-1')); return 'w'; },
                                     reset() {} };` });
        }
        if (request.url() !== ENDPOINT) return route.abort();
        if (request.method() === 'OPTIONS') return route.fulfill({ status: 204, headers: cors });
        requests.push(JSON.parse(request.postData()));
        return route.fulfill({ status: 200, headers: cors, contentType: 'application/json',
            body: JSON.stringify({ status: 'received', number: 7 }) });
    });
    const { dialog, submit } = await compose(page, 'Why transpose twice?', 'What does rfl check here?', 'question');
    await dialog.locator('input[name="consent"]').check();
    await page.waitForFunction(() => !document.querySelector('dialog.feedback-composer button.primary').disabled);
    await submit.click();
    await dialog.locator('.status').filter({ hasText: 'Feedback received. Submission #7' }).waitFor();
    assert.equal(requests.length, 1);
    assert.deepEqual([requests[0].mode, requests[0].title, requests[0].text],
        ['question', 'Why transpose twice?', 'What does rfl check here?']);
    assert.ok(outside.every(url => url === TURNSTILE || url === ENDPOINT), outside.join('\n'));
    assert.deepEqual(errors, []);
});
