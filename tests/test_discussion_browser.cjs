// Reader questions and the giscus chapter thread (verso/static/discussion.js) in Chrome.
// Usage: NODE_PATH=<dir with playwright> node tests/test_discussion_browser.cjs SITE
// SITE is a public build. tests/feedback_variant.py regenerates its panels with and
// without the Discussions panel; the tests answer the GitHub API and giscus themselves.
const assert = require('node:assert/strict');
const { execFileSync } = require('node:child_process');
const { mkdtempSync, rmSync } = require('node:fs');
const { tmpdir } = require('node:os');
const { join, resolve } = require('node:path');
const { after, before, test } = require('node:test');
const { chromium } = require('playwright');
const { serve, guardedContext } = require('./browser.cjs');

const site = resolve(process.argv[2] || 'site');
const CURRENT_KO = JSON.parse(execFileSync('python3', [join(__dirname, 'site_states.py'), site], { encoding: 'utf8' }));
const TITLES = JSON.parse(execFileSync('python3', ['-c',
    'import json, sys; sys.path.insert(0, "verso"); import editions; print(json.dumps(editions.titles()))'],
    { encoding: 'utf8', cwd: join(__dirname, '..') }));
const API = 'https://api.github.com/repos/Maokami/lean4-compiler-verification/discussions';
const GISCUS = 'https://giscus.app/client.js';

const work = mkdtempSync(join(tmpdir(), 'toyjax-discussion-'));
after(() => rmSync(work, { recursive: true, force: true }));
function variant(name, ...args) {
    const out = join(work, name);
    execFileSync('python3', [join(__dirname, 'feedback_variant.py'), site, out, ...args], { stdio: 'inherit' });
    return out;
}
const sites = { discussions: variant('discussions', 'copy', '--discussions'), plain: variant('plain', 'copy') };

const category = (node_id, slug) => ({ node_id, slug, name: slug === 'q-a' ? 'Q&A' : 'General' });
const QUESTIONS = [
    { number: 7, title: '[Chapter 03] Why does rfl close this goal?', body: 'Chapter: 03\n\nQuestion:\nwhy',
      category: category('DIC_testQA01', 'q-a'), comments: 2, answer_chosen_at: '2026-12-01T00:00:00Z',
      html_url: 'https://github.com/Maokami/lean4-compiler-verification/discussions/7' },
    { number: 6, title: 'Induction on lists', body: 'Chapter: 3\nEdition: ko', category: category('DIC_testQA01', 'q-a'),
      comments: 1, answer_chosen_at: null, html_url: 'https://github.com/Maokami/lean4-compiler-verification/discussions/6' },
    { number: 5, title: '[Chapter 02] Another chapter', body: '', category: category('DIC_testQA01', 'q-a'),
      comments: 0, answer_chosen_at: null, html_url: 'https://github.com/Maokami/lean4-compiler-verification/discussions/5' },
    { number: 4, title: '[Chapter 03] Not a question', body: '', category: category('DIC_testGE01', 'general'),
      comments: 0, answer_chosen_at: null, html_url: 'https://github.com/Maokami/lean4-compiler-verification/discussions/4' },
];

let browser;
before(async () => { browser = await chromium.launch({ channel: 'chrome' }); });
after(async () => { await browser?.close(); });

async function openChapter(t, which, chapter, api = async route => route.fulfill({ json: QUESTIONS })) {
    const base = await serve(sites[which], t);
    const guard = await guardedContext(browser, base, {}, async route => {
        const url = route.request().url();
        if (url.startsWith(API + '?')) return api(route);
        if (url === GISCUS) return route.fulfill({ contentType: 'text/javascript', body: '' });
        return route.abort();
    });
    t.after(() => guard.context.close());
    const page = await guard.context.newPage();
    await page.goto(new URL(chapter, base).href);
    return { page, ...guard };
}

test('nothing leaves the page until the reader opens the panel', async t => {
    const { page, outside, errors } = await openChapter(t, 'discussions', 'chapter-03/index.html');
    await page.locator('.discussion-panel summary').waitFor();
    await page.waitForTimeout(300);
    assert.deepEqual(outside, []);
    assert.deepEqual(errors, []);
});

test('opening the panel lists this chapter\'s questions and loads one giscus thread', async t => {
    const { page, outside, errors } = await openChapter(t, 'discussions', 'chapter-03/index.html');
    const panel = page.locator('.discussion-panel');
    await panel.locator('summary').click();
    const items = panel.locator('.question-feed li');
    await items.first().waitFor();
    assert.deepEqual(await items.allInnerTexts(),
        ['Why does rfl close this goal? Answered', 'Induction on lists 1 reply']);
    assert.equal(await items.first().locator('a').getAttribute('href'), QUESTIONS[0].html_url);
    const giscus = panel.locator(`.giscus script[src="${GISCUS}"]`);
    assert.equal(await giscus.count(), 1);
    assert.deepEqual(await giscus.evaluate(s => ({ ...s.dataset })), {
        repo: 'Maokami/lean4-compiler-verification', repoId: 'R_test0001',
        category: 'General', categoryId: 'DIC_testGE01', mapping: 'specific',
        term: `Chapter 03 · ${TITLES['3']}`, strict: '1', reactionsEnabled: '0',
        inputPosition: 'top', theme: 'light', lang: 'en',
    });
    // Closing and reopening keeps the same thread.
    await panel.locator('summary').click();
    await panel.locator('summary').click();
    assert.equal(await panel.locator('.giscus script').count(), 1);
    assert.equal(outside.filter(url => url === GISCUS).length, 1);
    assert.deepEqual(errors, []);
});

test('the Korean edition shares the English thread', async t => {
    if (!CURRENT_KO.includes(3)) return t.skip('Korean chapter 3 waits for its translation');
    const { page, errors } = await openChapter(t, 'discussions', 'ko/chapter-03/index.html');
    const panel = page.locator('.discussion-panel');
    await panel.locator('summary').click();
    await panel.locator('.question-feed li').first().waitFor();
    assert.match(await panel.locator('.question-feed').innerText(), /답변 완료/);
    const data = await panel.locator('.giscus script').evaluate(s => ({ ...s.dataset }));
    assert.equal(data.term, `Chapter 03 · ${TITLES['3']}`);
    assert.equal(data.lang, 'ko');
    assert.deepEqual(errors, []);
});

test('a failed request says so and Refresh tries again', async t => {
    let calls = 0;
    const { page } = await openChapter(t, 'discussions', 'chapter-03/index.html', async route => {
        calls += 1;
        return calls === 1 ? route.fulfill({ status: 403, json: { message: 'rate limit' } })
            : route.fulfill({ json: [] });
    });
    const panel = page.locator('.discussion-panel');
    await panel.locator('summary').click();
    await panel.getByText('Questions could not be loaded').waitFor();
    await panel.locator('.refresh-questions').click();
    await panel.getByText('No questions for this chapter yet.').waitFor();
    assert.equal(calls, 2);
});

test('without the Discussions variables the panel and its script are absent', async t => {
    const { page } = await openChapter(t, 'plain', 'chapter-03/index.html');
    await page.locator('aside.reader-feedback').waitFor();
    assert.equal(await page.locator('.discussion-panel').count(), 0);
    assert.equal(await page.locator('script[src="static/discussion.js"]').count(), 0);
});
