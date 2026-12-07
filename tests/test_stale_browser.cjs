// Read a site whose chapter 3 translation waits for an English update, as after merging an
// English-only change. Build it with TOYJAX_FORCE_STALE=3 (see tools/verify.sh).
// Usage: NODE_PATH=<dir with playwright> node tests/test_stale_browser.cjs SITE
const assert = require('node:assert/strict');
const { existsSync } = require('node:fs');
const { resolve } = require('node:path');
const { test } = require('node:test');
const { chromium } = require('playwright');
const { serve, guardedContext } = require('./browser.cjs');

const site = resolve(process.argv[2] || 'site');
assert.ok(existsSync(resolve(site, 'release.json')), `not a built site: ${site}`);

async function follow(link) {
    const page = link.page();
    const before = page.url();
    await link.click();
    await page.waitForURL(url => url.href !== before);
    await page.waitForLoadState('load');
}

const path = url => new URL(url).pathname.replace(/^\/[^/]+\//, '').replace(/(^|\/)$/, '$1index.html');

test('a stale translation keeps the reader on the same passage in both directions', async t => {
    const base = await serve(site, t);
    const browser = await chromium.launch({ channel: 'chrome' });
    t.after(() => browser.close());
    const { context, outside, errors } = await guardedContext(browser, base);
    const page = await context.newPage();

    await t.test('English chapter 3 switches to the waiting page with its fragment', async () => {
        await page.goto(new URL('chapter-03/index.html', base).href);
        await page.locator('section:has(> h3#C03-PROBE) a[href$="#sol-C03-PROBE"]').first().click();
        await page.waitForURL(url => url.hash === '#sol-C03-PROBE');
        const switchLink = page.locator('nav.edition-switch a.edition-link');
        assert.match(await switchLink.innerText(), /번역 갱신 대기/);
        await page.waitForFunction(() => new URL(document.querySelector('nav.edition-switch a.edition-link').href).hash
            === '#sol-C03-PROBE', null, { timeout: 5000 });
        await follow(switchLink);
        assert.equal(path(page.url()), 'ko/chapter-03/index.html');
        assert.equal(new URL(page.url()).hash, '#sol-C03-PROBE');
        assert.equal(await page.locator('html').getAttribute('lang'), 'ko');
        assert.match(await page.locator('h1').innerText(), /번역 갱신 대기/);

        // Back to the same place in the English original.
        await follow(page.locator('a#original'));
        assert.equal(path(page.url()), 'chapter-03/index.html');
        assert.equal(new URL(page.url()).hash, '#sol-C03-PROBE');
        assert.ok(await page.locator('#sol-C03-PROBE').isVisible());
    });

    await t.test('the waiting page also leads to the Korean contents', async () => {
        await page.goto(new URL('ko/chapter-03/index.html', base).href);
        await follow(page.locator('a[href="../index.html"]'));
        assert.equal(path(page.url()), 'ko/index.html');
    });

    await t.test('Korean contents and neighbours open the English chapter 3', async () => {
        await page.goto(new URL('ko/index.html', base).href);
        const row = page.locator('a:has(span.meeting-no:text-is("3장"))').first();
        assert.equal(await row.locator('span[lang]').getAttribute('lang'), 'en');
        await follow(row);
        assert.equal(path(page.url()), 'chapter-03/index.html');
        for (const [from, rel] of [['ko/chapter-02/index.html', 'next'], ['ko/chapter-04/index.html', 'prev']]) {
            await page.goto(new URL(from, base).href);
            await follow(page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first());
            assert.equal(path(page.url()), 'chapter-03/index.html', from);
        }
    });

    await t.test('current Korean chapters still switch to their own pages', async () => {
        await page.goto(new URL('chapter-02/index.html#sol-C02-PROBE', base).href);
        await follow(page.locator('nav.edition-switch a.edition-link'));
        assert.equal(path(page.url()), 'ko/chapter-02/index.html');
        assert.equal(new URL(page.url()).hash, '#sol-C02-PROBE');
    });

    assert.deepEqual(outside, [], 'no external requests');
    assert.deepEqual(errors, [], 'no page errors');
});
