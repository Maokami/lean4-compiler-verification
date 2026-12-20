// Read a site whose Korean translation of some chapter waits for an English update, as after merging an
// English-only change. Build it with python3 tests/english_only_site.py SITE.
// Usage: NODE_PATH=<dir with playwright> node tests/test_stale_browser.cjs SITE
const assert = require('node:assert/strict');
const { existsSync, readFileSync } = require('node:fs');
const { execFileSync } = require('node:child_process');
const { join, resolve } = require('node:path');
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

// The chapters whose Korean translation waits, read from the built site. A terminology
// change can make every chapter wait, so there may be no current Korean chapter.
// tests/site_states.py first checks the Korean chapter pages against the manuscript.
const CHAPTERS = ['00', '01', '02', '03', '04', '05', '06', '07', '08', '09', '10'];
const CURRENT = JSON.parse(execFileSync('python3', [join(__dirname, 'site_states.py'), site], { encoding: 'utf8' }))
    .map(n => String(n).padStart(2, '0'));
const STALE = CHAPTERS.filter(n => !CURRENT.includes(n));
assert.ok(STALE.length > 0, 'build the site with tests/english_only_site.py');
const firstSolution = chapter => readFileSync(resolve(site, `chapter-${chapter}/index.html`), 'utf8')
    .match(new RegExp(`id="sol-(C${chapter}-[A-Z]+)"`))[1];
// Korean neighbours of chapter n that are current, and the link they use towards it.
const neighbours = n => [[Number(n) - 1, 'next'], [Number(n) + 1, 'prev']]
    .filter(([m]) => m >= 0 && m < CHAPTERS.length).map(([m, rel]) => [String(m).padStart(2, '0'), rel])
    .filter(([m]) => CURRENT.includes(m));

test(`stale translations (chapters ${STALE.join(', ')}) keep the reader on the same passage in both directions`, async t => {
    const base = await serve(site, t);
    const browser = await chromium.launch({ channel: 'chrome' });
    t.after(() => browser.close());
    const { context, outside, errors } = await guardedContext(browser, base);
    const page = await context.newPage();

    for (const n of STALE) {
        const exercise = firstSolution(n);
        await t.test(`English chapter ${n} switches to the waiting page with its fragment`, async () => {
            await page.goto(new URL(`chapter-${n}/index.html`, base).href);
            await page.locator(`section:has(> h3#${exercise}) a[href$="#sol-${exercise}"]`).first().click();
            await page.waitForURL(url => url.hash === `#sol-${exercise}`);
            const switchLink = page.locator('nav.edition-switch a.edition-link');
            assert.match(await switchLink.innerText(), /번역 (갱신 )?대기/);
            await page.waitForFunction(h => new URL(document.querySelector('nav.edition-switch a.edition-link').href).hash
                === h, `#sol-${exercise}`, { timeout: 5000 });
            await follow(switchLink);
            assert.equal(path(page.url()), `ko/chapter-${n}/index.html`);
            assert.equal(new URL(page.url()).hash, `#sol-${exercise}`);
            assert.equal(await page.locator('html').getAttribute('lang'), 'ko');
            assert.match(await page.locator('h1').innerText(), /번역 (갱신 )?대기/);

            // Back to the same place in the English original.
            await follow(page.locator('a#original'));
            assert.equal(path(page.url()), `chapter-${n}/index.html`);
            assert.equal(new URL(page.url()).hash, `#sol-${exercise}`);
            assert.ok(await page.locator(`#sol-${exercise}`).isVisible());
        });

        await t.test(`the waiting page ${n} also leads to the Korean contents`, async () => {
            await page.goto(new URL(`ko/chapter-${n}/index.html`, base).href);
            await follow(page.locator('a[href="../index.html"]'));
            assert.equal(path(page.url()), 'ko/index.html');
        });

        await t.test(`Korean contents and current neighbours open the English chapter ${n}`, async () => {
            await page.goto(new URL('ko/index.html', base).href);
            const row = page.locator(`a:has(span.meeting-no:text-is("${Number(n)}장"))`).first();
            assert.equal(await row.locator('span[lang]').getAttribute('lang'), 'en');
            await follow(row);
            assert.equal(path(page.url()), `chapter-${n}/index.html`);
            for (const [m, rel] of neighbours(n)) {
                const from = `ko/chapter-${m}/index.html`;
                await page.goto(new URL(from, base).href);
                await follow(page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first());
                assert.equal(path(page.url()), `chapter-${n}/index.html`, from);
            }
        });
    }

    await t.test('current Korean chapters still switch to their own pages',
        { skip: CURRENT.length === 0 && 'every Korean chapter waits' }, async () => {
            const c = CURRENT[0];
            const solution = firstSolution(c);
            await page.goto(new URL(`chapter-${c}/index.html#sol-${solution}`, base).href);
            await follow(page.locator('nav.edition-switch a.edition-link'));
            assert.equal(path(page.url()), `ko/chapter-${c}/index.html`);
            assert.equal(new URL(page.url()).hash, `#sol-${solution}`);
        });

    assert.deepEqual(outside, [], 'no external requests');
    assert.deepEqual(errors, [], 'no page errors');
});
