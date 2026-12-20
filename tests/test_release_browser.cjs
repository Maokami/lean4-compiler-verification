// Read the built site in Chrome, served below the project path as on GitHub Pages.
// Usage: NODE_PATH=<dir with playwright> node tests/test_release_browser.cjs SITE
const assert = require('node:assert/strict');
const { existsSync, readFileSync } = require('node:fs');
const { resolve } = require('node:path');
const { test } = require('node:test');
const { chromium } = require('playwright');
const { serve, guardedContext } = require('./browser.cjs');

const site = resolve(process.argv[2] || 'site');
assert.ok(existsSync(resolve(site, 'release.json')), `not a built site: ${site}`);
const CHAPTERS = ['00', '01', '02', '03', '04', '05', '06', '07', '08', '09', '10'];
// A Korean chapter whose translation waits for an English update is a waiting page
// that links back to the same place in the English chapter (an English-only merge).
const STALE = new Set(CHAPTERS.filter(n =>
    readFileSync(resolve(site, `ko/chapter-${n}/index.html`), 'utf8').includes('id="original"')));
// Where a chapter link in an edition leads: stale Korean chapters open in English.
const chapterPath = (prefix, n) => `${prefix && !STALE.has(n) ? prefix : ''}chapter-${n}/index.html`;
// The Korean preface waits like a chapter after an English-only change to it or its terms.
const PREFACE_WAITS = readFileSync(resolve(site, 'ko/preface/index.html'), 'utf8').includes('id="original"');
const prefacePath = prefix => `${prefix && !PREFACE_WAITS ? prefix : ''}preface/index.html`;
const EDITIONS = [
    { prefix: '', lang: 'en', title: 'Lean 4 and Compiler Verification', other: 'ko' },
    { prefix: 'ko/', lang: 'ko', title: 'Lean 4와 컴파일러 검증', other: 'en' },
];

// Click a link to another page and wait until that page has loaded.
async function follow(link) {
    const page = link.page();
    const before = page.url();
    await link.click();
    await page.waitForURL(url => url.href !== before);
    await page.waitForLoadState('load');
}

const path = url => new URL(url).pathname.replace(/^\/[^/]+\//, '').replace(/(^|\/)$/, '$1index.html');

test('both editions, every chapter, practice files and glossary', async t => {
    const base = await serve(site, t);
    const browser = await chromium.launch({ channel: 'chrome' });
    t.after(() => browser.close());
    const { context, outside, errors } = await guardedContext(browser, base);
    const page = await context.newPage();

    for (const edition of EDITIONS) {
        await t.test(`${edition.lang} home`, async () => {
            await page.goto(new URL(edition.prefix, base).href);
            assert.equal(await page.locator('html').getAttribute('lang'), edition.lang);
            assert.equal(await page.title(), edition.title);
            for (const n of CHAPTERS) {
                assert.ok(await page.locator(`a[href="${chapterPath(edition.prefix, n)}"]`).count() > 0, n);
            }
            assert.ok(await page.locator(`a[href="${prefacePath(edition.prefix)}"]`).count() > 0, 'preface');
            await follow(page.locator('nav.edition-switch a.edition-link'));
            assert.equal(path(page.url()), edition.lang === 'en' ? 'ko/index.html' : 'index.html');
        });

        for (const n of CHAPTERS) {
            await t.test(`${edition.lang} chapter ${n}`, async () => {
                const chapter = `${edition.prefix}chapter-${n}/index.html`;
                await page.goto(new URL(chapter, base).href);
                assert.equal(await page.locator('html').getAttribute('lang'), edition.lang);
                if (edition.lang === 'ko' && STALE.has(n)) {
                    // The waiting page returns to the same passage in English.
                    await page.goto('about:blank');
                    await page.goto(new URL(`${chapter}#ch${n}`, base).href);
                    const original = page.locator('a#original');
                    assert.equal(new URL(await original.evaluate(a => a.href)).hash, `#ch${n}`);
                    await follow(original);
                    assert.equal(path(page.url()), `chapter-${n}/index.html`);
                    assert.equal(new URL(page.url()).hash, `#ch${n}`);
                    return;
                }
                // The chapter's own sidebar entries carry the headings of this edition (no English in Korean).
                const strip = t => t.replace(/🔗/g, '').trim().replace(/^\d+(?:\.\d+)*\.\s*/, '');
                const entries = await page.locator(`a[href^="${edition.prefix}chapter-${n}/#ch${n}"]:not(main a)`)
                    .evaluateAll(as => as.map(a => [new URL(a.href).hash.slice(1), a.textContent]));
                assert.ok(entries.length > 0, `${chapter}: sidebar sections`);
                for (const [id, title] of entries) {
                    const heading = page.locator(`main :is(h1, h2, h3)[id="${id}"]`);
                    if (await heading.count() === 0) continue;
                    assert.equal(strip(title), strip(await heading.first().evaluate(h => h.textContent)), `${chapter}: sidebar ${id}`);
                }
                const exercises = await page.locator(`main h3[id^="C${n}-"]`).evaluateAll(hs => hs.map(h => h.id));
                assert.ok(exercises.length > 0, `${chapter}: exercises`);

                for (const exercise of exercises) {
                    // The exercise section: its heading up to the next heading of the same level.
                    const section = page.locator(`section:has(> h3#${exercise})`);
                    assert.match(await section.innerText(), new RegExp(`exercises/${n}/${exercise}\\.lean`));
                    const hints = section.locator('details.reading-detail');
                    if (await hints.count() === 0) {
                        // An open one-line hint, as in chapter 0.
                        assert.match(await section.innerText(), /^(?:Hint|힌트):/m, `${exercise}: hint`);
                        continue;
                    }
                    for (const hint of await hints.all()) {
                        assert.equal(await hint.evaluate(d => d.open), false, `${exercise}: hint starts folded`);
                    }
                    const first = hints.first();
                    await first.locator('summary').click();
                    assert.equal(await first.evaluate(d => d.open), true, `${exercise}: hint opens`);
                    await first.locator('summary').click();
                }

                // A solution link lands on its heading and the edition switch keeps the place.
                const exercise = exercises[0];
                await page.locator(`section:has(> h3#${exercise}) a[href$="#sol-${exercise}"]`).first().click();
                await page.waitForURL(url => url.hash === `#sol-${exercise}`);
                assert.equal(path(page.url()), chapter);
                assert.ok(await page.locator(`#sol-${exercise}`).isVisible());
                const switchLink = page.locator('nav.edition-switch a.edition-link');
                // reader.js copies the fragment on hashchange, which runs after the URL changes.
                await page.waitForFunction(h => new URL(document.querySelector('nav.edition-switch a.edition-link').href).hash === h,
                    `#sol-${exercise}`, { timeout: 5000 });
                await follow(switchLink);
                assert.equal(path(page.url()), `${edition.lang === 'en' ? 'ko/' : ''}chapter-${n}/index.html`);
                assert.equal(new URL(page.url()).hash, `#sol-${exercise}`);
                if (edition.lang === 'en' && STALE.has(n)) {
                    // The waiting page offers the way back to this very solution.
                    assert.equal(new URL(await page.locator('a#original').evaluate(a => a.href)).hash, `#sol-${exercise}`);
                } else {
                    assert.ok(await page.locator(`#sol-${exercise}`).isVisible());
                }

                // Previous and next chapter.
                await page.goto(new URL(chapter, base).href);
                for (const [rel, step] of [['prev', -1], ['next', 1]]) {
                    const target = Number(n) + step;
                    const link = page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first();
                    if (target > CHAPTERS.length - 1) {
                        assert.equal(await link.count(), 0, `${chapter}: no ${rel}`);
                        continue;
                    }
                    await follow(link);
                    // Chapter 0 follows the preface.
                    assert.equal(path(page.url()), target < 0 ? prefacePath(edition.prefix)
                        : chapterPath(edition.prefix, String(target).padStart(2, '0')));
                    await page.goBack();
                }
            });
        }

        await t.test(`${edition.lang} practice page`, async () => {
            // From the edition's home: a chapter may be a waiting page without the navigation.
            await page.goto(new URL(edition.prefix || 'index.html', base).href);
            await follow(page.locator(`a[href="${edition.prefix}practice/index.html"]`).first());
            assert.equal(path(page.url()), `${edition.prefix}practice/index.html`);
            const archive = page.locator('a[href="practice.zip"]');
            assert.equal(await archive.count(), 1);
            const zip = await page.request.get(await archive.evaluate(a => a.href));
            assert.equal(zip.status(), 200);
            assert.deepEqual(await zip.body(), readFileSync(resolve(site, 'practice.zip')));
            const core = await page.locator('a[href="pilot/Chapter01/Core.lean"]').evaluate(a => a.href);
            assert.match(await (await page.request.get(core)).text(), /^(?:def|theorem) /m);
            for (const n of CHAPTERS) {
                const starter = page.locator(`a[href^="pilot/exercises/${n}/"]`).first();
                const response = await page.request.get(await starter.evaluate(a => a.href));
                assert.equal(response.status(), 200);
                assert.match(await response.text(), /import Chapter/);
            }
        });
    }

    await t.test('glossary', async () => {
        await page.goto(new URL('chapter-02/index.html', base).href);
        await follow(page.locator('a[href="glossary/index.html"]').first());
        assert.equal(path(page.url()), 'glossary/index.html');
        assert.ok(await page.locator('main table tr').count() > 5);
        assert.match(await page.locator('main').innerText(), /[가-힣]/);
    });

    await page.close();
    assert.deepEqual(outside, [], 'the site loads nothing from other origins');
    assert.deepEqual(errors, [], 'no console errors or failed local requests');
});
