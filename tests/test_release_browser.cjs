// Serve the verified directory below a project path, just like GitHub Pages.
const assert = require('node:assert/strict');
const { spawn } = require('node:child_process');
const { readFileSync } = require('node:fs');
const { once } = require('node:events');
const { basename, dirname, resolve } = require('node:path');
const { test } = require('node:test');
const { chromium } = require('playwright');

test('published project routes in both languages', async t => {
    const site = resolve(process.argv[2] || 'site');
    const server = spawn('python3', ['-u', '-m', 'http.server', '0', '--bind', '127.0.0.1',
        '--directory', dirname(site)]);
    t.after(() => server.kill());
    const [line] = await once(server.stdout, 'data');
    const port = /port (\d+)/.exec(line.toString())[1];
    const base = `http://127.0.0.1:${port}/${encodeURIComponent(basename(site))}/`;
    const browser = await chromium.launch({ channel: 'chrome' });
    t.after(() => browser.close());
    const page = await browser.newPage();
    const modules = { '01': 'Chapter01/Addition.lean', '03': 'Chapter03/Workshop.lean', '05': 'Chapter05/Workshop.lean' };
    for (const lang of ['ko', 'en']) {
        const title = lang === 'ko' ? 'Lean 4와 컴파일러 검증' : 'Lean 4 and Compiler Verification';
        await page.goto(base);
        assert.ok((await page.locator('h1').innerText()).includes(title));
        await page.click(`a[href="index-${lang}.html"]`);
        assert.ok((await page.title()).includes(title));
        assert.match(await page.locator('main').innerText(), /Toy JAX/);
        for (const number of ['01', '02', '03', '04', '05', '06']) {
            const chapter = `chapter${number}-${lang}.html`;
            await page.click(`a[href="${chapter}"]`);
            assert.equal(await page.locator('html').getAttribute('lang'), lang);
            if (number === '01') {
                const setup = page.locator('p').filter({ has: page.locator('a[href="https://lean-lang.org/install/"]') });
                await setup.locator(`a[href="practice-${lang}.html"]`).click();
                const first = page.locator('a[href="pilot/Chapter01/First.lean"]');
                const file = await page.request.get(new URL(await first.getAttribute('href'), page.url()).href);
                assert.equal(file.status(), 200);
                assert.match(await file.text(), /theorem fiveProof/);
                await page.goBack();
            }
            for (const kind of ['hints', 'solutions']) {
                await page.locator(`a[href^="${kind}${number}-${lang}.html#"]`).first().click();
                assert.equal(await page.locator(':target').count(), 1);
                await page.click(`a[href="${chapter}"]`);
            }
            await page.click('a[href="#feedback"]');
            const panel = page.locator('#feedback');
            if (!(await panel.evaluate(element => element.open))) await panel.locator('summary').click();
            await panel.locator('textarea[name="feedback"]').fill('Chapter feedback');
            await panel.locator('button[type="submit"]').click();
            assert.match(await panel.locator('#feedback-body').inputValue(), /Chapter feedback/);
            await page.click(`a[href="practice-${lang}.html"]`);
            if (modules[number]) {
                const path = 'pilot/' + modules[number];
                const link = page.locator(`a[href="${path}"]`);
                const source = await page.request.get(new URL(await link.getAttribute('href'), page.url()).href);
                assert.equal(source.status(), 200);
                assert.deepEqual(await source.body(), readFileSync(resolve(__dirname, '..', path)));
            }
            const starter = page.locator(`a[href^="pilot/exercises/${number}/"]`).first();
            const response = await page.request.get(new URL(await starter.getAttribute('href'), page.url()).href);
            assert.equal(response.status(), 200);
            assert.match(await response.text(), /import Chapter/);
            await page.goto(new URL(`index-${lang}.html`, base).href);
        }
    }
});
