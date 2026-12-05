const assert = require('node:assert/strict');
const { join, resolve } = require('node:path');
const { after, before, test } = require('node:test');
const { pathToFileURL } = require('node:url');
const { chromium } = require('playwright');

const render = process.env.PILOT_RENDER_DIR ?? resolve(__dirname, '../pilot/render');
const issues = 'https://github.com/Maokami/learning-lean4-by-verifying-a-compiler/issues';
const correction = issues + '/new?template=correction.md';
const languages = ['ko', 'en'];
let browser;

before(async () => { browser = await chromium.launch({ channel: 'chrome' }); });
after(async () => { await browser?.close(); });

function chapterURL(file) {
    return pathToFileURL(join(render, file)).href;
}

async function paste(page, field, value) {
    await page.evaluate(text => navigator.clipboard.writeText(text), value);
    await field.fill('');
    await field.focus();
    await page.keyboard.press('Control+v');
}

for (const mobile of [false, true]) {
    test(`${mobile ? 'mobile' : 'desktop'} preserves the full draft across private GitHub tabs`, async t => {
        const context = await browser.newContext({
            viewport: { width: mobile ? 390 : 1280, height: 844 },
            isMobile: mobile,
            hasTouch: mobile,
            permissions: ['clipboard-read', 'clipboard-write'],
        });
        t.after(() => context.close());
        const requests = [];
        await context.route(/^https?:\/\//, async route => {
            const request = route.request();
            requests.push({ url: request.url(), method: request.method(), referrer: request.headers().referer });
            await route.fulfill({ status: 404, contentType: 'text/plain', body: 'Access denied' });
        });
        const page = await context.newPage();
        const activate = locator => mobile ? locator.tap() : locator.click();
        const field = page.locator('#feedback textarea[name="feedback"]');
        const body = page.locator('#feedback-body');
        const status = page.locator('#feedback-status');
        const prefix = '    #check Nat  \n\n';
        const suffix = '끝Z  \n\n';
        const feedback = prefix + 'a'.repeat(8001 - prefix.length - suffix.length) + suffix;

        for (const chapter of ['01', '02', '03', '04', '05', '06']) {
            for (const lang of languages) {
                const file = `chapter${chapter}-${lang}.html`;
                await page.goto(chapterURL(file));
                await activate(page.locator('a[href="#feedback"]'));
                const panel = page.locator('#feedback');
                if (await panel.getAttribute('open') === null) await activate(panel.locator('summary'));
                const chapterTab = page.url();
                const requestCount = requests.length;
                assert.equal(await page.evaluate(() => matchMedia('(pointer: coarse)').matches), mobile);
                if (chapter === '01') {
                    for (const length of [7999, 8000]) {
                        await paste(page, field, 'a'.repeat(length - 1) + 'Z');
                        assert.equal((await field.inputValue()).length, length, file);
                        assert.ok((await field.inputValue()).endsWith('Z'), file);
                    }
                }
                await paste(page, field, feedback);
                assert.ok(await field.inputValue() === feedback, `${file}: paste must preserve all 8001 characters`);
                await activate(panel.locator('button[type="submit"]'));
                const copied = await status.getAttribute('data-copied');
                await status.filter({ hasText: copied }).waitFor();
                const expected = [
                    '## 본문 위치', '', `pilot/render/${file}`, '',
                    '## 수정 제안과 근거', '', feedback, '',
                    '## 확인한 커밋', '', '—',
                ].join('\n');
                assert.ok(await body.inputValue() === expected, `${file}: issue body must preserve exact Markdown`);
                assert.ok(await page.evaluate(() => navigator.clipboard.readText()) === expected,
                    `${file}: clipboard must preserve exact Markdown`);
                assert.equal(requests.length, requestCount, `${file}: writing and copying stay local`);
                assert.ok(await field.evaluate(element => element.getBoundingClientRect().right <= innerWidth), file);

                for (const url of [correction, issues]) {
                    const [destination] = await Promise.all([
                        page.waitForEvent('popup', { timeout: 5000 }),
                        activate(panel.locator(`a[href="${url}"]`)),
                    ]);
                    await destination.waitForLoadState();
                    assert.equal(destination.url(), url);
                    assert.equal(await destination.locator('body').textContent(), 'Access denied');
                    assert.equal(await destination.evaluate(() => window.opener), null);
                    await destination.close();
                    await page.bringToFront();
                    assert.equal(page.url(), chapterTab);
                    assert.ok(await field.inputValue() === feedback, `${file}: original text remains after returning`);
                    assert.ok(await body.inputValue() === expected, `${file}: draft remains after returning`);
                    assert.equal(await status.innerText(), copied);
                }
                assert.deepEqual(requests.slice(requestCount), [correction, issues].map(url => ({
                    url, method: 'GET', referrer: undefined,
                })));
            }
        }
    });
}

for (const [lang, direct, draft] of [
    ['ko', 'GitHub 양식에서 제목과 본문을 직접 작성', '초안'],
    ['en', 'Write the title and body directly in the GitHub form', 'draft'],
]) {
    test(`${lang} directs readers to write in GitHub with JavaScript disabled`, async t => {
        const context = await browser.newContext({ javaScriptEnabled: false });
        t.after(() => context.close());
        const page = await context.newPage();
        await page.goto(chapterURL(`chapter01-${lang}.html`));
        const panel = page.locator('#feedback');
        await panel.locator('summary').click();
        assert.equal(await panel.locator('form').isVisible(), false);
        assert.equal(await panel.locator(`a[href="${correction}"]`).isVisible(), true);
        const instructions = await panel.innerText();
        assert.ok(instructions.includes(direct), instructions);
        assert.ok(!instructions.toLowerCase().includes(draft), instructions);
    });
}

test('clipboard refusal keeps the manual draft visible and a retry copies it intact', async t => {
    const context = await browser.newContext({ permissions: ['clipboard-read', 'clipboard-write'] });
    t.after(() => context.close());
    const page = await context.newPage();
    await page.goto(chapterURL('chapter01-ko.html'));
    const panel = page.locator('#feedback');
    await panel.locator('summary').click();
    const field = panel.locator('textarea[name="feedback"]');
    const feedback = '    #check Nat  \n\n전치 확인  ';
    await paste(page, field, feedback);
    await page.evaluate(() => {
        const clipboard = navigator.clipboard;
        const write = clipboard.writeText.bind(clipboard);
        clipboard.writeText = async () => {
            clipboard.writeText = write;
            throw new DOMException('Copy refused', 'NotAllowedError');
        };
    });
    const copy = panel.locator('button[type="submit"]');
    const status = panel.locator('#feedback-status');
    const body = panel.locator('#feedback-body');
    await copy.click();
    await status.filter({ hasText: await status.getAttribute('data-manual') }).waitFor();
    assert.equal(await body.isVisible(), true);
    const expected = [
        '## 본문 위치', '', 'pilot/render/chapter01-ko.html', '',
        '## 수정 제안과 근거', '', feedback, '',
        '## 확인한 커밋', '', '—',
    ].join('\n');
    assert.equal(await body.inputValue(), expected);
    await copy.click();
    await status.filter({ hasText: await status.getAttribute('data-copied') }).waitFor();
    assert.equal(await body.inputValue(), expected);
    assert.equal(await page.evaluate(() => navigator.clipboard.readText()), expected);
});
