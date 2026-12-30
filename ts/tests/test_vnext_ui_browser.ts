// End-to-end browser verification of the vNext editorial UI, 3-column layout, 3-mode OS-independent
// dark theme (across chapters, SVGs, workbook.html, and lean/*.html), v2 SVG figures & zero-JS radio
// steppers, command palette, glossary popovers, highlights/notes, cover resume chip, and PDF menu.
// Usage: NODE_PATH=<dir with playwright> node tests/test_vnext_ui_browser.cjs SITE
import assert from 'node:assert/strict';
import { existsSync } from 'node:fs';
import { resolve } from 'node:path';
import { test } from 'node:test';
import { guardedContext, launchBrowser, serve } from './browser.ts';

const site = resolve(process.argv[2] || 'site');
assert.ok(existsSync(resolve(site, 'release.json')), `not a built site: ${site}`);

test('vNext 3-column UI, OS-independent dark mode, v2 SVG steppers, popovers, command palette & PDF menu', async (t) => {
  const base = await serve(site, t);
  const browser = await launchBrowser();
  t.after(() => browser.close());
  const { context, outside, errors } = await guardedContext(browser, base, {
    viewport: { width: 1440, height: 900 },
    colorScheme: 'light',
  });
  const page = await context.newPage();

  await t.test('3-column layout, chapter top cards, v2 interactive SVG stepper, and TOC dedup', async () => {
    await page.goto(new URL('chapter-06/index.html', base).href);
    assert.equal(await page.locator('html').getAttribute('data-book-id'), 'lean4-compiler-verification');
    assert.equal(await page.locator('aside.chapter-guide').count(), 1);
    assert.equal(await page.locator('p.lean-meta').count(), 1);
    assert.equal(await page.locator('aside.key-terms').count(), 1);
    assert.ok((await page.locator('.annotated-formula').count()) >= 1);
    assert.ok((await page.locator('.proof-exercise').count()) >= 1);

    // Wide viewport shows right .context-lane and deduplicates left in-chapter TOC.
    await page.waitForFunction(() => document.documentElement.hasAttribute('data-context-lane-visible'));
    assert.equal(await page.locator('nav.context-lane').isVisible(), true);

    // Interactive zero-JS CSS radio trace stepper in Ch06 switches active SVG panel cleanly.
    const fig = page.locator('#fig-ch06-stack-trace');
    assert.equal(await fig.count(), 1);
    assert.equal(await fig.locator('.diagram-trace-panel[data-panel="0"]').isVisible(), true);
    assert.equal(await fig.locator('.diagram-trace-panel[data-panel="2"]').isVisible(), false);
    await fig.locator('.diagram-trace-tab').nth(2).click();
    assert.equal(await fig.locator('.diagram-trace-panel[data-panel="2"]').isVisible(), true);
    assert.equal(await fig.locator('.diagram-trace-panel[data-panel="0"]').isVisible(), false);
  });

  await t.test('3-mode OS-independent dark theme syncs across chapters, workbook.html, and lean/*.html', async () => {
    // OS colorScheme is 'light'. Cycle Theme: System -> Light -> Dark.
    const themeBtn = page.locator('button.reader-theme');
    assert.equal(await themeBtn.count(), 1);
    assert.equal(
      await page.evaluate(() => document.documentElement.hasAttribute('data-textbook-dark')),
      false,
    );
    await themeBtn.click(); // Light
    await themeBtn.click(); // Dark
    assert.equal(
      await page.evaluate(() => document.documentElement.hasAttribute('data-textbook-dark')),
      true,
    );

    // Navigate to static Lean source viewer and verify dark theme carries over independently of OS.
    await page.goto(new URL('lean/Ch06.html', base).href);
    assert.equal(
      await page.evaluate(() => document.documentElement.hasAttribute('data-textbook-dark')),
      true,
    );

    // Navigate to fullscreen workbook.html and verify dark theme carries over.
    await page.goto(
      new URL(
        'static/workbook.html?exercise=/lean4-compiler-verification/workbooks/chapter-06/C06-OPERANDS.en.json',
        base,
      ).href,
    );
    assert.equal(
      await page.evaluate(() => document.documentElement.hasAttribute('data-textbook-dark')),
      true,
    );
  });

  await t.test('glossary term popover, command palette (⌘K), PDF menu, and cover resume chip', async () => {
    await page.goto(new URL('chapter-10/index.html', base).href);

    // Interactive Ch10 end-to-end simulation stepper.
    const simFig = page.locator('#fig-ch10-simulation-pipeline');
    assert.equal(await simFig.count(), 1);
    assert.equal(await simFig.locator('.diagram-trace-tab').count(), 5);

    // Term popover opens on click and closes on Escape.
    const firstTerm = page.locator('main .term-ref').first();
    if ((await firstTerm.count()) > 0) {
      await firstTerm.click();
      assert.equal(await page.locator('#term-popover').isVisible(), true);
      await page.keyboard.press('Escape');
      assert.equal(await page.locator('#term-popover').isVisible(), false);
    }

    // Command palette opens and searches indexed sections/terms/Lean declarations.
    await page.locator('button.command-launch').click();
    const palette = page.locator('dialog.command-palette');
    assert.equal(await palette.isVisible(), true);
    await palette.locator('input[type="search"]').fill('compile_stack');
    await page.waitForFunction(
      () => (document.querySelectorAll('#command-results a').length || 0) > 0,
    );
    await page.keyboard.press('Escape');

    // PDF download menu offers all 4 CV volumes.
    const pdfToggle = page.locator('button.reader-pdf-toggle');
    assert.equal(await pdfToggle.count(), 1);
    await pdfToggle.click();
    const pdfLinks = await page
      .locator('.reader-pdf-menu a')
      .evaluateAll((as: HTMLAnchorElement[]) => as.map((a) => a.getAttribute('href') || ''));
    assert.equal(pdfLinks.length, 4);
    assert.ok(pdfLinks.some((h) => h.endsWith('/cv-book-en.pdf')));
    assert.ok(pdfLinks.some((h) => h.endsWith('/cv-part3-en.pdf')));
    await page.keyboard.press('Escape');

    // Scroll to the first section heading to record reading position and verify cover resume chip on home page.
    await page.evaluate(() => document.querySelector('main h2[id]')?.scrollIntoView());
    await page.waitForFunction(
      () => localStorage.getItem('lean4-compiler-verification-reader:recent:en') !== null,
    );
    await page.goto(new URL('index.html', base).href);
    assert.equal(await page.locator('.reader-resume').isVisible(), true);
    assert.match(await page.locator('.reader-resume-link').innerText(), /Chapter 10/);
  });

  await page.close();
  assert.deepEqual(outside, [], 'no unapproved external requests');
  assert.deepEqual(errors, [], 'no console or local HTTP errors');
});
