// Read the built site in Chrome, served below the project path as on GitHub Pages.
// Usage: NODE_PATH=<dir with playwright> node tests/test_release_browser.cjs SITE
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { test } from 'node:test';
import type { PlaywrightLocator } from 'playwright';
import { guardedContext, launchBrowser, serve } from './browser.ts';

const site = resolve(process.argv[2] || 'site');
assert.ok(existsSync(resolve(site, 'release.json')), `not a built site: ${site}`);

const CHAPTERS = ['00', '01', '02', '03', '04', '05', '06', '07', '08', '09', '10'];
const PARTS = ['part-1', 'part-2', 'part-3'];
const READING_ORDER = [
  'preface',
  'chapter-00',
  'part-1',
  'chapter-01',
  'chapter-02',
  'chapter-03',
  'chapter-04',
  'chapter-05',
  'part-2',
  'chapter-06',
  'chapter-07',
  'part-3',
  'chapter-08',
  'chapter-09',
  'chapter-10',
];

function isWaitingKo(slug: string): boolean {
  const koFile = resolve(site, `ko/${slug}/index.html`);
  return !existsSync(koFile) || readFileSync(koFile, 'utf8').includes('id="original"');
}

const STALE_SLUGS = new Set(READING_ORDER.filter((slug) => isWaitingKo(slug)));
const unitPath = (prefix: string, slug: string): string =>
  `${prefix && !STALE_SLUGS.has(slug) ? prefix : ''}${slug}/index.html`;

const EDITIONS = [
  { prefix: '', lang: 'en', title: 'Lean 4 and Compiler Verification' },
  { prefix: 'ko/', lang: 'ko', title: 'Lean 4와 컴파일러 검증' },
] as const;

async function follow(link: PlaywrightLocator): Promise<void> {
  const page = link.page();
  const before = page.url();
  await link.click();
  await page.waitForURL((url: URL) => url.href !== before);
  await page.waitForLoadState('load');
}

const relPath = (url: string): string =>
  new URL(url).pathname.replace(/^\/[^/]+\//, '').replace(/(^|\/)$/, '$1index.html');

test('both editions, every chapter, part intros, practice files and glossary', async (t) => {
  const base = await serve(site, t);
  const browser = await launchBrowser();
  t.after(() => browser.close());
  const { context, outside, errors } = await guardedContext(browser, base);
  const page = await context.newPage();

  for (const edition of EDITIONS) {
    await t.test(`${edition.lang} home`, async () => {
      await page.goto(new URL(edition.prefix, base).href);
      assert.equal(await page.locator('html').getAttribute('lang'), edition.lang);
      assert.equal(await page.title(), edition.title);
      for (const slug of READING_ORDER) {
        assert.ok(
          (await page.locator(`a[href="${unitPath(edition.prefix, slug)}"]`).count()) > 0,
          slug,
        );
      }
      await follow(page.locator('nav.edition-switch a.edition-link'));
      assert.equal(relPath(page.url()), edition.lang === 'en' ? 'ko/index.html' : 'index.html');
    });

    for (const partSlug of PARTS) {
      await t.test(`${edition.lang} ${partSlug}`, async () => {
        const target = `${edition.prefix}${partSlug}/index.html`;
        await page.goto(new URL(target, base).href);
        assert.equal(await page.locator('html').getAttribute('lang'), edition.lang);
        if (edition.lang === 'ko' && STALE_SLUGS.has(partSlug)) {
          const original = page.locator('a#original');
          assert.equal(await original.count(), 1);
          return;
        }
        assert.equal(await page.locator(`h1#${partSlug}`).count(), 1);
        assert.ok((await page.locator('main .annotated-formula').count()) >= 1);
        assert.ok((await page.locator('main table.tabular').count()) >= 2);
      });
    }

    for (const n of CHAPTERS) {
      const slug = `chapter-${n}`;
      await t.test(`${edition.lang} chapter ${n}`, async () => {
        const chapter = `${edition.prefix}${slug}/index.html`;
        await page.goto(new URL(chapter, base).href);
        assert.equal(await page.locator('html').getAttribute('lang'), edition.lang);
        if (edition.lang === 'ko' && STALE_SLUGS.has(slug)) {
          await page.goto('about:blank');
          await page.goto(new URL(`${chapter}#ch${n}`, base).href);
          const original = page.locator('a#original');
          assert.equal(
            new URL(await original.evaluate((a: HTMLAnchorElement) => a.href)).hash,
            `#ch${n}`,
          );
          await follow(original);
          assert.equal(relPath(page.url()), `${slug}/index.html`);
          assert.equal(new URL(page.url()).hash, `#ch${n}`);
          return;
        }

        const strip = (txt: string): string =>
          txt.replace(/🔗/g, '').trim().replace(/^\d+(?:\.\d+)*\.\s*/, '');
        const entries = await page
          .locator(`a[href^="${edition.prefix}${slug}/#ch${n}"]:not(main a)`)
          .evaluateAll((as: HTMLAnchorElement[]) =>
            as.map((a) => [new URL(a.href).hash.slice(1), a.textContent || ''] as const),
          );
        assert.ok(entries.length > 0, `${chapter}: sidebar sections`);
        for (const [id, title] of entries) {
          const heading = page.locator(`main :is(h1, h2, h3)[id="${id}"]`);
          if ((await heading.count()) === 0) continue;
          assert.equal(
            strip(title),
            strip(await heading.first().evaluate((h: HTMLElement) => h.textContent || '')),
            `${chapter}: sidebar ${id}`,
          );
        }

        const exercises = await page
          .locator(`main h3[id^="C${n}-"]`)
          .evaluateAll((hs: HTMLElement[]) => hs.map((h) => h.id));
        assert.ok(exercises.length > 0, `${chapter}: exercises`);

        for (const exercise of exercises) {
          const section = page.locator(`section:has(> h3#${exercise})`);
          assert.match(await section.innerText(), new RegExp(`exercises/${n}/${exercise}\\.lean`));
          const hints = section.locator('details.reading-detail');
          if ((await hints.count()) === 0) {
            assert.match(await section.innerText(), /^(?:Hint|힌트):/m, `${exercise}: hint`);
            continue;
          }
          for (const hint of await hints.all()) {
            assert.equal(
              await hint.evaluate((d: HTMLDetailsElement) => d.open),
              false,
              `${exercise}: hint starts folded`,
            );
          }
          const first = hints.first();
          await first.locator('summary').click();
          assert.equal(
            await first.evaluate((d: HTMLDetailsElement) => d.open),
            true,
            `${exercise}: hint opens`,
          );
          await first.locator('summary').click();
        }

        // Solution link lands on its heading and edition switch keeps the place.
        const exercise = exercises[0];
        await page
          .locator(`section:has(> h3#${exercise}) a[href$="#sol-${exercise}"]`)
          .first()
          .click();
        await page.waitForURL((url: URL) => url.hash === `#sol-${exercise}`);
        assert.equal(relPath(page.url()), chapter);
        assert.ok(await page.locator(`#sol-${exercise}`).isVisible());
        const switchLink = page.locator('nav.edition-switch a.edition-link');
        await page.waitForFunction(
          (h: string) =>
            new URL(
              (document.querySelector('nav.edition-switch a.edition-link') as HTMLAnchorElement)
                .href,
            ).hash === h,
          `#sol-${exercise}`,
          { timeout: 5000 },
        );
        await follow(switchLink);
        assert.equal(
          relPath(page.url()),
          `${edition.lang === 'en' ? 'ko/' : ''}${slug}/index.html`,
        );
        assert.equal(new URL(page.url()).hash, `#sol-${exercise}`);
        if (edition.lang === 'en' && STALE_SLUGS.has(slug)) {
          assert.equal(
            new URL(
              await page.locator('a#original').evaluate((a: HTMLAnchorElement) => a.href),
            ).hash,
            `#sol-${exercise}`,
          );
        } else {
          assert.ok(await page.locator(`#sol-${exercise}`).isVisible());
        }

        // Previous and next links in reading order (including part introductions).
        await page.goto(new URL(chapter, base).href);
        const orderIndex = READING_ORDER.indexOf(slug);
        for (const [rel, step] of [
          ['prev', -1],
          ['next', 1],
        ] as const) {
          const targetIdx = orderIndex + step;
          const link = page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first();
          if (targetIdx >= READING_ORDER.length) {
            assert.equal(await link.count(), 0, `${chapter}: no ${rel}`);
            continue;
          }
          await follow(link);
          assert.equal(relPath(page.url()), unitPath(edition.prefix, READING_ORDER[targetIdx]));
          await page.goBack();
        }
      });
    }

    await t.test(`${edition.lang} practice page`, async () => {
      await page.goto(new URL(edition.prefix || 'index.html', base).href);
      await follow(page.locator(`a[href="${edition.prefix}practice/index.html"]`).first());
      assert.equal(relPath(page.url()), `${edition.prefix}practice/index.html`);
      const archive = page.locator('a[href="practice.zip"]');
      assert.equal(await archive.count(), 1);
      const zip = await page.request.get(
        await archive.evaluate((a: HTMLAnchorElement) => a.href),
      );
      assert.equal(zip.status(), 200);
      assert.deepEqual(await zip.body(), readFileSync(resolve(site, 'practice.zip')));
      const core = await page
        .locator('a[href="pilot/Chapter01/Core.lean"]')
        .evaluate((a: HTMLAnchorElement) => a.href);
      assert.match(await (await page.request.get(core)).text(), /^(?:def|theorem) /m);
      for (const n of CHAPTERS) {
        const starter = page.locator(`a[href^="pilot/exercises/${n}/"]`).first();
        const response = await page.request.get(
          await starter.evaluate((a: HTMLAnchorElement) => a.href),
        );
        assert.equal(response.status(), 200);
        assert.match(await response.text(), /import Chapter/);
      }
    });
  }

  await t.test('bilingual glossary', async () => {
    await page.goto(new URL('chapter-02/index.html', base).href);
    await follow(page.locator('a[href="glossary/index.html"]').first());
    assert.equal(relPath(page.url()), 'glossary/index.html');
    assert.ok((await page.locator('main table tr').count()) > 5);
    assert.match(await page.locator('main').innerText(), /[가-힣]/);
    if (!isWaitingKo('glossary')) {
      await follow(page.locator('nav.edition-switch a.edition-link'));
      assert.equal(relPath(page.url()), 'ko/glossary/index.html');
      assert.ok((await page.locator('main table tr').count()) > 5);
    }
  });

  await page.close();
  assert.deepEqual(outside, [], 'the site loads nothing from other origins');
  assert.deepEqual(errors, [], 'no console errors or failed local requests');
});
