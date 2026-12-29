// Read a site whose Korean translation of some chapter waits for an English update, as after merging an
// English-only change. Build it with python3 tests/english_only_site.py SITE.
// Usage: NODE_PATH=<dir with playwright> node tests/test_stale_browser.cjs SITE
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import type { PlaywrightLocator } from 'playwright';
import { guardedContext, launchBrowser, serve } from './browser.ts';

const site = resolve(process.argv[2] || 'site');
assert.ok(existsSync(resolve(site, 'release.json')), `not a built site: ${site}`);

async function follow(link: PlaywrightLocator): Promise<void> {
  const page = link.page();
  const before = page.url();
  await link.click();
  await page.waitForURL((url: URL) => url.href !== before);
  await page.waitForLoadState('load');
}

const relPath = (url: string): string =>
  new URL(url).pathname.replace(/^\/[^/]+\//, '').replace(/(^|\/)$/, '$1index.html');

const CHAPTERS = ['00', '01', '02', '03', '04', '05', '06', '07', '08', '09', '10'];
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

const CURRENT: string[] = (
  JSON.parse(
    execFileSync('python3', [join(__dirname, 'site_states.py'), site], { encoding: 'utf8' }),
  ) as number[]
).map((n) => String(n).padStart(2, '0'));

const STALE = CHAPTERS.filter((n) => !CURRENT.includes(n));
assert.ok(STALE.length > 0, 'build the site with tests/english_only_site.py');

function isCurrentKoSlug(slug: string): boolean {
  const koFile = resolve(site, `ko/${slug}/index.html`);
  return existsSync(koFile) && !readFileSync(koFile, 'utf8').includes('id="original"');
}

const firstSolution = (chapter: string): string => {
  const m = readFileSync(resolve(site, `chapter-${chapter}/index.html`), 'utf8').match(
    new RegExp(`id="sol-(C${chapter}-[A-Z]+)"`),
  );
  if (!m) throw new Error(`Missing solution in chapter-${chapter}`);
  return m[1];
};

// Korean neighbours in reading order that are currently published in Korean.
function neighbours(n: string): Array<[slug: string, rel: 'prev' | 'next']> {
  const idx = READING_ORDER.indexOf(`chapter-${n}`);
  const candidates: Array<[number, 'prev' | 'next']> = [
    [idx - 1, 'next'],
    [idx + 1, 'prev'],
  ];
  return candidates
    .filter(([i]) => i >= 0 && i < READING_ORDER.length)
    .map(([i, rel]): [string, 'prev' | 'next'] => [READING_ORDER[i], rel])
    .filter(([slug]) => isCurrentKoSlug(slug));
}

test(
  `stale translations (chapters ${STALE.join(', ')}) keep the reader on the same passage in both directions`,
  async (t) => {
    const base = await serve(site, t);
    const browser = await launchBrowser();
    t.after(() => browser.close());
    const { context, outside, errors } = await guardedContext(browser, base);
    const page = await context.newPage();

    for (const n of STALE) {
      const exercise = firstSolution(n);
      await t.test(
        `English chapter ${n} switches to the waiting page with its fragment`,
        async () => {
          await page.goto(new URL(`chapter-${n}/index.html`, base).href);
          await page
            .locator(`section:has(> h3#${exercise}) a[href$="#sol-${exercise}"]`)
            .first()
            .click();
          await page.waitForURL((url: URL) => url.hash === `#sol-${exercise}`);
          const switchLink = page.locator('nav.edition-switch a.edition-link');
          assert.match(await switchLink.innerText(), /번역 (갱신 )?대기/);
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
          assert.equal(relPath(page.url()), `ko/chapter-${n}/index.html`);
          assert.equal(new URL(page.url()).hash, `#sol-${exercise}`);
          assert.equal(await page.locator('html').getAttribute('lang'), 'ko');
          assert.match(await page.locator('h1').innerText(), /번역 (갱신 )?대기/);

          await follow(page.locator('a#original'));
          assert.equal(relPath(page.url()), `chapter-${n}/index.html`);
          assert.equal(new URL(page.url()).hash, `#sol-${exercise}`);
          assert.ok(await page.locator(`#sol-${exercise}`).isVisible());
        },
      );

      await t.test(`the waiting page ${n} also leads to the Korean contents`, async () => {
        await page.goto(new URL(`ko/chapter-${n}/index.html`, base).href);
        await follow(page.locator('a[href="../index.html"]'));
        assert.equal(relPath(page.url()), 'ko/index.html');
      });

      await t.test(
        `Korean contents and current neighbours open the English chapter ${n}`,
        async () => {
          await page.goto(new URL('ko/index.html', base).href);
          const row = page
            .locator(`a:has(span.meeting-no:text-is("${Number(n)}장"))`)
            .first();
          assert.equal(await row.locator('span[lang]').getAttribute('lang'), 'en');
          await follow(row);
          assert.equal(relPath(page.url()), `chapter-${n}/index.html`);
          for (const [neighborSlug, rel] of neighbours(n)) {
            const from = `ko/${neighborSlug}/index.html`;
            await page.goto(new URL(from, base).href);
            await follow(page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first());
            assert.equal(relPath(page.url()), `chapter-${n}/index.html`, from);
          }
        },
      );
    }

    await t.test(
      'current Korean chapters still switch to their own pages',
      { skip: CURRENT.length === 0 && 'every Korean chapter waits' },
      async () => {
        const c = CURRENT[0];
        const solution = firstSolution(c);
        await page.goto(new URL(`chapter-${c}/index.html#sol-${solution}`, base).href);
        await follow(page.locator('nav.edition-switch a.edition-link'));
        assert.equal(relPath(page.url()), `ko/chapter-${c}/index.html`);
        assert.equal(new URL(page.url()).hash, `#sol-${solution}`);
      },
    );

    assert.deepEqual(outside, [], 'no external requests');
    assert.deepEqual(errors, [], 'no page errors');
  },
);
