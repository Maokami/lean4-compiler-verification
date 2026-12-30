"use strict";
var __create = Object.create;
var __defProp = Object.defineProperty;
var __getOwnPropDesc = Object.getOwnPropertyDescriptor;
var __getOwnPropNames = Object.getOwnPropertyNames;
var __getProtoOf = Object.getPrototypeOf;
var __hasOwnProp = Object.prototype.hasOwnProperty;
var __copyProps = (to, from, except, desc) => {
  if (from && typeof from === "object" || typeof from === "function") {
    for (let key of __getOwnPropNames(from))
      if (!__hasOwnProp.call(to, key) && key !== except)
        __defProp(to, key, { get: () => from[key], enumerable: !(desc = __getOwnPropDesc(from, key)) || desc.enumerable });
  }
  return to;
};
var __toESM = (mod, isNodeMode, target) => (target = mod != null ? __create(__getProtoOf(mod)) : {}, __copyProps(
  // If the importer is in node compatibility mode or this is not an ESM
  // file that has been converted to a CommonJS file using a Babel-
  // compatible transform (i.e. "__esModule" has not been set), then set
  // "default" to the CommonJS "module.exports" for node compatibility.
  isNodeMode || !mod || !mod.__esModule ? __defProp(target, "default", { value: mod, enumerable: true }) : target,
  mod
));
var import_strict = __toESM(require("node:assert/strict"));
var import_node_fs = require("node:fs");
var import_node_path = require("node:path");
var import_node_test = require("node:test");
var import_browser = require("./browser.cjs");
const site = (0, import_node_path.resolve)(process.argv[2] || "site");
import_strict.default.ok((0, import_node_fs.existsSync)((0, import_node_path.resolve)(site, "release.json")), `not a built site: ${site}`);
const CHAPTERS = ["00", "01", "02", "03", "04", "05", "06", "07", "08", "09", "10"];
const PARTS = ["part-1", "part-2", "part-3"];
const READING_ORDER = [
  "preface",
  "chapter-00",
  "part-1",
  "chapter-01",
  "chapter-02",
  "chapter-03",
  "chapter-04",
  "chapter-05",
  "part-2",
  "chapter-06",
  "chapter-07",
  "part-3",
  "chapter-08",
  "chapter-09",
  "chapter-10"
];
function isWaitingKo(slug) {
  const koFile = (0, import_node_path.resolve)(site, `ko/${slug}/index.html`);
  return !(0, import_node_fs.existsSync)(koFile) || (0, import_node_fs.readFileSync)(koFile, "utf8").includes('id="original"');
}
const STALE_SLUGS = new Set(READING_ORDER.filter((slug) => isWaitingKo(slug)));
const unitPath = (prefix, slug) => `${prefix && !STALE_SLUGS.has(slug) ? prefix : ""}${slug}/index.html`;
const EDITIONS = [
  { prefix: "", lang: "en", title: "Lean 4 and Compiler Verification" },
  { prefix: "ko/", lang: "ko", title: "Lean 4와 컴파일러 검증" }
];
async function follow(link) {
  const page = link.page();
  const before = page.url();
  await link.click();
  await page.waitForURL((url) => url.href !== before);
  await page.waitForLoadState("load");
}
const relPath = (url) => new URL(url).pathname.replace(/^\/[^/]+\//, "").replace(/(^|\/)$/, "$1index.html");
(0, import_node_test.test)("both editions, every chapter, part intros, practice files and glossary", async (t) => {
  const base = await (0, import_browser.serve)(site, t);
  const browser = await (0, import_browser.launchBrowser)();
  t.after(() => browser.close());
  const { context, outside, errors } = await (0, import_browser.guardedContext)(browser, base);
  const page = await context.newPage();
  for (const edition of EDITIONS) {
    await t.test(`${edition.lang} home`, async () => {
      await page.goto(new URL(edition.prefix, base).href);
      import_strict.default.equal(await page.locator("html").getAttribute("lang"), edition.lang);
      import_strict.default.equal(await page.title(), edition.title);
      for (const slug of READING_ORDER) {
        import_strict.default.ok(
          await page.locator(`a[href="${unitPath(edition.prefix, slug)}"]`).count() > 0,
          slug
        );
      }
      await follow(page.locator("nav.edition-switch a.edition-link"));
      import_strict.default.equal(relPath(page.url()), edition.lang === "en" ? "ko/index.html" : "index.html");
    });
    for (const partSlug of PARTS) {
      await t.test(`${edition.lang} ${partSlug}`, async () => {
        const target = `${edition.prefix}${partSlug}/index.html`;
        await page.goto(new URL(target, base).href);
        import_strict.default.equal(await page.locator("html").getAttribute("lang"), edition.lang);
        if (edition.lang === "ko" && STALE_SLUGS.has(partSlug)) {
          const original = page.locator("a#original");
          import_strict.default.equal(await original.count(), 1);
          return;
        }
        import_strict.default.equal(await page.locator(`h1#${partSlug}`).count(), 1);
        import_strict.default.ok(await page.locator("main .annotated-formula").count() >= 1);
        import_strict.default.ok(await page.locator("main table.tabular").count() >= 2);
      });
    }
    for (const n of CHAPTERS) {
      const slug = `chapter-${n}`;
      await t.test(`${edition.lang} chapter ${n}`, async () => {
        const chapter = `${edition.prefix}${slug}/index.html`;
        await page.goto(new URL(chapter, base).href);
        import_strict.default.equal(await page.locator("html").getAttribute("lang"), edition.lang);
        if (edition.lang === "ko" && STALE_SLUGS.has(slug)) {
          await page.goto("about:blank");
          await page.goto(new URL(`${chapter}#ch${n}`, base).href);
          const original = page.locator("a#original");
          import_strict.default.equal(
            new URL(await original.evaluate((a) => a.href)).hash,
            `#ch${n}`
          );
          await follow(original);
          import_strict.default.equal(relPath(page.url()), `${slug}/index.html`);
          import_strict.default.equal(new URL(page.url()).hash, `#ch${n}`);
          return;
        }
        const strip = (txt) => txt.replace(/🔗/g, "").trim().replace(/^\d+(?:\.\d+)*\.\s*/, "");
        const entries = await page.locator(`a[href^="${edition.prefix}${slug}/#ch${n}"]:not(main a)`).evaluateAll(
          (as) => as.map((a) => [new URL(a.href).hash.slice(1), a.textContent || ""])
        );
        import_strict.default.ok(entries.length > 0, `${chapter}: sidebar sections`);
        for (const [id, title] of entries) {
          const heading = page.locator(`main :is(h1, h2, h3)[id="${id}"]`);
          if (await heading.count() === 0) continue;
          import_strict.default.equal(
            strip(title),
            strip(await heading.first().evaluate((h) => h.textContent || "")),
            `${chapter}: sidebar ${id}`
          );
        }
        const exercises = await page.locator(`main h3[id^="C${n}-"]`).evaluateAll((hs) => hs.map((h) => h.id));
        import_strict.default.ok(exercises.length > 0, `${chapter}: exercises`);
        for (const exercise2 of exercises) {
          const section = page.locator(`section:has(> h3#${exercise2})`);
          import_strict.default.match(await section.innerText(), new RegExp(`exercises/${n}/${exercise2}\\.lean`));
          const hints = section.locator("details.reading-detail");
          if (await hints.count() === 0) {
            import_strict.default.match(await section.innerText(), /^(?:Hint|힌트):/m, `${exercise2}: hint`);
            continue;
          }
          for (const hint of await hints.all()) {
            import_strict.default.equal(
              await hint.evaluate((d) => d.open),
              false,
              `${exercise2}: hint starts folded`
            );
          }
          const first = hints.first();
          await first.locator("summary").click();
          import_strict.default.equal(
            await first.evaluate((d) => d.open),
            true,
            `${exercise2}: hint opens`
          );
          await first.locator("summary").click();
        }
        const exercise = exercises[0];
        await page.locator(`section:has(> h3#${exercise}) a[href$="#sol-${exercise}"]`).first().click();
        await page.waitForURL((url) => url.hash === `#sol-${exercise}`);
        import_strict.default.equal(relPath(page.url()), chapter);
        import_strict.default.ok(await page.locator(`#sol-${exercise}`).isVisible());
        const switchLink = page.locator("nav.edition-switch a.edition-link");
        await page.waitForFunction(
          (h) => new URL(
            document.querySelector("nav.edition-switch a.edition-link").href
          ).hash === h,
          `#sol-${exercise}`,
          { timeout: 5e3 }
        );
        await follow(switchLink);
        import_strict.default.equal(
          relPath(page.url()),
          `${edition.lang === "en" ? "ko/" : ""}${slug}/index.html`
        );
        import_strict.default.equal(new URL(page.url()).hash, `#sol-${exercise}`);
        if (edition.lang === "en" && STALE_SLUGS.has(slug)) {
          import_strict.default.equal(
            new URL(
              await page.locator("a#original").evaluate((a) => a.href)
            ).hash,
            `#sol-${exercise}`
          );
        } else {
          import_strict.default.ok(await page.locator(`#sol-${exercise}`).isVisible());
        }
        await page.goto(new URL(chapter, base).href);
        const orderIndex = READING_ORDER.indexOf(slug);
        for (const [rel, step] of [
          ["prev", -1],
          ["next", 1]
        ]) {
          const targetIdx = orderIndex + step;
          const link = page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first();
          if (targetIdx >= READING_ORDER.length) {
            import_strict.default.equal(await link.count(), 0, `${chapter}: no ${rel}`);
            continue;
          }
          await follow(link);
          import_strict.default.equal(relPath(page.url()), unitPath(edition.prefix, READING_ORDER[targetIdx]));
          await page.goBack();
        }
      });
    }
    await t.test(`${edition.lang} practice page`, async () => {
      await page.goto(new URL(edition.prefix || "index.html", base).href);
      await follow(page.locator(`a[href="${edition.prefix}practice/index.html"]`).first());
      import_strict.default.equal(relPath(page.url()), `${edition.prefix}practice/index.html`);
      const archive = page.locator('a[href="practice.zip"]');
      import_strict.default.equal(await archive.count(), 1);
      const zip = await page.request.get(
        await archive.evaluate((a) => a.href)
      );
      import_strict.default.equal(zip.status(), 200);
      import_strict.default.deepEqual(await zip.body(), (0, import_node_fs.readFileSync)((0, import_node_path.resolve)(site, "practice.zip")));
      const core = await page.locator('a[href="pilot/Chapter01/Core.lean"]').evaluate((a) => a.href);
      import_strict.default.match(await (await page.request.get(core)).text(), /^(?:def|theorem) /m);
      for (const n of CHAPTERS) {
        const starter = page.locator(`a[href^="pilot/exercises/${n}/"]`).first();
        const response = await page.request.get(
          await starter.evaluate((a) => a.href)
        );
        import_strict.default.equal(response.status(), 200);
        import_strict.default.match(await response.text(), /import Chapter/);
      }
    });
  }
  await t.test("bilingual glossary", async () => {
    await page.goto(new URL("chapter-02/index.html", base).href);
    await follow(page.locator('a[href="glossary/index.html"]').first());
    import_strict.default.equal(relPath(page.url()), "glossary/index.html");
    import_strict.default.ok(await page.locator("main table tr").count() > 5);
    import_strict.default.match(await page.locator("main").innerText(), /[가-힣]/);
    if (!isWaitingKo("glossary")) {
      await follow(page.locator("nav.edition-switch a.edition-link"));
      import_strict.default.equal(relPath(page.url()), "ko/glossary/index.html");
      import_strict.default.ok(await page.locator("main table tr").count() > 5);
    }
  });
  await page.close();
  import_strict.default.deepEqual(outside, [], "the site loads nothing from other origins");
  import_strict.default.deepEqual(errors, [], "no console errors or failed local requests");
});
