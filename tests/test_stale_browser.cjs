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
var import_node_child_process = require("node:child_process");
var import_node_fs = require("node:fs");
var import_node_path = require("node:path");
var import_node_test = require("node:test");
var import_browser = require("./browser.cjs");
const site = (0, import_node_path.resolve)(process.argv[2] || "site");
import_strict.default.ok((0, import_node_fs.existsSync)((0, import_node_path.resolve)(site, "release.json")), `not a built site: ${site}`);
async function follow(link) {
  const page = link.page();
  const before = page.url();
  await link.click();
  await page.waitForURL((url) => url.href !== before);
  await page.waitForLoadState("load");
}
const relPath = (url) => new URL(url).pathname.replace(/^\/[^/]+\//, "").replace(/(^|\/)$/, "$1index.html");
const CHAPTERS = ["00", "01", "02", "03", "04", "05", "06", "07", "08", "09", "10"];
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
const CURRENT = JSON.parse(
  (0, import_node_child_process.execFileSync)("python3", [(0, import_node_path.join)(__dirname, "site_states.py"), site], { encoding: "utf8" })
).map((n) => String(n).padStart(2, "0"));
const STALE = CHAPTERS.filter((n) => !CURRENT.includes(n));
import_strict.default.ok(STALE.length > 0, "build the site with tests/english_only_site.py");
function isCurrentKoSlug(slug) {
  const koFile = (0, import_node_path.resolve)(site, `ko/${slug}/index.html`);
  return (0, import_node_fs.existsSync)(koFile) && !(0, import_node_fs.readFileSync)(koFile, "utf8").includes('id="original"');
}
const firstSolution = (chapter) => {
  const m = (0, import_node_fs.readFileSync)((0, import_node_path.resolve)(site, `chapter-${chapter}/index.html`), "utf8").match(
    new RegExp(`id="sol-(C${chapter}-[A-Z]+)"`)
  );
  if (!m) throw new Error(`Missing solution in chapter-${chapter}`);
  return m[1];
};
function neighbours(n) {
  const idx = READING_ORDER.indexOf(`chapter-${n}`);
  const candidates = [
    [idx - 1, "next"],
    [idx + 1, "prev"]
  ];
  return candidates.filter(([i]) => i >= 0 && i < READING_ORDER.length).map(([i, rel]) => [READING_ORDER[i], rel]).filter(([slug]) => isCurrentKoSlug(slug));
}
(0, import_node_test.test)(
  `stale translations (chapters ${STALE.join(", ")}) keep the reader on the same passage in both directions`,
  async (t) => {
    const base = await (0, import_browser.serve)(site, t);
    const browser = await (0, import_browser.launchBrowser)();
    t.after(() => browser.close());
    const { context, outside, errors } = await (0, import_browser.guardedContext)(browser, base);
    const page = await context.newPage();
    for (const n of STALE) {
      const exercise = firstSolution(n);
      await t.test(
        `English chapter ${n} switches to the waiting page with its fragment`,
        async () => {
          await page.goto(new URL(`chapter-${n}/index.html`, base).href);
          await page.locator(`section:has(> h3#${exercise}) a[href$="#sol-${exercise}"]`).first().click();
          await page.waitForURL((url) => url.hash === `#sol-${exercise}`);
          const switchLink = page.locator("nav.edition-switch a.edition-link");
          import_strict.default.match(await switchLink.innerText(), /번역 (갱신 )?대기/);
          await page.waitForFunction(
            (h) => new URL(
              document.querySelector("nav.edition-switch a.edition-link").href
            ).hash === h,
            `#sol-${exercise}`,
            { timeout: 5e3 }
          );
          await follow(switchLink);
          import_strict.default.equal(relPath(page.url()), `ko/chapter-${n}/index.html`);
          import_strict.default.equal(new URL(page.url()).hash, `#sol-${exercise}`);
          import_strict.default.equal(await page.locator("html").getAttribute("lang"), "ko");
          import_strict.default.match(await page.locator("h1").innerText(), /번역 (갱신 )?대기/);
          await follow(page.locator("a#original"));
          import_strict.default.equal(relPath(page.url()), `chapter-${n}/index.html`);
          import_strict.default.equal(new URL(page.url()).hash, `#sol-${exercise}`);
          import_strict.default.ok(await page.locator(`#sol-${exercise}`).isVisible());
        }
      );
      await t.test(`the waiting page ${n} also leads to the Korean contents`, async () => {
        await page.goto(new URL(`ko/chapter-${n}/index.html`, base).href);
        await follow(page.locator('a[href="../index.html"]'));
        import_strict.default.equal(relPath(page.url()), "ko/index.html");
      });
      await t.test(
        `Korean contents and current neighbours open the English chapter ${n}`,
        async () => {
          await page.goto(new URL("ko/index.html", base).href);
          const row = page.locator(`a:has(span.meeting-no:text-is("${Number(n)}장"))`).first();
          import_strict.default.equal(await row.locator("span[lang]").getAttribute("lang"), "en");
          await follow(row);
          import_strict.default.equal(relPath(page.url()), `chapter-${n}/index.html`);
          for (const [neighborSlug, rel] of neighbours(n)) {
            const from = `ko/${neighborSlug}/index.html`;
            await page.goto(new URL(from, base).href);
            await follow(page.locator(`nav.prev-next-buttons a[rel="${rel}"]`).first());
            import_strict.default.equal(relPath(page.url()), `chapter-${n}/index.html`, from);
          }
        }
      );
    }
    await t.test(
      "current Korean chapters still switch to their own pages",
      { skip: CURRENT.length === 0 && "every Korean chapter waits" },
      async () => {
        const c = CURRENT[0];
        const solution = firstSolution(c);
        await page.goto(new URL(`chapter-${c}/index.html#sol-${solution}`, base).href);
        await follow(page.locator("nav.edition-switch a.edition-link"));
        import_strict.default.equal(relPath(page.url()), `ko/chapter-${c}/index.html`);
        import_strict.default.equal(new URL(page.url()).hash, `#sol-${solution}`);
      }
    );
    import_strict.default.deepEqual(outside, [], "no external requests");
    import_strict.default.deepEqual(errors, [], "no page errors");
  }
);
