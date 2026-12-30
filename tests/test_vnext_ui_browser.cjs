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
(0, import_node_test.test)("vNext 3-column UI, OS-independent dark mode, v2 SVG steppers, popovers, command palette & PDF menu", async (t) => {
  const base = await (0, import_browser.serve)(site, t);
  const browser = await (0, import_browser.launchBrowser)();
  t.after(() => browser.close());
  const { context, outside, errors } = await (0, import_browser.guardedContext)(browser, base, {
    viewport: { width: 1440, height: 900 },
    colorScheme: "light"
  });
  const page = await context.newPage();
  await t.test("3-column layout, chapter top cards, v2 interactive SVG stepper, and TOC dedup", async () => {
    await page.goto(new URL("chapter-06/index.html", base).href);
    import_strict.default.equal(await page.locator("html").getAttribute("data-book-id"), "lean4-compiler-verification");
    import_strict.default.equal(await page.locator("aside.chapter-guide").count(), 1);
    import_strict.default.equal(await page.locator("p.lean-meta").count(), 1);
    import_strict.default.equal(await page.locator("aside.key-terms").count(), 1);
    import_strict.default.ok(await page.locator(".annotated-formula").count() >= 1);
    import_strict.default.ok(await page.locator(".proof-exercise").count() >= 1);
    await page.waitForFunction(() => document.documentElement.hasAttribute("data-context-lane-visible"));
    import_strict.default.equal(await page.locator("nav.context-lane").isVisible(), true);
    const fig = page.locator("#fig-ch06-stack-trace");
    import_strict.default.equal(await fig.count(), 1);
    import_strict.default.equal(await fig.locator('.diagram-trace-panel[data-panel="0"]').isVisible(), true);
    import_strict.default.equal(await fig.locator('.diagram-trace-panel[data-panel="2"]').isVisible(), false);
    await fig.locator(".diagram-trace-tab").nth(2).click();
    import_strict.default.equal(await fig.locator('.diagram-trace-panel[data-panel="2"]').isVisible(), true);
    import_strict.default.equal(await fig.locator('.diagram-trace-panel[data-panel="0"]').isVisible(), false);
  });
  await t.test("3-mode OS-independent dark theme syncs across chapters, workbook.html, and lean/*.html", async () => {
    const themeBtn = page.locator("button.reader-theme");
    import_strict.default.equal(await themeBtn.count(), 1);
    import_strict.default.equal(
      await page.evaluate(() => document.documentElement.hasAttribute("data-textbook-dark")),
      false
    );
    await themeBtn.click();
    await themeBtn.click();
    import_strict.default.equal(
      await page.evaluate(() => document.documentElement.hasAttribute("data-textbook-dark")),
      true
    );
    await page.goto(new URL("lean/Ch06.html", base).href);
    import_strict.default.equal(
      await page.evaluate(() => document.documentElement.hasAttribute("data-textbook-dark")),
      true
    );
    await page.goto(
      new URL(
        "static/workbook.html?exercise=/lean4-compiler-verification/workbooks/chapter-06/C06-OPERANDS.en.json",
        base
      ).href
    );
    import_strict.default.equal(
      await page.evaluate(() => document.documentElement.hasAttribute("data-textbook-dark")),
      true
    );
  });
  await t.test("glossary term popover, command palette (⌘K), PDF menu, and cover resume chip", async () => {
    await page.goto(new URL("chapter-10/index.html", base).href);
    const simFig = page.locator("#fig-ch10-simulation-pipeline");
    import_strict.default.equal(await simFig.count(), 1);
    import_strict.default.equal(await simFig.locator(".diagram-trace-tab").count(), 5);
    const firstTerm = page.locator("main .term-ref").first();
    if (await firstTerm.count() > 0) {
      await firstTerm.click();
      import_strict.default.equal(await page.locator("#term-popover").isVisible(), true);
      await page.keyboard.press("Escape");
      import_strict.default.equal(await page.locator("#term-popover").isVisible(), false);
    }
    await page.locator("button.command-launch").click();
    const palette = page.locator("dialog.command-palette");
    import_strict.default.equal(await palette.isVisible(), true);
    await palette.locator('input[type="search"]').fill("compile_stack");
    await page.waitForFunction(
      () => (document.querySelectorAll("#command-results a").length || 0) > 0
    );
    await page.keyboard.press("Escape");
    const pdfToggle = page.locator("button.reader-pdf-toggle");
    import_strict.default.equal(await pdfToggle.count(), 1);
    await pdfToggle.click();
    const pdfLinks = await page.locator(".reader-pdf-menu a").evaluateAll((as) => as.map((a) => a.getAttribute("href") || ""));
    import_strict.default.equal(pdfLinks.length, 4);
    import_strict.default.ok(pdfLinks.some((h) => h.endsWith("/cv-book-en.pdf")));
    import_strict.default.ok(pdfLinks.some((h) => h.endsWith("/cv-part3-en.pdf")));
    await page.keyboard.press("Escape");
    await page.evaluate(() => document.querySelector("main h2[id]")?.scrollIntoView());
    await page.waitForFunction(
      () => localStorage.getItem("lean4-compiler-verification-reader:recent:en") !== null
    );
    await page.goto(new URL("index.html", base).href);
    import_strict.default.equal(await page.locator(".reader-resume").isVisible(), true);
    import_strict.default.match(await page.locator(".reader-resume-link").innerText(), /Chapter 10/);
  });
  await page.close();
  import_strict.default.deepEqual(outside, [], "no unapproved external requests");
  import_strict.default.deepEqual(errors, [], "no console or local HTTP errors");
});
