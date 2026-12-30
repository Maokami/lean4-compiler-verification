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
var import_node_os = require("node:os");
var import_node_path = require("node:path");
var import_node_test = require("node:test");
var import_browser = require("./browser.cjs");
const site = (0, import_node_path.resolve)(process.argv[2] || "site");
const CURRENT_KO = JSON.parse(
  (0, import_node_child_process.execFileSync)("python3", [(0, import_node_path.join)(__dirname, "site_states.py"), site], { encoding: "utf8" })
).map((n) => `ko/chapter-${String(n).padStart(2, "0")}/index.html`);
import_strict.default.ok((0, import_node_fs.existsSync)((0, import_node_path.join)(site, "release.json")), `not a built site: ${site}`);
const commit = JSON.parse((0, import_node_fs.readFileSync)((0, import_node_path.join)(site, "release.json"), "utf8")).source_commit;
const SITE_URL = "https://maokami.github.io/lean4-compiler-verification/";
const ISSUE_FORM = "https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md";
const ENDPOINT = "https://pl-reader-intake.example.workers.dev/submit";
const SITEKEY = "test-sitekey-0123";
const TURNSTILE = "https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit";
const work = (0, import_node_fs.mkdtempSync)((0, import_node_path.join)((0, import_node_os.tmpdir)(), "toyjax-feedback-"));
(0, import_node_test.after)(() => (0, import_node_fs.rmSync)(work, { recursive: true, force: true }));
function variant(name, ...args) {
  const out = (0, import_node_path.join)(work, name);
  (0, import_node_child_process.execFileSync)("python3", [(0, import_node_path.join)(__dirname, "feedback_variant.py"), site, out, ...args], {
    stdio: "inherit"
  });
  return out;
}
const sites = {
  public: variant("public", "copy"),
  private: variant("private", "issue"),
  intake: variant("intake", "copy", ENDPOINT, SITEKEY)
};
let browser;
(0, import_node_test.before)(async () => {
  browser = await (0, import_browser.launchBrowser)();
});
(0, import_node_test.after)(async () => {
  await browser?.close();
});
async function openChapter(t, which, chapter, options = {}, external) {
  const base = await (0, import_browser.serve)(sites[which], t);
  const guard = await (0, import_browser.guardedContext)(
    browser,
    base,
    { permissions: ["clipboard-read", "clipboard-write"], ...options },
    external
  );
  t.after(() => guard.context.close());
  const page = await guard.context.newPage();
  await page.goto(new URL(chapter, base).href);
  return { page, base, ...guard };
}
async function compose(page, subjectText, messageText, kind = "correction") {
  const panel = page.locator("aside.reader-feedback");
  import_strict.default.equal(await panel.locator(".feedback-script-off").count(), 0, "script fallback is removed");
  await panel.locator(`[data-compose="${kind}"]`).click();
  const dialog = page.locator("dialog.reader-composer");
  await dialog.waitFor();
  const submit = dialog.locator('button[type="submit"].primary');
  import_strict.default.equal(await submit.isDisabled(), true, "an empty draft cannot be sent");
  await dialog.locator('input[name="subject"]').fill(subjectText);
  await dialog.locator('textarea[name="message"]').fill(messageText);
  return {
    dialog,
    submit,
    draft: () => dialog.locator('textarea[name="draft"]').inputValue()
  };
}
for (const [chapter, label, copied] of [
  ["chapter-01/index.html", "Copy draft", "Draft copied."],
  ...CURRENT_KO.slice(-1).map((name) => [
    name,
    "초안 복사",
    "초안을 복사했습니다."
  ])
]) {
  (0, import_node_test.test)(`public ${chapter}: the draft stays on the device`, async (t) => {
    const { page, outside, errors } = await openChapter(t, "public", chapter);
    const message = "    #check Nat  \n\n전치 & shapes";
    const { dialog, submit, draft } = await compose(page, "Clarify the shape", message);
    import_strict.default.equal(await submit.innerText(), label);
    await submit.click();
    await dialog.locator(".status").filter({ hasText: copied }).waitFor();
    const body = await draft();
    import_strict.default.equal(await page.evaluate(() => navigator.clipboard.readText()), body);
    const match = chapter.match(/chapter-(\d\d)/);
    import_strict.default.ok(match);
    const n = match[1];
    import_strict.default.ok(body.startsWith("## 본문 위치\n"), body);
    import_strict.default.match(body, new RegExp(`^Chapter ${n} · .+ \\((en|ko)\\)$`, "m"));
    import_strict.default.ok(body.includes(`${SITE_URL}${chapter}#ch${n}`), body);
    import_strict.default.ok(body.includes("    #check Nat  \n\n전치 & shapes"), "the message keeps indentation");
    import_strict.default.ok(
      body.endsWith(
        `book-source-commit: ${commit}
Edition: ${chapter.startsWith("ko/") ? "ko" : "en"}`
      ),
      body
    );
    import_strict.default.deepEqual(outside, [], "writing and copying stay local");
    import_strict.default.deepEqual(errors, []);
  });
}
(0, import_node_test.test)("public: compiler-verification math chips, preview, and 3-choice close guard", async (t) => {
  const { page, outside, errors } = await openChapter(t, "public", "chapter-02/index.html");
  const panel = page.locator("aside.reader-feedback");
  import_strict.default.equal(await panel.locator("h2").innerText(), "Questions and feedback");
  const { dialog, submit, draft } = await compose(
    page,
    "Why Except here?",
    "Which step needs the error case? ",
    "question"
  );
  import_strict.default.equal(await dialog.locator("h2#composer-title").innerText(), "Ask a question");
  import_strict.default.equal(await submit.innerText(), "Copy draft");
  await dialog.locator("details.math-help summary").click();
  const chips = dialog.locator(".math-examples button");
  import_strict.default.equal(await chips.count(), 5);
  await chips.first().click();
  import_strict.default.equal(await dialog.locator(".math-preview").isVisible(), true);
  const body = await draft();
  import_strict.default.ok(body.includes("## 질문\n\nWhich step needs the error case?"), body);
  import_strict.default.ok(!body.includes("## 수정 제안과 근거"), body);
  await dialog.locator("button.cancel").click();
  const guard = dialog.locator(".composer-close-guard");
  import_strict.default.equal(await guard.isVisible(), true);
  await guard.locator(".save-draft").click();
  import_strict.default.equal(await panel.locator(".reader-draft-resume button").count(), 1);
  import_strict.default.deepEqual(outside, []);
  import_strict.default.deepEqual(errors, []);
});
(0, import_node_test.test)("public: a chosen passage is quoted and linked", async (t) => {
  const { page, outside, errors } = await openChapter(t, "public", "chapter-02/index.html");
  await page.locator("aside.reader-feedback .passage-picker").click();
  const passage = page.locator("main [data-passage]").nth(2);
  const id = await passage.getAttribute("id");
  await passage.click();
  const menu = page.locator(".study-selection");
  await menu.waitFor();
  await menu.getByRole("button", { name: "Suggest a correction" }).click();
  const dialog = page.locator("dialog.reader-composer");
  await dialog.waitFor();
  const quote = await dialog.locator("blockquote").innerText();
  import_strict.default.ok(quote.length > 0, quote);
  const body = await dialog.locator('textarea[name="draft"]').inputValue();
  import_strict.default.ok(body.includes(`${SITE_URL}chapter-02/index.html#${id}`), body);
  import_strict.default.ok(body.includes("> " + quote.split("\n")[0]), body);
  import_strict.default.deepEqual(outside, []);
  import_strict.default.deepEqual(errors, []);
});
(0, import_node_test.test)("private: the draft opens the prefilled GitHub issue form", async (t) => {
  const { page, context, outside, errors } = await openChapter(
    t,
    "private",
    "chapter-02/index.html",
    {},
    (route) => route.fulfill({ status: 404, contentType: "text/plain", body: "Access denied" })
  );
  const before2 = page.url();
  const { dialog, submit, draft } = await compose(
    page,
    "Name the missing case",
    "The left error case."
  );
  import_strict.default.equal(await submit.innerText(), "Open GitHub issue form ↗");
  const [popup] = await Promise.all([context.waitForEvent("page"), submit.click()]);
  await popup.waitForLoadState();
  const target = new URL(popup.url());
  import_strict.default.equal(
    target.origin + target.pathname,
    "https://github.com/Maokami/lean4-compiler-verification/issues/new"
  );
  import_strict.default.equal(target.searchParams.get("template"), "correction.md");
  import_strict.default.equal(target.searchParams.get("title"), "[Chapter 02] Name the missing case");
  import_strict.default.equal(target.searchParams.get("body"), await draft());
  import_strict.default.equal(await popup.evaluate(() => window.opener), null, "opens without opener");
  await popup.close();
  import_strict.default.equal(page.url(), before2);
  import_strict.default.equal(await dialog.locator('textarea[name="message"]').inputValue(), "The left error case.");
  import_strict.default.match(await dialog.locator(".status").first().innerText(), /issue form opened/);
  import_strict.default.deepEqual(outside, [popup.url()]);
  import_strict.default.deepEqual(
    errors.filter((e) => !e.startsWith("https://github.com/")),
    []
  );
});
(0, import_node_test.test)("private without JavaScript: the panel links the correction form", async (t) => {
  const { page } = await openChapter(t, "private", CURRENT_KO[0] ?? "chapter-02/index.html", {
    javaScriptEnabled: false
  });
  const panel = page.locator("aside.reader-feedback");
  import_strict.default.equal(await panel.locator(".feedback-actions").isVisible(), false);
  import_strict.default.ok(await panel.locator(".feedback-script-off").isVisible());
  import_strict.default.equal(await panel.locator(`.feedback-script-off a[href="${ISSUE_FORM}"]`).count(), 1);
});
(0, import_node_test.test)("public without JavaScript: no private link", async (t) => {
  const { page } = await openChapter(t, "public", "chapter-01/index.html", {
    javaScriptEnabled: false
  });
  const panel = page.locator("aside.reader-feedback");
  import_strict.default.ok(await panel.locator(".feedback-script-off").isVisible());
  import_strict.default.equal(await panel.locator('a[href*="lean4-compiler-verification/issues"]').count(), 0);
});
(0, import_node_test.test)("intake: unknown result is rechecked with the same ID and renders instant local receipt", async (t) => {
  const requests = [];
  const replies = [
    { status: 503, body: { status: "unknown" } },
    { status: 200, body: { status: "received", number: 42 } }
  ];
  const cors = {
    "access-control-allow-origin": "*",
    "access-control-allow-headers": "content-type",
    "access-control-allow-methods": "POST"
  };
  const { page, outside, errors } = await openChapter(
    t,
    "intake",
    "chapter-01/index.html",
    {},
    async (route) => {
      const request = route.request();
      if (request.url() === TURNSTILE) {
        return route.fulfill({
          contentType: "text/javascript",
          body: `
            let issued = 0, callback;
            window.turnstile = {
              render(element, options) { callback = options.callback; setTimeout(() => callback('token-' + ++issued)); return 'w'; },
              reset() { setTimeout(() => callback('token-' + ++issued)); },
            };`
        });
      }
      if (request.url() !== ENDPOINT) return route.abort();
      if (request.method() === "OPTIONS") return route.fulfill({ status: 204, headers: cors });
      requests.push(JSON.parse(request.postData() || "{}"));
      const reply = replies.shift();
      return route.fulfill({
        status: reply.status,
        headers: cors,
        contentType: "application/json",
        body: JSON.stringify(reply.body)
      });
    }
  );
  const { dialog, submit } = await compose(page, "Typo in the example", "The row is [2, 1, 0].");
  import_strict.default.equal(await submit.innerText(), "Submit feedback");
  import_strict.default.equal(await submit.isDisabled(), true, "consent is required");
  await dialog.locator('input[name="consent"]').check();
  await page.waitForFunction(
    () => !document.querySelector('dialog.reader-composer button[type="submit"]').disabled
  );
  await submit.click();
  await dialog.locator(".intake-status").filter({ hasText: "The result is unknown" }).waitFor();
  import_strict.default.equal(await submit.innerText(), "Check this submission again");
  await page.waitForFunction(
    () => !document.querySelector('dialog.reader-composer button[type="submit"]').disabled
  );
  await submit.click();
  await dialog.locator(".composer-receipt-status").filter({ hasText: "Feedback received. Submission #42" }).waitFor();
  import_strict.default.equal(await page.locator(".reader-local-receipt").count(), 1);
  import_strict.default.match(await page.locator(".reader-local-receipt").innerText(), /#42/);
  import_strict.default.equal(requests.length, 2);
  const [first, second] = requests;
  import_strict.default.match(String(first.id), /^[0-9a-f-]{36}$/);
  import_strict.default.deepEqual(
    { ...first, token: void 0, retry: void 0 },
    { ...second, token: void 0, retry: void 0 }
  );
  import_strict.default.deepEqual(
    [first.token, first.retry, second.token, second.retry],
    ["token-1", false, "token-2", true]
  );
  import_strict.default.deepEqual(
    [
      first.book,
      first.mode,
      first.edition,
      first.chapter,
      first.revision,
      first.anchor,
      first.title,
      first.text,
      first.consent
    ],
    [
      "lean4-compiler-verification",
      "correction",
      "en",
      "01",
      commit,
      "ch01",
      "Typo in the example",
      "The row is [2, 1, 0].",
      true
    ]
  );
  import_strict.default.ok(
    outside.every((url) => url === TURNSTILE || url === ENDPOINT),
    outside.join("\n")
  );
  import_strict.default.deepEqual(
    errors.filter((e) => !e.includes("503")),
    []
  );
});
(0, import_node_test.test)("intake: a question is sent as a question", async (t) => {
  const requests = [];
  const cors = {
    "access-control-allow-origin": "*",
    "access-control-allow-headers": "content-type",
    "access-control-allow-methods": "POST"
  };
  const { page, outside, errors } = await openChapter(
    t,
    "intake",
    "chapter-01/index.html",
    {},
    async (route) => {
      const request = route.request();
      if (request.url() === TURNSTILE) {
        return route.fulfill({
          contentType: "text/javascript",
          body: `window.turnstile = { render(element, options) { setTimeout(() => options.callback('token-1')); return 'w'; }, reset() {} };`
        });
      }
      if (request.url() !== ENDPOINT) return route.abort();
      if (request.method() === "OPTIONS") return route.fulfill({ status: 204, headers: cors });
      requests.push(JSON.parse(request.postData() || "{}"));
      return route.fulfill({
        status: 200,
        headers: cors,
        contentType: "application/json",
        body: JSON.stringify({ status: "received", number: 7 })
      });
    }
  );
  const { dialog, submit } = await compose(
    page,
    "Why transpose twice?",
    "What does rfl check here?",
    "question"
  );
  await dialog.locator('input[name="consent"]').check();
  await page.waitForFunction(
    () => !document.querySelector('dialog.reader-composer button[type="submit"]').disabled
  );
  await submit.click();
  await dialog.locator(".composer-receipt-status").filter({ hasText: "Feedback received. Submission #7" }).waitFor();
  import_strict.default.equal(requests.length, 1);
  import_strict.default.deepEqual(
    [requests[0].mode, requests[0].title, requests[0].text],
    ["question", "Why transpose twice?", "What does rfl check here?"]
  );
  import_strict.default.ok(
    outside.every((url) => url === TURNSTILE || url === ENDPOINT),
    outside.join("\n")
  );
  import_strict.default.deepEqual(errors, []);
});
(0, import_node_test.test)("intake: legacy toyjax-feedback sessionStorage drafts and unconfirmed attempt migrate cleanly", async (t) => {
  const requests = [];
  const legacyAttemptId = "11111111-2222-4333-8444-555555555555";
  const cors = {
    "access-control-allow-origin": "*",
    "access-control-allow-headers": "content-type",
    "access-control-allow-methods": "POST"
  };
  const base = await (0, import_browser.serve)(sites.intake, t);
  const guard = await (0, import_browser.guardedContext)(
    browser,
    base,
    { permissions: ["clipboard-read", "clipboard-write"] },
    async (route) => {
      const request = route.request();
      if (request.url() === TURNSTILE) {
        return route.fulfill({
          contentType: "text/javascript",
          body: `window.turnstile = { render(element, options) { setTimeout(() => options.callback('token-legacy-1')); return 'w'; }, reset() {} };`
        });
      }
      if (request.url() !== ENDPOINT) return route.abort();
      if (request.method() === "OPTIONS") return route.fulfill({ status: 204, headers: cors });
      requests.push(JSON.parse(request.postData() || "{}"));
      return route.fulfill({
        status: 200,
        headers: cors,
        contentType: "application/json",
        body: JSON.stringify({ status: "received", number: 99 })
      });
    }
  );
  t.after(() => guard.context.close());
  const page = await guard.context.newPage();
  await page.goto(new URL("index.html", base).href);
  await page.evaluate(
    ({ rev, attemptId }) => {
      sessionStorage.setItem(
        "toyjax-feedback:en01:question:chapter",
        JSON.stringify({
          subject: "Legacy question title",
          message: "Legacy question body from feedback.js",
          section: "ch01",
          quote: "",
          passage: ""
        })
      );
      sessionStorage.setItem(
        "toyjax-feedback:en01:correction:chapter",
        JSON.stringify({
          subject: "Legacy retry title",
          message: "Legacy retry body.",
          section: "ch01",
          quote: "A matrix has rows and columns.",
          passage: "",
          attempt: {
            book: "lean4-compiler-verification",
            id: attemptId,
            mode: "correction",
            edition: "en",
            chapter: "01",
            revision: rev,
            anchor: "ch01",
            quote: "A matrix has rows and columns.",
            title: "Legacy retry title",
            text: "Legacy retry body.",
            consent: true
          }
        })
      );
    },
    { rev: commit, attemptId: legacyAttemptId }
  );
  await page.goto(new URL("chapter-01/index.html", base).href);
  const remainingLegacy = await page.evaluate(
    () => Object.keys(sessionStorage).filter((k) => k.startsWith("toyjax-feedback:"))
  );
  import_strict.default.deepEqual(remainingLegacy, []);
  const migratedQuestion = await page.evaluate(
    () => JSON.parse(
      localStorage.getItem("lean4-compiler-verification-reader:composer:01:question:chapter") || "null"
    )
  );
  import_strict.default.equal(migratedQuestion?.subject, "Legacy question title");
  import_strict.default.equal(migratedQuestion?.text, "Legacy question body from feedback.js");
  const panel = page.locator("aside.reader-feedback");
  import_strict.default.equal(await panel.locator(".reader-draft-resume button").count(), 2);
  await panel.locator(".reader-draft-resume button").filter({ hasText: "Legacy question title" }).click();
  const dialog = page.locator("dialog.reader-composer");
  await dialog.waitFor();
  import_strict.default.equal(await dialog.locator('input[name="subject"]').inputValue(), "Legacy question title");
  import_strict.default.equal(
    await dialog.locator('textarea[name="message"]').inputValue(),
    "Legacy question body from feedback.js"
  );
  await dialog.locator("button.cancel").click();
  await dialog.locator(".composer-close-guard .save-draft").click();
  await panel.locator(".reader-draft-resume button").filter({ hasText: "Legacy retry title" }).click();
  await dialog.waitFor();
  const submit = dialog.locator('button[type="submit"].primary');
  import_strict.default.equal(await dialog.locator('input[name="subject"]').inputValue(), "Legacy retry title");
  import_strict.default.equal(await dialog.locator('textarea[name="message"]').inputValue(), "Legacy retry body.");
  import_strict.default.equal(
    await dialog.locator('input[name="consent"]').evaluate((el) => el.checked),
    true
  );
  import_strict.default.match(await dialog.locator(".intake-status").innerText(), /The result is unknown/);
  import_strict.default.equal(await submit.innerText(), "Check this submission again");
  await page.waitForFunction(
    () => !document.querySelector('dialog.reader-composer button[type="submit"]').disabled
  );
  await submit.click();
  await dialog.locator(".composer-receipt-status").filter({ hasText: "Feedback received. Submission #99" }).waitFor();
  import_strict.default.equal(requests.length, 1);
  import_strict.default.deepEqual(
    [
      requests[0].id,
      requests[0].retry,
      requests[0].mode,
      requests[0].title,
      requests[0].text,
      requests[0].quote
    ],
    [
      legacyAttemptId,
      true,
      "correction",
      "Legacy retry title",
      "Legacy retry body.",
      "A matrix has rows and columns."
    ]
  );
  import_strict.default.ok(
    guard.outside.every((url) => url === TURNSTILE || url === ENDPOINT),
    guard.outside.join("\n")
  );
  import_strict.default.deepEqual(guard.errors, []);
});
