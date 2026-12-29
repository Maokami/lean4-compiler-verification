"use strict";
var __defProp = Object.defineProperty;
var __getOwnPropDesc = Object.getOwnPropertyDescriptor;
var __getOwnPropNames = Object.getOwnPropertyNames;
var __hasOwnProp = Object.prototype.hasOwnProperty;
var __export = (target, all) => {
  for (var name in all)
    __defProp(target, name, { get: all[name], enumerable: true });
};
var __copyProps = (to, from, except, desc) => {
  if (from && typeof from === "object" || typeof from === "function") {
    for (let key of __getOwnPropNames(from))
      if (!__hasOwnProp.call(to, key) && key !== except)
        __defProp(to, key, { get: () => from[key], enumerable: !(desc = __getOwnPropDesc(from, key)) || desc.enumerable });
  }
  return to;
};
var __toCommonJS = (mod) => __copyProps(__defProp({}, "__esModule", { value: true }), mod);
var browser_exports = {};
__export(browser_exports, {
  PROJECT: () => PROJECT,
  guardedContext: () => guardedContext,
  launchBrowser: () => launchBrowser,
  serve: () => serve
});
module.exports = __toCommonJS(browser_exports);
var import_node_child_process = require("node:child_process");
var import_node_events = require("node:events");
var import_node_fs = require("node:fs");
var import_node_os = require("node:os");
var import_node_path = require("node:path");
var import_playwright = require("playwright");
const PROJECT = "lean4-compiler-verification";
async function launchBrowser() {
  if (process.env.CHROME_BIN) {
    return import_playwright.chromium.launch({
      executablePath: process.env.CHROME_BIN,
      args: ["--no-sandbox", "--disable-dev-shm-usage"]
    });
  }
  try {
    return await import_playwright.chromium.launch({ channel: "chrome" });
  } catch {
    return import_playwright.chromium.launch({ args: ["--no-sandbox", "--disable-dev-shm-usage"] });
  }
}
async function serve(site, t) {
  const root = (0, import_node_fs.mkdtempSync)((0, import_node_path.join)((0, import_node_os.tmpdir)(), "toyjax-pages-"));
  (0, import_node_fs.symlinkSync)((0, import_node_path.resolve)(site), (0, import_node_path.join)(root, PROJECT), "dir");
  const server = (0, import_node_child_process.spawn)(
    "python3",
    ["-u", "-m", "http.server", "0", "--bind", "127.0.0.1", "--directory", root],
    { stdio: ["ignore", "pipe", "ignore"] }
  );
  t.after(() => {
    server.kill();
    (0, import_node_fs.rmSync)(root, { recursive: true, force: true });
  });
  let output = "";
  while (!/port (\d+)/.test(output)) {
    const [chunk] = await (0, import_node_events.once)(server.stdout, "data");
    output += String(chunk);
  }
  server.stdout.resume();
  const portMatch = /port (\d+)/.exec(output);
  if (!portMatch) throw new Error("Failed to start HTTP server");
  return `http://127.0.0.1:${portMatch[1]}/${PROJECT}/`;
}
async function guardedContext(browser, base, options = {}, external = async (route) => route.abort()) {
  const context = await browser.newContext(options);
  const origin = new URL(base).origin;
  const outside = [];
  const errors = [];
  await context.route(
    (url) => url.origin !== origin,
    async (route) => {
      outside.push(route.request().url());
      await external(route);
    }
  );
  context.on("page", (page) => {
    page.on("console", (message) => {
      if (message.type() === "error") errors.push(`${page.url()}: ${message.text()}`);
    });
    page.on("pageerror", (error) => errors.push(`${page.url()}: ${error.message}`));
    page.on("response", (response) => {
      const url = new URL(response.url());
      if (url.origin === origin && response.status() >= 400 && url.pathname !== "/favicon.ico") {
        errors.push(`${response.status()} ${response.url()}`);
      }
    });
  });
  return { context, outside, errors };
}
// Annotate the CommonJS export names for ESM import in node:
0 && (module.exports = {
  PROJECT,
  guardedContext,
  launchBrowser,
  serve
});
