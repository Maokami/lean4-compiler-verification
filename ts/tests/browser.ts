// Shared setup for the Chrome tests: serve a built site below the Pages project
// path and record console errors and requests that leave the local server.
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { mkdtempSync, rmSync, symlinkSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import type { TestContext } from 'node:test';
import {
  chromium,
  type PlaywrightBrowser,
  type PlaywrightContext,
  type PlaywrightRoute,
} from 'playwright';

export const PROJECT = 'lean4-compiler-verification';

export async function launchBrowser(): Promise<PlaywrightBrowser> {
  if (process.env.CHROME_BIN) {
    return chromium.launch({
      executablePath: process.env.CHROME_BIN,
      args: ['--no-sandbox', '--disable-dev-shm-usage'],
    } as Parameters<typeof chromium.launch>[0]);
  }
  try {
    return await chromium.launch({ channel: 'chrome' });
  } catch {
    return chromium.launch({ args: ['--no-sandbox', '--disable-dev-shm-usage'] });
  }
}

// Serve SITE at http://127.0.0.1:PORT/lean4-compiler-verification/.
export async function serve(site: string, t: Pick<TestContext, 'after'>): Promise<string> {
  const root = mkdtempSync(join(tmpdir(), 'toyjax-pages-'));
  symlinkSync(resolve(site), join(root, PROJECT), 'dir');
  const server = spawn(
    'python3',
    ['-u', '-m', 'http.server', '0', '--bind', '127.0.0.1', '--directory', root],
    { stdio: ['ignore', 'pipe', 'ignore'] },
  );
  t.after(() => {
    server.kill();
    rmSync(root, { recursive: true, force: true });
  });
  let output = '';
  while (!/port (\d+)/.test(output)) {
    const [chunk] = await once(server.stdout, 'data');
    output += String(chunk);
  }
  server.stdout.resume();
  const portMatch = /port (\d+)/.exec(output);
  if (!portMatch) throw new Error('Failed to start HTTP server');
  return `http://127.0.0.1:${portMatch[1]}/${PROJECT}/`;
}

export interface GuardedContextResult {
  context: PlaywrightContext;
  outside: string[];
  errors: string[];
}

export async function guardedContext(
  browser: PlaywrightBrowser,
  base: string,
  options: Parameters<PlaywrightBrowser['newContext']>[0] = {},
  external: (route: PlaywrightRoute) => Promise<void> | void = async (route) => route.abort(),
): Promise<GuardedContextResult> {
  const context = await browser.newContext(options);
  const origin = new URL(base).origin;
  const outside: string[] = [];
  const errors: string[] = [];
  await context.route(
    (url: URL) => url.origin !== origin,
    async (route: PlaywrightRoute) => {
      outside.push(route.request().url());
      await external(route);
    },
  );
  context.on('page', (page) => {
    page.on('console', (message) => {
      if (message.type() === 'error') errors.push(`${page.url()}: ${message.text()}`);
    });
    page.on('pageerror', (error) => errors.push(`${page.url()}: ${error.message}`));
    page.on('response', (response) => {
      const url = new URL(response.url());
      if (url.origin === origin && response.status() >= 400 && url.pathname !== '/favicon.ico') {
        errors.push(`${response.status()} ${response.url()}`);
      }
    });
  });
  return { context, outside, errors };
}
