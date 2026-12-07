// Shared setup for the Chrome tests: serve a built site below the Pages project
// path and record console errors and requests that leave the local server.
const { spawn } = require('node:child_process');
const { mkdtempSync, rmSync, symlinkSync } = require('node:fs');
const { once } = require('node:events');
const { tmpdir } = require('node:os');
const { join, resolve } = require('node:path');

const PROJECT = 'lean4-compiler-verification-public';

// Serve SITE at http://127.0.0.1:PORT/lean4-compiler-verification-public/.
async function serve(site, t) {
    const root = mkdtempSync(join(tmpdir(), 'toyjax-pages-'));
    symlinkSync(resolve(site), join(root, PROJECT), 'dir');
    const server = spawn('python3', ['-u', '-m', 'http.server', '0', '--bind', '127.0.0.1', '--directory', root],
        { stdio: ['ignore', 'pipe', 'ignore'] });
    t.after(() => { server.kill(); rmSync(root, { recursive: true, force: true }); });
    let output = '';
    while (!/port (\d+)/.test(output)) {
        const [chunk] = await once(server.stdout, 'data');
        output += chunk;
    }
    server.stdout.resume();
    return `http://127.0.0.1:${/port (\d+)/.exec(output)[1]}/${PROJECT}/`;
}

// A browser context that answers requests to other origins itself and records them.
// Console errors, page errors and failed local responses are collected in `errors`.
async function guardedContext(browser, base, options = {}, external = async route => route.abort()) {
    const context = await browser.newContext(options);
    const origin = new URL(base).origin;
    const outside = [];
    const errors = [];
    await context.route(url => url.origin !== origin, async route => {
        outside.push(route.request().url());
        await external(route);
    });
    context.on('page', page => {
        page.on('console', message => { if (message.type() === 'error') errors.push(`${page.url()}: ${message.text()}`); });
        page.on('pageerror', error => errors.push(`${page.url()}: ${error.message}`));
        page.on('response', response => {
            const url = new URL(response.url());
            if (url.origin === origin && response.status() >= 400 && url.pathname !== '/favicon.ico') {
                errors.push(`${response.status()} ${response.url()}`);
            }
        });
    });
    return { context, outside, errors };
}

module.exports = { PROJECT, serve, guardedContext };
