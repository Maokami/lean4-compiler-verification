const { execFileSync } = require('node:child_process');
const { mkdtempSync, rmSync } = require('node:fs');
const { tmpdir } = require('node:os');
const { join } = require('node:path');
const { after } = require('node:test');

module.exports = function freshPreview() {
    const directory = mkdtempSync(join(tmpdir(), 'lean-feedback-'));
    after(() => rmSync(directory, { recursive: true, force: true }));
    execFileSync('python3', [join(__dirname, 'render_pages.py'), directory], { stdio: 'inherit' });
    return directory;
};
