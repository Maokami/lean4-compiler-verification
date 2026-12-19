import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { chmodSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { Evaluator, Lexer, Parser, data } from '@actions/expressions';
import { parse } from 'yaml';

const workflow = parse(readFileSync('.github/workflows/book.yml', 'utf8'));
const { jobs } = workflow;
const gate = jobs.verify.steps.find(step => step.id === 'gate');
function onlyAction(action, owner) {
    const matches = Object.entries(jobs).flatMap(([job, config]) => (config.steps || [])
        .filter(step => step.uses?.startsWith(action + '@')).map(step => ({ job, step })));
    assert.deepEqual(matches.map(match => match.job), [owner], action);
    return matches[0].step;
}

function contextValue(value) {
    if (typeof value === 'string') return new data.StringData(value);
    return new data.Dictionary(...Object.entries(value).map(([key, entry]) => ({
        key, value: contextValue(entry),
    })));
}

function evaluate(expression, context) {
    const source = expression.replace(/^\$\{\{(.*)\}\}$/, '$1').trim();
    const parsed = new Parser(new Lexer(source).lex().tokens, Object.keys(context), []).parse();
    return new Evaluator(parsed, contextValue(context)).evaluate().coerceString();
}

// GitHub runs an unguarded step/job after its prerequisites succeed.
function runs(item, context) {
    return item.if === undefined || evaluate(item.if, context) === 'true';
}

test('the verification job keeps its check name and pinned actions', () => {
    // reader-feedback-followup.yml and scripts/ read the result under this exact name.
    assert.equal(jobs.verify.name, 'Textbook verification');
    const site = jobs.verify.steps.find(step => step.id === 'site');
    // tools/ci_verify.sh holds the checks, so bot pull requests run the same ones.
    assert.ok(site.run.includes('sh tools/ci_verify.sh site'));
    assert.equal(site.env.TOYJAX_PUBLIC, '1');
    assert.equal(site.env.READER_INTAKE_ENDPOINT, '${{ vars.READER_INTAKE_ENDPOINT }}');
    assert.equal(site.env.READER_INTAKE_SITEKEY, '${{ vars.READER_INTAKE_SITEKEY }}');
    for (const name of ['DISCUSSIONS_REPO_ID', 'DISCUSSIONS_CATEGORY_ID', 'DISCUSSIONS_CHAPTER_CATEGORY_ID', 'LEAN_PLAYGROUND_URL']) {
        assert.equal(site.env[name], '${{ vars.' + name + ' }}', name);
    }
    const script = readFileSync('tools/ci_verify.sh', 'utf8');
    for (const command of ['sh tools/verify.sh', 'python3 tools/release_site.py build "$site"',
                           'node tests/test_release_browser.cjs "$site"', 'node tests/test_feedback_browser.cjs "$site"',
                           'node tests/test_discussion_browser.cjs "$site"',
                           'node tests/test_stale_browser.cjs', 'python3 tools/release_site.py verify "$site"',
                           'python3 tools/public_pages.py check "$site"', '"$tools/test_pr_activity_workflow.mjs"']) {
        assert.ok(script.includes(command), command);
    }
    // Lean comes from the Actions cache and retried downloads, set up before the checks.
    const steps = jobs.verify.steps;
    const position = predicate => {
        const index = steps.findIndex(predicate);
        assert.ok(index >= 0, String(predicate));
        return index;
    };
    const toolchain = position(step => step.run === 'sh tools/ci_lean.sh toolchain');
    const deps = position(step => step.id === 'verso-deps');
    assert.equal(steps[deps].run, 'sh tools/ci_lean.sh verso-deps');
    assert.ok(position(step => step.id === 'elan-cache') < toolchain);
    assert.ok(toolchain < position(step => step.id === 'verso-cache'));
    assert.ok(position(step => step.id === 'verso-cache') < deps);
    assert.ok(deps < steps.indexOf(site));
    assert.ok(!steps.some(step => step.uses?.startsWith('leanprover/lean-action@')));
    const audit = parse(readFileSync('.github/workflows/pages-audit.yml', 'utf8'));
    for (const config of [...Object.values(jobs), ...Object.values(audit.jobs)]) {
        for (const step of config.steps.filter(step => step.uses)) {
            assert.match(step.uses, /^[\w.-]+\/[\w.-]+(\/[\w.-]+)*@[0-9a-f]{40}$/, step.uses);
        }
    }
});

test('only a gated main push or manual run can upload or enter the Pages deployment job', t => {
    const upload = onlyAction('actions/upload-pages-artifact', 'verify');
    const deploy = onlyAction('actions/deploy-pages', 'deploy');
    // Pages receives the directory tools/ci_verify.sh checked, uploaded a job before
    // deploy-pages looks it up; no other artifact is uploaded or downloaded.
    assert.equal(upload.with.path, 'site/');
    const steps = jobs.verify.steps;
    assert.equal(steps.indexOf(upload), steps.length - 1);
    for (const action of ['actions/upload-artifact', 'actions/download-artifact']) {
        assert.ok(!Object.values(jobs).some(job => job.steps.some(step => step.uses?.startsWith(action + '@'))), action);
    }
    assert.equal(deploy.id, 'deployment');
    assert.deepEqual(jobs.deploy.permissions, { contents: 'read', pages: 'write', 'id-token': 'write' });
    assert.deepEqual(workflow.permissions, { contents: 'read' });
    assert.equal(jobs.verify.permissions, undefined);
    assert.equal(jobs.verify.environment, undefined);
    assert.equal(jobs.deploy.environment.name, 'github-pages');
    assert.equal(jobs.deploy.environment.url, '${{ steps.deployment.outputs.page_url }}');
    // The repository's own Pages needs no deploy key or other secret.
    assert.ok(!readFileSync('.github/workflows/book.yml', 'utf8').includes('secrets.'));
    const dir = mkdtempSync(join(tmpdir(), 'pages-gate-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const output = join(dir, 'github-output');
    assert.equal(jobs.deploy.needs, 'verify');
    for (const event of ['pull_request', 'push', 'workflow_dispatch']) {
        for (const ref of ['refs/pull/1/merge', 'refs/heads/main', 'refs/heads/topic']) {
            for (const repository of ['1484306040', '1']) {
                for (const enabled of ['true', 'false', '']) {
                    const context = { github: { event_name: event, ref }, vars: { PAGES_ENABLED: enabled } };
                    writeFileSync(output, '');
                    execFileSync('sh', ['-ec', gate.run], { env: {
                        ...process.env, GITHUB_OUTPUT: output, GITHUB_EVENT_NAME: event, GITHUB_REF: ref,
                        GITHUB_REPOSITORY_ID: repository, PAGES_ENABLED: evaluate(gate.env.PAGES_ENABLED, context),
                    } });
                    const [, publish] = /^publish=(true|false)\n$/.exec(readFileSync(output, 'utf8'));
                    context.steps = { gate: { outputs: { publish } }, head: { outputs: { current: 'true' } } };
                    context.needs = { verify: { outputs: { publish: evaluate(jobs.verify.outputs.publish, context) } } };
                    const allowed = ['push', 'workflow_dispatch'].includes(event) && ref === 'refs/heads/main' &&
                        repository === '1484306040' && enabled === 'true';
                    const scenario = [event, ref, repository, enabled].join(' ');
                    assert.equal(runs(upload, context), allowed, 'upload ' + scenario);
                    assert.equal(runs(jobs.deploy, context), allowed, 'deploy job ' + scenario);
                    assert.equal(runs(jobs.deploy, context) && runs(deploy, context), allowed, 'Pages ' + scenario);
                    context.steps.head.outputs.current = '';
                    assert.equal(runs(deploy, context), false, 'superseded ' + scenario);
                }
            }
        }
    }
});

test('the write job rechecks the event, branch and switch after a positive upstream output', () => {
    const context = { github: { event_name: 'pull_request', ref: 'refs/heads/main' },
        vars: { PAGES_ENABLED: 'true' }, needs: { verify: { outputs: { publish: 'true' } } } };
    assert.equal(runs(jobs.deploy, context), false);
    context.github = { event_name: 'push', ref: 'refs/heads/topic' };
    assert.equal(runs(jobs.deploy, context), false);
    context.github.ref = 'refs/heads/main';
    context.vars.PAGES_ENABLED = 'false';
    assert.equal(runs(jobs.deploy, context), false);
});


test('a delayed source revision never reaches Pages or the hosted check', t => {
    const dir = mkdtempSync(join(tmpdir(), 'pages-head-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const head = jobs.deploy.steps.find(step => step.id === 'head');
    const guarded = jobs.deploy.steps.slice(jobs.deploy.steps.indexOf(head) + 1);
    assert.deepEqual(guarded.map(step => step.uses?.split('@')[0] ?? step.run.match(/public_pages\.py (\w+)/)[1]),
        ['actions/deploy-pages', 'smoke']);
    const gh = join(dir, 'gh');
    writeFileSync(gh, '#!/bin/sh\nprintf "%s\\n" "$LATEST"\n');
    chmodSync(gh, 0o700);
    const output = join(dir, 'output');
    for (const [candidate, latest, allowed] of [['A', 'B', false], ['B', 'B', true],
                                              ['A', 'B', false], ['revert', 'revert', true]]) {
        writeFileSync(output, '');
        execFileSync('bash', ['-ec', head.run], { env: { ...process.env, PATH: dir + ':' + process.env.PATH,
            LATEST: latest, GITHUB_SHA: candidate, GITHUB_REPOSITORY: 'fixture/private',
            GITHUB_OUTPUT: output, GITHUB_STEP_SUMMARY: join(dir, 'summary') } });
        const current = readFileSync(output, 'utf8').trim().replace(/^current=/, '');
        const context = { steps: { head: { outputs: { current } } } };
        for (const step of guarded) assert.equal(runs(step, context), allowed);
    }
    assert.match(readFileSync(join(dir, 'summary'), 'utf8'), /Superseded by B/);
});

test('public Pages workflow steps', async t => {
    const dir = mkdtempSync(join(tmpdir(), 'pages-transport-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const site = jobs.verify.steps.find(step => step.id === 'site');
    const smoke = jobs.deploy.steps.at(-1);
    const audit = parse(readFileSync('.github/workflows/pages-audit.yml', 'utf8')).jobs.audit;
    const trusted = 'a'.repeat(64);
    const sha = 'b'.repeat(40);
    const context = { steps: { site: { outputs: { manifest: trusted } } } };
    const manifest = evaluate(jobs.verify.outputs.manifest, context);
    const needs = { verify: { outputs: { manifest } } };
    // Stand in for the public CLI at the workflow boundary, recording its actual inputs.
    writeFileSync(join(dir, 'python3'), `#!/bin/sh
set -eu
printf '%s\\n' "$@" >> "$ARGV"
printf '%s\\n' "\${LEAN_PLAYGROUND_URL:-}" > "$PG_ENV"
case "$2" in
  check) test -f "$3/release.json" ;;
  smoke) test "$3" = "$SERVED_SHA" ;;
  audit) exit "$AUDIT_RESULT" ;;
  *) exit 2 ;;
esac
`);
    writeFileSync(join(dir, 'sleep'), '#!/bin/sh\nexit 0\n');
    for (const exe of ['sleep', 'python3']) chmodSync(join(dir, exe), 0o700);
    const env = { ...process.env, PATH: dir + ':' + process.env.PATH, RUNNER_TEMP: dir, GITHUB_SHA: sha,
        ARGV: join(dir, 'args'), PG_ENV: join(dir, 'pg-env') };
    function runStep(step, overrides) {
        writeFileSync(env.ARGV, '');
        writeFileSync(env.PG_ENV, '');
        const result = spawnSync('bash', ['-ec', step.run], { env: { ...env, ...overrides }, encoding: 'utf8' });
        assert.ifError(result.error);
        return {
            code: result.status, stderr: result.stderr,
            args: readFileSync(env.ARGV, 'utf8').trim().split('\n'),
            playgroundUrl: readFileSync(env.PG_ENV, 'utf8').trim(),
        };
    }
    await t.test('the check before the Pages upload accepts an active Playground site only when LEAN_PLAYGROUND_URL matches', () => {
        const pgUrl = 'https://plbook-lean.duckdns.org';
        const deployPgEnv = evaluate(site.env.LEAN_PLAYGROUND_URL, { vars: { LEAN_PLAYGROUND_URL: pgUrl } });
        assert.equal(deployPgEnv, pgUrl);
        const probe = `
import hashlib, os, sys, tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, "tests")
sys.path.insert(0, "tools")
sys.path.insert(0, "verso")
from public_site import seal, write_site
import public_pages as pages
import release_site as release

with tempfile.TemporaryDirectory() as tmp:
    site = Path(tmp) / "site"
    commit = release.source_commit()
    write_site(site, commit)
    index = site / "index.html"
    index.write_text(index.read_text() + '<a href="${pgUrl}/#project=ToyJaxBook">Run</a>')
    seal(site, commit)
    digest = hashlib.sha256((site / "release.json").read_bytes()).hexdigest()
    with patch.object(release, "check_starters"), patch.object(release.check_site, "check"):
        pages.check(site, digest)
`;
        const withoutUrl = spawnSync('python3', ['-c', probe], {
            env: { ...process.env, LEAN_PLAYGROUND_URL: '' }, encoding: 'utf8',
        });
        assert.notEqual(withoutUrl.status, 0, 'the check must reject active Playground links when LEAN_PLAYGROUND_URL is unset');
        assert.match(withoutUrl.stderr, /unapproved external link/);

        const withUrl = spawnSync('python3', ['-c', probe], {
            env: { ...process.env, LEAN_PLAYGROUND_URL: deployPgEnv }, encoding: 'utf8',
        });
        assert.equal(withUrl.status, 0, withUrl.stderr);
    });
    await t.test('smoke passes the build digest and fails when the hosted SHA stays stale', () => {
        const expected = ['tools/public_pages.py', 'smoke', sha, trusted];
        for (const [served, code] of [[sha, 0], ['c'.repeat(40), 1]]) {
            const result = runStep(smoke, { EXPECTED_MANIFEST: evaluate(smoke.env.EXPECTED_MANIFEST, { needs }), SERVED_SHA: served });
            assert.equal(result.code, code, result.stderr);
            assert.ok(result.args.length >= expected.length);
            for (let i = 0; i < result.args.length; i += expected.length) {
                assert.deepEqual(result.args.slice(i, i + expected.length), expected);
            }
        }
    });
    await t.test('the enabled audit propagates its exit status', () => {
        const check = audit.steps.at(-1);
        assert.equal(runs(audit, { github: { repository_id: '1484306040' }, vars: { PAGES_ENABLED: 'true' } }), true);
        for (const code of [0, 1]) {
            const result = runStep(check, { AUDIT_RESULT: String(code) });
            assert.deepEqual(result.args, ['tools/public_pages.py', 'audit']);
            assert.equal(result.code, code);
        }
    });
});

// Lean setup of book.yml: cache keys, and when each cache is saved.
const ELAN_KEY = "elan-${{ runner.os }}-${{ hashFiles('verso/lean-toolchain', 'pilot/lean-toolchain') }}";
const VERSO_PREFIX = "verso-lake-${{ runner.os }}-${{ hashFiles('verso/lean-toolchain', 'verso/lake-manifest.json') }}-";
const cacheSteps = (steps, path) => steps.filter(step => step.uses?.split('@')[0].startsWith('actions/cache')
    && step.with?.path === path);

function evaluateStatus(expression, context, status) {
    const functions = ['success', 'failure', 'cancelled', 'always'].map(name => ({
        name, minArgs: 0, maxArgs: 0,
        call: () => new data.BooleanData(name === 'always' || name === status),
    }));
    const source = expression.replace(/^\$\{\{(.*)\}\}$/, '$1').trim();
    const parsed = new Parser(new Lexer(source).lex().tokens, Object.keys(context), functions).parse();
    return new Evaluator(parsed, contextValue(context), new Map(functions.map(fn => [fn.name, fn])))
        .evaluate().coerceString() === 'true';
}

test('book.yml keys the Lean caches on the pinned toolchain and manifest and saves them once', () => {
    const steps = jobs.verify.steps;
    const byId = id => steps.find(step => step.id === id);
    const elan = byId('elan-cache');
    assert.match(elan.uses, /^actions\/cache\/restore@[0-9a-f]{40}$/);
    assert.equal(elan.with.path, '~/.elan');
    assert.equal(elan.with.key, ELAN_KEY);
    const verso = byId('verso-cache');
    assert.match(verso.uses, /^actions\/cache\/restore@[0-9a-f]{40}$/);
    assert.equal(verso.with.key, VERSO_PREFIX + '${{ github.sha }}');
    assert.deepEqual(verso.with['restore-keys'].trim().split('\n'), [VERSO_PREFIX, 'verso-lake-${{ runner.os }}-']);
    // Only the cache steps above restore and the two saves below write.
    assert.deepEqual(cacheSteps(steps, '~/.elan'), [elan, steps[steps.indexOf(elan) + 2]]);
    assert.equal(cacheSteps(steps, 'verso/.lake').length, 2);
    const elanSave = steps[steps.indexOf(elan) + 2];
    assert.match(elanSave.uses, /^actions\/cache\/save@[0-9a-f]{40}$/);
    assert.equal(elanSave.with.key, '${{ steps.elan-cache.outputs.cache-primary-key }}');
    for (const [hit, saved] of [['true', false], ['false', true], ['', true]]) {
        const context = { steps: { 'elan-cache': { outputs: { 'cache-hit': hit } } } };
        assert.equal(evaluateStatus(elanSave.if, context, 'success'), saved, 'elan cache-hit ' + hit);
    }
    const versoSave = cacheSteps(steps, 'verso/.lake')[1];
    assert.match(versoSave.uses, /^actions\/cache\/save@[0-9a-f]{40}$/);
    assert.equal(versoSave.with.key, '${{ steps.verso-cache.outputs.cache-primary-key }}');
    assert.ok(steps.indexOf(versoSave) > steps.indexOf(byId('site')));
    // Saved after a failed check too, but never from a cancelled run, with packages fetched,
    // and not over the exact key it restored.
    for (const status of ['success', 'failure', 'cancelled']) {
        for (const deps of ['success', 'failure']) {
            for (const hit of ['true', 'false', '']) {
                const context = { steps: { 'verso-deps': { outcome: deps }, 'verso-cache': { outputs: { 'cache-hit': hit } } } };
                assert.equal(evaluateStatus(versoSave.if, context, status),
                    status !== 'cancelled' && deps === 'success' && hit !== 'true', [status, deps, hit].join(' '));
            }
        }
    }
});

test('reader-feedback-followup.yml only restores the Lean caches book.yml saves', () => {
    // It builds untrusted pull requests in the default branch's cache scope.
    const followup = parse(readFileSync('.github/workflows/reader-feedback-followup.yml', 'utf8'));
    for (const [name, job] of Object.entries(followup.jobs)) {
        for (const step of job.steps || []) {
            const action = step.uses?.split('@')[0];
            assert.ok(action !== 'actions/cache/save', name);
            assert.ok(action !== 'leanprover/lean-action', name);
            if (action === 'actions/cache') assert.ok(!['~/.elan', 'verso/.lake'].includes(step.with.path), name);
        }
    }
    const steps = followup.jobs.book.steps;
    const index = predicate => steps.findIndex(predicate);
    const [elan] = cacheSteps(steps, '~/.elan');
    const [verso] = cacheSteps(steps, 'verso/.lake');
    assert.match(elan.uses, /^actions\/cache\/restore@[0-9a-f]{40}$/);
    assert.match(verso.uses, /^actions\/cache\/restore@[0-9a-f]{40}$/);
    assert.equal(elan.with.key, ELAN_KEY);
    assert.equal(verso.with.key, VERSO_PREFIX + '${{ matrix.sha }}');
    assert.equal(verso.with['restore-keys'], jobs.verify.steps.find(step => step.id === 'verso-cache').with['restore-keys']);
    // The helpers run from the workflow's revision on the pull request checkout.
    const helpers = index(step => step.run?.includes('git show "$GITHUB_SHA:tools/$helper"'));
    const toolchain = index(step => step.run === 'sh "$RUNNER_TEMP/lean-tools/ci_lean.sh" toolchain');
    const deps = index(step => step.run === 'sh "$RUNNER_TEMP/lean-tools/ci_lean.sh" verso-deps');
    const verify = index(step => step.run?.includes('sh tools/ci_verify.sh'));
    for (const step of [steps[toolchain], steps[deps]]) {
        assert.equal(step.env.CI_LEAN_ROOT, '${{ github.workspace }}');
    }
    assert.ok(!steps.some(step => step.run?.includes('sh tools/ci_lean.sh')));
    assert.ok(0 < helpers && helpers < toolchain);
    assert.ok(steps.indexOf(elan) < toolchain && toolchain < steps.indexOf(verso));
    assert.ok(steps.indexOf(verso) < deps && deps < verify);
});

test('the follow-up sets up Lean for a pull request opened before tools/ci_lean.sh existed', t => {
    const steps = parse(readFileSync('.github/workflows/reader-feedback-followup.yml', 'utf8')).jobs.book.steps;
    const helpers = steps.find(step => step.run?.includes('git show "$GITHUB_SHA:tools/$helper"'));
    const toolchain = steps.find(step => step.run?.endsWith('ci_lean.sh" toolchain'));
    const dir = mkdtempSync(join(tmpdir(), 'followup-lean-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const repo = join(dir, 'repo');
    const git = (...args) => execFileSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.com', ...args],
        { cwd: repo, encoding: 'utf8' }).trim();
    execFileSync('mkdir', ['-p', join(repo, 'verso'), join(repo, 'pilot'), join(repo, 'tools'), join(dir, 'temp'),
        join(dir, 'elan', 'bin')]);
    git('init', '-q', '-b', 'main');
    writeFileSync(join(repo, 'verso', 'lean-toolchain'), 'leanprover/lean4:v4.36.0\n');
    writeFileSync(join(repo, 'pilot', 'lean-toolchain'), 'leanprover/lean4:v4.36.0\n');
    git('add', '.');
    git('commit', '-q', '-m', 'an older proposal base, without the helpers');
    const old = git('rev-parse', 'HEAD');
    for (const helper of ['ci_lean.sh', 'retry_network.sh']) {
        writeFileSync(join(repo, 'tools', helper), readFileSync(join('tools', helper)));
    }
    git('add', '.');
    git('commit', '-q', '-m', 'the workflow revision');
    const workflowSha = git('rev-parse', 'HEAD');
    git('checkout', '-q', old);  // the pull request head the job checks out
    writeFileSync(join(dir, 'elan', 'bin', 'elan'), '#!/bin/sh\necho "$*" >> "$ELAN_LOG"\n');
    chmodSync(join(dir, 'elan', 'bin', 'elan'), 0o755);
    const env = { ...process.env, GITHUB_SHA: workflowSha, RUNNER_TEMP: join(dir, 'temp'),
        ELAN_HOME: join(dir, 'elan'), ELAN_LOG: join(dir, 'elan.log'), CI_LEAN_ROOT: repo, GITHUB_PATH: join(dir, 'path') };
    for (const step of [helpers, toolchain]) {
        execFileSync('sh', ['-ec', step.run], { cwd: repo, env, stdio: 'pipe' });
    }
    assert.deepEqual(readFileSync(join(dir, 'elan.log'), 'utf8').trim().split('\n'),
        ['toolchain install leanprover/lean4:v4.36.0', 'toolchain list']);
    assert.equal(git('status', '--porcelain'), '');
});
