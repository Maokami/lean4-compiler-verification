import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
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
    for (const name of ['DISCUSSIONS_REPO_ID', 'DISCUSSIONS_CATEGORY_ID', 'DISCUSSIONS_CHAPTER_CATEGORY_ID']) {
        assert.equal(site.env[name], '${{ vars.' + name + ' }}', name);
    }
    const script = readFileSync('tools/ci_verify.sh', 'utf8');
    for (const command of ['sh tools/verify.sh', 'python3 tools/release_site.py build "$site"',
                           'node tests/test_release_browser.cjs "$site"', 'node tests/test_feedback_browser.cjs "$site"',
                           'node tests/test_discussion_browser.cjs "$site"',
                           'node tests/test_stale_browser.cjs', 'python3 tools/release_site.py verify "$site"']) {
        assert.ok(script.includes(command), command);
    }
    const lean = jobs.verify.steps.find(step => step.uses?.startsWith('leanprover/lean-action@'));
    assert.equal(lean.with['lake-package-directory'], 'verso');
    const audit = parse(readFileSync('.github/workflows/pages-audit.yml', 'utf8'));
    for (const config of [...Object.values(jobs), ...Object.values(audit.jobs)]) {
        for (const step of config.steps.filter(step => step.uses)) {
            assert.match(step.uses, /^[\w.-]+\/[\w.-]+@[0-9a-f]{40}$/, step.uses);
        }
    }
});

test('only a gated main push or manual run can upload or enter the Pages deployment job', t => {
    const upload = onlyAction('actions/upload-artifact', 'verify');
    const deploy = jobs.deploy.steps.find(step => step.id === 'publish');
    const download = onlyAction('actions/download-artifact', 'deploy');
    assert.equal(download.with['artifact-ids'], '${{ needs.verify.outputs.artifact }}');
    assert.equal(jobs.verify.outputs.artifact, '${{ steps.upload.outputs.artifact-id }}');
    assert.deepEqual(jobs.deploy.permissions, { actions: 'read', contents: 'read' });
    assert.deepEqual(workflow.permissions, { contents: 'read' });
    assert.equal(jobs.verify.permissions, undefined);
    assert.equal(jobs.verify.environment, undefined);
    assert.equal(jobs.deploy.environment.name, 'public-book');
    assert.equal(jobs.deploy.environment.url, 'https://maokami.github.io/lean4-compiler-verification-public/');
    assert.ok(!JSON.stringify(jobs.verify).includes('secrets.'));
    assert.deepEqual(jobs.deploy.steps.filter(step => JSON.stringify(step).includes('secrets.')), [deploy]);
    assert.equal(deploy.env.BOOK_PUBLIC_DEPLOY_KEY, '${{ secrets.BOOK_PUBLIC_DEPLOY_KEY }}');
    const dir = mkdtempSync(join(tmpdir(), 'pages-gate-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const output = join(dir, 'github-output');
    assert.equal(jobs.deploy.needs, 'verify');
    for (const event of ['pull_request', 'push', 'workflow_dispatch']) {
        for (const ref of ['refs/pull/1/merge', 'refs/heads/main', 'refs/heads/topic']) {
            for (const repository of ['1484306040', '1']) {
                for (const enabled of ['true', 'false', '']) {
                    const context = { github: { event_name: event, ref }, vars: { BOOK_PUBLIC_PAGES_ENABLED: enabled } };
                    writeFileSync(output, '');
                    execFileSync('sh', ['-ec', gate.run], { env: {
                        ...process.env, GITHUB_OUTPUT: output, GITHUB_EVENT_NAME: event, GITHUB_REF: ref,
                        GITHUB_REPOSITORY_ID: repository, BOOK_PUBLIC_PAGES_ENABLED: evaluate(gate.env.BOOK_PUBLIC_PAGES_ENABLED, context),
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
        vars: { BOOK_PUBLIC_PAGES_ENABLED: 'true' }, needs: { verify: { outputs: { publish: 'true' } } } };
    assert.equal(runs(jobs.deploy, context), false);
    context.github = { event_name: 'push', ref: 'refs/heads/topic' };
    assert.equal(runs(jobs.deploy, context), false);
    context.github.ref = 'refs/heads/main';
    context.vars.BOOK_PUBLIC_PAGES_ENABLED = 'false';
    assert.equal(runs(jobs.deploy, context), false);
});


test('a delayed source revision never reaches the public key or hosted check', t => {
    const dir = mkdtempSync(join(tmpdir(), 'pages-head-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const head = jobs.deploy.steps.find(step => step.id === 'head');
    const publisher = jobs.deploy.steps.find(step => step.id === 'publish');
    const smoke = jobs.deploy.steps.find(step => step.run?.includes('public_pages.py smoke'));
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
        assert.equal(runs(publisher, context), allowed);
        assert.equal(runs(smoke, context), allowed);
    }
    assert.match(readFileSync(join(dir, 'summary'), 'utf8'), /Superseded by B/);
});

test('public Pages workflow steps', async t => {
    const dir = mkdtempSync(join(tmpdir(), 'pages-transport-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const publisher = jobs.deploy.steps.find(step => step.id === 'publish');
    const smoke = jobs.deploy.steps.at(-1);
    const audit = parse(readFileSync('.github/workflows/pages-audit.yml', 'utf8')).jobs.audit;
    const trusted = 'a'.repeat(64);
    const sha = 'b'.repeat(40);
    const context = { steps: { site: { outputs: { manifest: trusted } } } };
    const manifest = evaluate(jobs.verify.outputs.manifest, context);
    const needs = { verify: { outputs: { manifest } } };
    const download = join(dir, 'reader-edition');
    mkdirSync(download);
    writeFileSync(join(download, 'release.json'), '{"origin":"download"}');
    // Stand in for the public CLI at the workflow boundary, recording its actual inputs.
    writeFileSync(join(dir, 'python3'), `#!/bin/sh
set -eu
printf '%s\\n' "$@" >> "$ARGV"
case "$2" in
  publish)
    $GIT_SSH_COMMAND -G github.com > "$SSH_CONFIG"
    known=$(awk '$1 == "userknownhostsfile" { print $2 }' "$SSH_CONFIG")
    ssh-keygen -F github.com -f "$known" | ssh-keygen -lf - > "$FINGERPRINT" ;;
  smoke) test "$3" = "$SERVED_SHA" ;;
  audit) exit "$AUDIT_RESULT" ;;
  *) exit 2 ;;
esac
`);
    writeFileSync(join(dir, 'sleep'), '#!/bin/sh\nexit 0\n');
    for (const exe of ['sleep', 'python3']) chmodSync(join(dir, exe), 0o700);
    const env = { ...process.env, PATH: dir + ':' + process.env.PATH, RUNNER_TEMP: dir, GITHUB_SHA: sha,
        ARGV: join(dir, 'args'), SSH_CONFIG: join(dir, 'config'), FINGERPRINT: join(dir, 'fingerprint') };
    function runStep(step, overrides) {
        writeFileSync(env.ARGV, '');
        const result = spawnSync('bash', ['-ec', step.run], { env: { ...env, ...overrides }, encoding: 'utf8' });
        assert.ifError(result.error);
        return { code: result.status, stderr: result.stderr, args: readFileSync(env.ARGV, 'utf8').trim().split('\n') };
    }
    await t.test('publish passes the build digest and pins the GitHub SSH key', () => {
        const published = runStep(publisher, { EXPECTED_MANIFEST: evaluate(publisher.env.EXPECTED_MANIFEST, { needs }),
            BOOK_PUBLIC_DEPLOY_KEY: 'fixture' });
        assert.equal(published.code, 0, published.stderr);
        assert.deepEqual(published.args, ['tools/public_pages.py', 'publish', download, trusted]);
        const config = readFileSync(env.SSH_CONFIG, 'utf8');
        assert.match(config, /^stricthostkeychecking (yes|true)$/m);
        assert.match(config, /^globalknownhostsfile \/dev\/null$/m);
        assert.match(config, /^userknownhostsfile \S+$/m);
        const fingerprints = readFileSync(env.FINGERPRINT, 'utf8').trim().split('\n');
        assert.deepEqual(fingerprints.map(line => line.split(' ')[1]), ['SHA256:+DiY3wvvV6TuJJhbpZisF/zLDA0zPMSvHdkr4UvCOqU']);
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
        assert.equal(runs(audit, { github: { repository_id: '1484306040' }, vars: { BOOK_PUBLIC_PAGES_ENABLED: 'true' } }), true);
        for (const code of [0, 1]) {
            const result = runStep(check, { AUDIT_RESULT: String(code) });
            assert.deepEqual(result.args, ['tools/public_pages.py', 'audit']);
            assert.equal(result.code, code);
        }
    });
});
