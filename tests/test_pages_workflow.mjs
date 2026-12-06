import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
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

test('only a gated main push can upload or enter the Pages deployment job', t => {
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
                    const allowed = event === 'push' && ref === 'refs/heads/main' &&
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
