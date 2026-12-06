import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { Evaluator, Lexer, Parser, data } from '@actions/expressions';
import { parse } from 'yaml';

const { jobs } = parse(readFileSync('.github/workflows/book.yml', 'utf8'));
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
    const pack = jobs.verify.steps.find(step => step.id === 'pack');
    const upload = onlyAction('actions/upload-artifact', 'verify');
    const deploy = onlyAction('actions/deploy-pages', 'deploy');
    const dir = mkdtempSync(join(tmpdir(), 'pages-gate-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    const output = join(dir, 'github-output');
    assert.equal(jobs.deploy.needs, 'verify');
    for (const event of ['pull_request', 'push', 'workflow_dispatch']) {
        for (const ref of ['refs/pull/1/merge', 'refs/heads/main', 'refs/heads/topic']) {
            for (const repository of ['1484306040', '1']) {
                for (const enabled of ['true', 'false', '']) {
                    const context = { github: { event_name: event, ref }, vars: { BOOK_PAGES_ENABLED: enabled } };
                    writeFileSync(output, '');
                    execFileSync('sh', ['-ec', gate.run], { env: {
                        ...process.env, GITHUB_OUTPUT: output, GITHUB_EVENT_NAME: event, GITHUB_REF: ref,
                        GITHUB_REPOSITORY_ID: repository, BOOK_PAGES_ENABLED: evaluate(gate.env.BOOK_PAGES_ENABLED, context),
                    } });
                    const [, publish] = /^publish=(true|false)\n$/.exec(readFileSync(output, 'utf8'));
                    context.steps = { gate: { outputs: { publish } }, head: { outputs: { current: 'true' } } };
                    context.needs = { verify: { outputs: { publish: evaluate(jobs.verify.outputs.publish, context) } } };
                    const allowed = event === 'push' && ref === 'refs/heads/main' &&
                        repository === '1484306040' && enabled === 'true';
                    const scenario = [event, ref, repository, enabled].join(' ');
                    assert.equal(runs(pack, context), allowed, 'pack ' + scenario);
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
        vars: { BOOK_PAGES_ENABLED: 'true' }, needs: { verify: { outputs: { publish: 'true' } } } };
    assert.equal(runs(jobs.deploy, context), false);
    context.github = { event_name: 'push', ref: 'refs/heads/topic' };
    assert.equal(runs(jobs.deploy, context), false);
    context.github.ref = 'refs/heads/main';
    context.vars.BOOK_PAGES_ENABLED = 'false';
    assert.equal(runs(jobs.deploy, context), false);
});
