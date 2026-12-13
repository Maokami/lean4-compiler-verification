// Pull request follow-ups without pull_request_target (textbook-template v0.4.0,
// docs/pull-request-target.ko.md there). Evaluates the job conditions and run names of the
// workflows woken by PR activity with GitHub's expression engine.
// Usage: copy next to node_modules with yaml and @actions/expressions (tools/ci_verify.sh does).
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { test } from 'node:test';
import { Evaluator, Lexer, Parser, data } from '@actions/expressions';
import { parse } from 'yaml';

const PRODUCER = '.github/workflows/pr-activity.yml';
const REPO = 'Maokami/lean4-compiler-verification';
const load = name => parse(readFileSync(`.github/workflows/${name}`, 'utf8'));
const functions = [{ name: 'cancelled', minArgs: 0, maxArgs: 0, call: () => new data.BooleanData(false) }];

function evaluate(expression, contexts) {
    const source = String(expression).trim().replace(/^\$\{\{([\s\S]*)\}\}$/, '$1');
    const parsed = new Parser(new Lexer(source).lex().tokens, Object.keys(contexts), functions).parse();
    const values = JSON.parse(JSON.stringify(contexts), data.reviver);
    return new Evaluator(parsed, values, new Map(functions.map(fn => [fn.name, fn]))).evaluate();
}
const runs = (job, contexts) => job.if === undefined || evaluate(job.if, contexts).coerceString() === 'true';

function workflowRun(changes = {}) {
    return {
        name: 'PR activity', path: PRODUCER, event: 'pull_request', conclusion: 'success',
        head_branch: 'proposal', head_repository: { full_name: REPO }, display_title: 'Fix chapter 2',
        actor: { type: 'User' }, ...changes,
    };
}
function contexts(event_name, run, outputs = {}, extra = {}) {
    return {
        github: { event_name, repository: REPO, event: { workflow_run: run, inputs: extra.inputs ?? {} }, actor: 'reader' },
        needs: {
            pr_event: { result: outputs.valid === undefined ? 'skipped' : 'success', outputs },
            plan: { result: 'success', outputs: { wake_queue: 'true', has_prs: 'true' } },
        },
        inputs: extra.inputs ?? {},
    };
}
const valid = { valid: 'true', number: '30', same_repo: 'true', state_change: 'true' };

test('no workflow uses pull_request_target; PR activity is a read-only signal', () => {
    for (const name of readdirSync('.github/workflows').filter(n => /\.ya?ml$/.test(n))) {
        assert.ok(!Object.keys(load(name).on ?? load(name)[true] ?? {}).includes('pull_request_target'), name);
    }
    const producer = load('pr-activity.yml');
    assert.equal(producer.name, 'PR activity');
    assert.deepEqual(producer.permissions, {});
    assert.deepEqual(producer.on.pull_request.branches, ['main']);
    assert.deepEqual(producer.jobs.record.steps.map(step => Object.keys(step)), [['run']]);
    for (const name of ['maintenance-dispatch.yml', 'maintenance-status.yml', 'reader-feedback-followup.yml']) {
        assert.ok(load(name).on.workflow_run.workflows.includes('PR activity'), name);
    }
});

test('pr_event runs only for the PR activity file and reads nothing from the run but its id', () => {
    for (const name of ['maintenance-dispatch.yml', 'reader-feedback-followup.yml']) {
        const job = load(name).jobs.pr_event;
        assert.deepEqual(job.permissions, { actions: 'read', contents: 'read', issues: 'read', 'pull-requests': 'read' });
        const read = job.steps.at(-1);
        assert.equal(read.run, 'python3 scripts/pr_event.py');
        assert.deepEqual(Object.keys(read.env).sort(), ['GH_TOKEN', 'RUN_ID']);
        assert.equal(read.env.RUN_ID, '${{ github.event.workflow_run.id }}');
        assert.equal(runs(job, contexts('workflow_run', workflowRun())), true, name);
        // A fork's own PR activity still runs pr_event; the API decides what it may do.
        assert.equal(runs(job, contexts('workflow_run', workflowRun({ head_repository: { full_name: 'reader/fork' } }))), true);
        for (const change of [{ path: '.github/workflows/other.yml' }, { event: 'push' }]) {
            assert.equal(runs(job, contexts('workflow_run', workflowRun(change))), false, JSON.stringify(change));
        }
        assert.equal(runs(job, contexts('workflow_dispatch', {})), false);
    }
});

test('maintenance dispatch needs a resolved human state change', () => {
    const job = load('maintenance-dispatch.yml').jobs.dispatch;
    assert.equal(job.needs, 'pr_event');
    assert.equal(runs(job, contexts('workflow_run', workflowRun(), valid)), true);
    for (const outputs of [{ ...valid, valid: 'false' }, { ...valid, state_change: 'false' }]) {
        assert.equal(runs(job, contexts('workflow_run', workflowRun(), outputs)), false, JSON.stringify(outputs));
    }
    assert.equal(runs(job, contexts('workflow_run', workflowRun({ actor: { type: 'Bot' } }), valid)), false);
});

test('follow-up planning: PR activity, other producers and dispatches', () => {
    const { jobs } = load('reader-feedback-followup.yml');
    const plan = jobs.plan;
    assert.equal(plan.needs, 'pr_event');
    assert.equal(plan.steps.at(-1).env.PR_NUMBER, '${{ needs.pr_event.outputs.number || inputs.pull_request }}');
    const cases = [
        ['PR activity resolved', contexts('workflow_run', workflowRun(), valid), true],
        ['PR activity unresolved', contexts('workflow_run', workflowRun(), { ...valid, valid: 'false' }), false],
        ['fork PR activity resolved', contexts('workflow_run', workflowRun({ head_repository: { full_name: 'reader/fork' } }),
            { ...valid, same_repo: 'false' }), true],
        ['AI review on main', contexts('workflow_run', workflowRun({ name: 'Continuous reader feedback', path: '.github/workflows/reader-feedback.lock.yml',
            event: 'issues', head_branch: 'main', conclusion: 'failure' })), true],
        ['main publication', contexts('workflow_run', workflowRun({ name: 'Verify textbook', path: '.github/workflows/book.yml',
            event: 'push', head_branch: 'main' })), true],
        ['pull request verification', contexts('workflow_run', workflowRun({ name: 'Verify textbook', path: '.github/workflows/book.yml',
            event: 'pull_request', head_branch: 'main' })), false],
        ['fork producer', contexts('workflow_run', workflowRun({ name: 'Continuous Korean translation', path: '.github/workflows/korean-translation.lock.yml',
            event: 'schedule', head_branch: 'main', head_repository: { full_name: 'reader/fork' } })), false],
        ['recovery dispatch', contexts('workflow_dispatch', {}, {}, { inputs: { pull_request: '30' } }), true],
    ];
    for (const [label, ctx, expected] of cases) assert.equal(runs(plan, ctx), expected, label);
    // pr_event is skipped outside PR activity; the jobs below plan must still run.
    for (const name of ['resume_queue', 'book']) {
        assert.equal(runs(jobs[name], contexts('workflow_run', workflowRun({ name: 'Verify textbook' }))), true, name);
        const failed = contexts('workflow_run', workflowRun());
        failed.needs.plan.result = 'failure';
        assert.equal(runs(jobs[name], failed), false, name);
    }
});

test('completed runs are identified by workflow file, not by workflow_run.name', () => {
    // workflow_run.name carries the producer's run-name, like display_title (template v0.5.1,
    // actions/runner#4141), so a run name equal to a workflow name proves nothing.
    const plan = load('reader-feedback-followup.yml').jobs.plan;
    const named = (path, changes = {}) => contexts('workflow_run', workflowRun({ path, head_branch: 'main', ...changes }));
    assert.equal(runs(plan, named('.github/workflows/book.yml', { name: 'Verify textbook', event: 'pull_request' })), false);
    assert.equal(runs(plan, named('.github/workflows/book.yml', { name: 'Docs', display_title: 'Docs', event: 'pull_request' })), false);
    assert.equal(runs(plan, named('.github/workflows/book.yml', { name: 'Docs', display_title: 'Docs', event: 'push' })), true);
    // A PR revision run checks out the PR branch; only that workflow file may run off main.
    const revision = { name: 'Continuous PR revision', display_title: 'Continuous PR revision', event: 'workflow_dispatch',
        head_branch: 'proposal' };
    assert.equal(runs(plan, named('.github/workflows/pr-revision.lock.yml', revision)), true);
    assert.equal(runs(plan, named('.github/workflows/reader-feedback.lock.yml', revision)), false);
    const verify = load('maintenance-publication.yml').jobs.verify;
    const triage = changes => contexts('workflow_run', workflowRun({ name: 'Continuous issue and PR triage',
        display_title: 'Continuous issue and PR triage', path: '.github/workflows/maintenance-triage.lock.yml',
        event: 'workflow_dispatch', head_branch: 'main', ...changes }));
    assert.equal(runs(verify, triage()), true);
    assert.equal(runs(verify, triage({ path: '.github/workflows/reader-feedback.lock.yml' })), false);
    assert.equal(runs(verify, triage({ conclusion: 'failure' })), false);
});

test('follow-up run names are the receipts reconcile reads', () => {
    const runName = load('reader-feedback-followup.yml')['run-name'];
    const name = ctx => evaluate(runName, ctx).coerceString();
    assert.equal(name(contexts('workflow_dispatch', {}, {}, { inputs: { pull_request: '30' } })), 'Recover PR #30 follow-up');
    // A recovery that a public wake-up requested can only recover the notice; its receipt has another name.
    assert.equal(name(contexts('workflow_dispatch', {}, {}, { inputs: { pull_request: '30', resume_queue: 'true' } })),
        'Recover PR #30 follow-up');
    assert.equal(name(contexts('workflow_dispatch', {}, {}, { inputs: { pull_request: '30', resume_queue: 'false' } })),
        'Recover PR #30 notice');
    assert.equal(name(contexts('workflow_run', workflowRun({ head_repository: { full_name: 'reader/fork' } }))),
        'PR activity (reader/fork) - Fix chapter 2');
    assert.equal(name(contexts('workflow_run', workflowRun({ name: 'Verify textbook', path: '.github/workflows/book.yml' }))),
        'Reader feedback checks and decisions');
    assert.equal(name(contexts('workflow_dispatch', {}, {}, { inputs: { published_sha: 'a'.repeat(40) } })),
        'Reader feedback checks and decisions');
    // automation_reconcile.verification_recovery dispatches as github-actions[bot] with retry_failed=false.
    const bot = inputs => { const ctx = contexts('workflow_dispatch', {}, {}, { inputs }); ctx.github.actor = 'github-actions[bot]'; return ctx; };
    assert.equal(name(bot({ retry_failed: 'false' })), 'Recover missing textbook verification');
    assert.equal(name(bot({ retry_failed: 'true' })), 'Reader feedback checks and decisions');
    assert.equal(name(bot({ retry_failed: 'false', pull_request: '30' })), 'Recover PR #30 follow-up');
    assert.equal(name(contexts('workflow_dispatch', {}, {}, { inputs: { retry_failed: 'false' } })),
        'Reader feedback checks and decisions');
});

test('a follow-up of a public-event producer is titled as notices only (issue #38)', () => {
    // Real completed runs of this repository (tests/fixtures/workflow_run, see test_public_origin.py).
    const fixture = name => JSON.parse(readFileSync(`tests/fixtures/workflow_run/${name}.json`, 'utf8'));
    const workflow = load('reader-feedback-followup.yml');
    const title = run => {
        const ctx = contexts('workflow_run', run);
        ctx.github.repository_owner = 'Maokami';
        return [evaluate(workflow['run-name'], ctx).coerceString(), runs(workflow.jobs.plan, ctx)];
    };
    const notices = 'Reader feedback notices (public event)';
    const checks = 'Reader feedback checks and decisions';
    // Notices still go out: plan runs, and feedback_actions.trusted_origin() selects no PR to verify.
    assert.deepEqual(title(fixture('reader-feedback-issue-comment-by-bot')), [notices, true]);
    assert.deepEqual(title(fixture('pr-revision-issue-comment-by-bot')), [notices, true]);
    const owner = fixture('reader-feedback-issue-by-owner');
    assert.deepEqual(title(owner), [checks, true]);
    const reader = { login: 'reader', type: 'User' };
    assert.equal(title({ ...owner, actor: reader, triggering_actor: reader })[0], notices);
    // An owner re-run of a reader's run stays public.
    assert.equal(title({ ...owner, actor: reader })[0], notices);
    for (const event of ['push', 'schedule', 'workflow_dispatch']) {
        assert.equal(title({ ...fixture('reader-feedback-issue-comment-by-bot'), event })[0], checks, event);
    }
    // PR activity keeps its own title; pr_event names the one PR it may act on.
    assert.equal(title(workflowRun({ actor: reader, triggering_actor: reader }))[0], 'PR activity (Maokami/lean4-compiler-verification) - Fix chapter 2');
});

test('a PR activity follow-up and the recovery of the same PR share one concurrency group', () => {
    const workflow = load('reader-feedback-followup.yml');
    // A string with an embedded ${{ }} expression, as GitHub interpolates it.
    const group = ctx => workflow.concurrency.group.replace(/\$\{\{([\s\S]*?)\}\}/g,
        (_, expression) => evaluate(expression, ctx).coerceString());
    const fork = { head_repository: { full_name: 'reader/fork' }, head_branch: 'fix' };
    const fast = group(contexts('workflow_run', workflowRun(fork)));
    // automation_reconcile.pr_head gives the same owner/name:branch value.
    const recovery = group(contexts('workflow_dispatch', {}, {}, { inputs: { pull_request: '30', pr_head: 'reader/fork:fix' } }));
    assert.equal(fast, 'reader-feedback-followup-pr-reader/fork:fix');
    assert.equal(recovery, fast);
    assert.notEqual(group(contexts('workflow_run', workflowRun({ head_branch: 'fix' }))), fast);
    // The queue resumption itself is also serialized per PR, after a recheck.
    const resume = workflow.jobs.resume_queue;
    assert.equal(resume.concurrency.group, 'reader-feedback-resume-queue-pr-${{ needs.plan.outputs.number }}');
    assert.equal(resume.concurrency['cancel-in-progress'], false);
    assert.equal(resume.steps.at(-1).run, 'python3 scripts/feedback_actions.py --resume-queue');
    // The step records its commit-status receipt on the PR head (template v0.4.1, DT #75).
    assert.deepEqual(resume.permissions, { actions: 'write', contents: 'read', 'pull-requests': 'read', statuses: 'write' });
    assert.equal(workflow.jobs.plan.outputs.number, '${{ steps.plan.outputs.number }}');
});

test('every wake-up reaches the reconcile job, which recovers closed proposals', () => {
    // Template v0.4.1: closed-PR recovery runs on every event; automation_reconcile.paid_wakeup
    // limits the weekly review request to the schedule and a manual run.
    const job = load('maintenance-status.yml').jobs.reconcile;
    assert.equal(job.if, undefined);
    // It reads open bot PRs and their Textbook verification status to recover a missing one.
    assert.deepEqual(job.permissions, { actions: 'write', contents: 'read', 'pull-requests': 'read', statuses: 'read' });
    // Independent review of c8cf6a7: a public wake-up must not replace a pending scheduled or
    // manual reconcile, the only one that requests verification recovery.
    const workflow = load('maintenance-status.yml');
    assert.equal(workflow.concurrency, undefined);
    const group = event_name => job.concurrency.group.replace(/\$\{\{([\s\S]*?)\}\}/g,
        (_, expression) => evaluate(expression, { github: { event_name } }).coerceString());
    for (const event of ['schedule', 'workflow_dispatch']) assert.equal(group(event), 'maintenance-reconcile-trusted', event);
    for (const event of ['issues', 'issue_comment', 'workflow_run']) assert.equal(group(event), 'maintenance-reconcile-public', event);
    assert.equal(job.concurrency['cancel-in-progress'], false);
    assert.equal(workflow.jobs.refresh.concurrency.group, 'maintenance-live-status');
});

test('a finished follow-up cannot replace a waiting App triage dispatch', () => {
    // PL #121: a default-branch PR activity follow-up woke triage by workflow_run and replaced
    // the App's waiting workflow_dispatch in one concurrency group. Here triage has no
    // workflow_run trigger, and queue: max keeps every waiting run instead of replacing it.
    for (const name of ['maintenance-triage.md', 'maintenance-triage.lock.yml']) {
        const text = readFileSync(`.github/workflows/${name}`, 'utf8');
        const doc = name.endsWith('.md') ? parse(text.split(/^---$/m)[1]) : parse(text);
        assert.equal(doc.on.workflow_run, undefined, name);
        assert.deepEqual(Object.keys(doc.on).filter(key => !['roles', 'permissions', 'steps'].includes(key)).sort(),
            ['issue_comment', 'issues', 'workflow_dispatch'], name);
        assert.equal(doc.concurrency.queue, 'max', name);
        assert.equal(doc.concurrency['cancel-in-progress'], false, name);
    }
});
