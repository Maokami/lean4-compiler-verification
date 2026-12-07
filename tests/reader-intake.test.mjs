import assert from 'node:assert/strict';
import { DatabaseSync } from 'node:sqlite';
import { test } from 'node:test';
import worker, { ReaderIntake } from '../reader-intake/worker.mjs';

const origin = 'https://maokami.github.io';
const site = origin + '/lean4-compiler-verification-public';
const repository = 'Maokami/lean4-compiler-verification';
const revision = 'a'.repeat(40);
const app = 'lean4-compiler-reader-intake[bot]';
const verified = {success: true, hostname: 'maokami.github.io', action: 'reader-feedback'};
const submission = overrides => ({
  id: crypto.randomUUID(), mode: 'correction', edition: 'ko', chapter: '01',
  anchor: 'ch01-s4', revision, title: '표기 정정', text: '설명을 고쳐 주세요.',
  quote: '원문의 식', consent: true, token: 'test-token', ...overrides,
});

function setup({create, verify, rate = true, manifest, signingKey, mint = 201, runtime, local} = {}) {
  const database = new DatabaseSync(':memory:');
  const sql = {exec(query, ...bindings) {
    const statement = database.prepare(query);
    const rows = statement.columns().length ? statement.all(...bindings) : (statement.run(...bindings), []);
    return {toArray: () => rows};
  }};
  const storage = {sql, sync: async () => {}};
  const issues = [], calls = [];
  const env = {
    TURNSTILE_SECRET: 'test-secret', GITHUB_APP_CLIENT_ID: 'test-client',
    GITHUB_INSTALLATION_ID: '1', GITHUB_APP_SLUG: 'lean4-compiler-reader-intake',
    GITHUB_APP_PRIVATE_KEY: signingKey?.pem ?? '', INTAKE_RATE: {limit: async () => ({success: rate})},
    ...(local ? {ALLOW_LOCAL_ORIGIN: 'true'} : {}),
  };
  async function fakeFetch(input, options) {
    const url = new URL(input);
    calls.push(url.pathname);
    assert.equal(options.redirect, 'manual');
    if (url.hostname === 'challenges.cloudflare.com') {
      assert.equal(JSON.parse(options.body).secret, 'test-secret');
      return typeof verify === 'function' ? verify(JSON.parse(options.body).response) : Response.json(verify ?? verified);
    }
    if (url.origin === origin) {
      assert.match(url.pathname, /^\/lean4-compiler-verification-public\/(ko\/)?chapter-0[1-6]\/reader-location\.json$/);
      if (manifest) return manifest(url);
      return Response.json({revision, anchors: ['ch01-s4', 'ch01']});
    }
    if (url.pathname === '/app/installations/1/access_tokens') {
      const [head, body, signature] = options.headers.Authorization.replace('Bearer ', '').split('.');
      assert.equal(JSON.parse(Buffer.from(head, 'base64url')).alg, 'RS256');
      assert.equal(JSON.parse(Buffer.from(body, 'base64url')).iss, 'test-client');
      assert.ok(await crypto.subtle.verify('RSASSA-PKCS1-v1_5', signingKey.publicKey,
        Buffer.from(signature, 'base64url'), Buffer.from(head + '.' + body)));
      assert.deepEqual(JSON.parse(options.body), {repositories: ['lean4-compiler-verification'], permissions: {issues: 'write'}});
      return Response.json({token: 'test-installation'}, {status: mint});
    }
    assert.equal(options.headers.Authorization, 'Bearer test-installation');
    assert.equal(url.pathname, '/repos/' + repository + '/issues');
    if (options.method !== 'POST') return Response.json(issues);
    const payload = JSON.parse(options.body);
    const issue = {
      ...payload, user: {login: app, type: 'Bot'},
      labels: payload.labels.map(name => ({name})), number: issues.length + 1,
    };
    issue.html_url = 'https://github.com/' + repository + '/issues/' + issue.number;
    return create ? create(issue, issues) : (issues.push(issue), Response.json(issue, {status: 201}));
  }
  if (runtime) {
    runtime.mock.method(globalThis, 'fetch', function (...args) {
      assert.equal(this, globalThis);
      return fakeFetch(...args);
    });
  }
  const object = new ReaderIntake({storage}, env, runtime ? undefined : fakeFetch,
    signingKey ? undefined : async () => 'test-installation');
  env.INTAKE = {getByName: () => ({fetch: request => object.fetch(request)})};
  function post(payload, headers = {Origin: origin}) {
    return worker.fetch(new Request('https://feedback.invalid/submit', {
      method: 'POST',
      headers: {'Content-Type': 'application/json', 'CF-Connecting-IP': '192.0.2.1', ...headers},
      body: JSON.stringify(payload),
    }), env, undefined, fakeFetch);
  }
  return {post, issues, calls, object, env, fakeFetch,
    changes: () => database.prepare('SELECT total_changes() AS count').get().count};
}

test('a recheck cannot declare an original request still waiting at Siteverify unsent', async () => {
  const started = Promise.withResolvers();
  const finish = Promise.withResolvers();
  let manifestReads = 0;
  const {post, issues} = setup({
    async verify(token) {
      if (token === 'original') {
        started.resolve();
        await finish.promise;
      }
      return Response.json(verified);
    },
    manifest() {
      if (++manifestReads === 1) return new Response('', {status: 503});
      return Response.json({revision, anchors: ['ch01-s4']});
    },
  });
  const payload = submission({token: 'original'});
  const original = post(payload);
  await started.promise;
  const retry = await post({...payload, token: 'retry', retry: true});
  finish.resolve();
  assert.deepEqual(await retry.json(), {status: 'unknown'});
  assert.equal((await original).status, 200);
  assert.equal((await post({...payload, token: 'again', retry: true})).status, 200);
  assert.equal(issues.length, 1);
});

test('malformed Siteverify responses block this request before intake', async () => {
  const {post, calls, changes} = setup({verify: () => new Response('not JSON')});
  const payload = submission();
  for (const retry of [false, true]) {
    const response = await post({...payload, retry});
    assert.equal(response.status, 503);
    assert.deepEqual(await response.json(), {status: 'blocked'});
  }
  assert.deepEqual(calls, Array(2).fill('/turnstile/v0/siteverify'));
  assert.equal(changes(), 0);
});

test('the current anchor with an older revision is rejected without a GitHub call', async () => {
  const {post, issues, calls} = setup();
  const response = await post(submission({revision: 'b'.repeat(40)}));
  assert.equal(response.status, 422);
  assert.deepEqual(await response.json(), {status: 'not_sent', reason: 'location'});
  assert.equal(issues.length, 0);
  assert.equal(calls.length, 2);
});

test('a lost location rejection remains definitive for that ID after the manifest changes', async () => {
  const anchor = submission().anchor;
  const previous = 'b'.repeat(40);
  let published = revision;
  const {post, issues, calls} = setup({manifest: () => Response.json({revision: published, anchors: [anchor]})});
  const payload = submission({revision: previous});
  assert.equal((await post(payload)).status, 422);
  assert.equal(issues.length, 0);
  published = previous;
  const recheck = await post({...payload, retry: true});
  assert.equal(recheck.status, 422);
  assert.deepEqual(await recheck.json(), {status: 'not_sent', reason: 'location'});
  assert.equal(calls.filter(path => path.endsWith('reader-location.json')).length, 1);
  assert.equal((await post({...payload, revision})).status, 409);
  published = revision;
  assert.equal((await post(submission())).status, 200);
  assert.equal(issues.length, 1);
});

test('a location rejection during recheck prevents a late verified original from writing', async () => {
  const waiting = Promise.withResolvers();
  const release = Promise.withResolvers();
  const anchor = submission().anchor;
  const previous = 'b'.repeat(40);
  let published = revision;
  const {post, issues} = setup({
    async verify(token) {
      if (token === 'original') {
        waiting.resolve();
        await release.promise;
      }
      return Response.json(verified);
    },
    manifest: () => Response.json({revision: published, anchors: [anchor]}),
  });
  const payload = submission({revision: previous, token: 'original'});
  const original = post(payload);
  await waiting.promise;
  const recheck = await post({...payload, token: 'recheck', retry: true});
  published = previous;
  release.resolve();
  const late = await original;
  assert.equal(recheck.status, 422);
  assert.equal(late.status, 422);
  assert.equal(issues.length, 0);
  published = revision;
  assert.equal((await post(submission())).status, 200);
  assert.equal(issues.length, 1);
});

test('a pending write and its receipt take precedence over a newer manifest', async () => {
  const writing = Promise.withResolvers();
  const release = Promise.withResolvers();
  const anchor = submission().anchor;
  let published = revision;
  const {post, issues, calls} = setup({
    manifest: () => Response.json({revision: published, anchors: [anchor]}),
    async create(issue, items) {
      writing.resolve();
      await release.promise;
      items.push(issue);
      return Response.json(issue, {status: 201});
    },
  });
  const payload = submission();
  const original = post(payload);
  await writing.promise;
  published = 'b'.repeat(40);
  const pending = await post({...payload, retry: true});
  release.resolve();
  const receipt = await (await original).json();
  assert.deepEqual(await pending.json(), {status: 'unknown'});
  assert.equal(receipt.number, 1);
  assert.deepEqual(await (await post({...payload, retry: true})).json(), receipt);
  assert.equal(calls.filter(path => path.endsWith('reader-location.json')).length, 1);
  assert.equal(issues.length, 1);
});

test('concurrent calls and retries produce one issue in the correction template format', async () => {
  const {post, issues} = setup();
  const payload = submission({quote: '원문의 식\n둘째 줄'});
  await Promise.all(Array.from({length: 5}, () => post(payload)));
  const result = await post(payload);
  assert.equal(result.status, 200);
  // The source repository is private; the receipt carries no issue URL.
  assert.deepEqual(await result.json(), {status: 'received', number: 1});
  assert.equal(issues.length, 1);
  assert.equal(issues[0].title, '[Chapter 01] 표기 정정');
  assert.deepEqual(issues[0].labels, [{name: 'textbook feedback'}]);
  assert.match(issues[0].body, new RegExp('^' + [
    '## 본문 위치', site + '/ko/chapter-01/#ch01-s4', '> 원문의 식\n> 둘째 줄',
    '## 수정 제안과 근거', '설명을 고쳐 주세요.', '## 확인한 커밋', revision,
    'Chapter: 01', 'Edition: ko', 'Passage: ch01-s4', 'Book-Source-Commit: ' + revision, 'Kind: correction',
  ].join('\n\n') + '\n\n<!-- reader-intake: [\\w-]{43} -->$'));
});

test('a lost GitHub response can be recovered, without issuing a second POST', async () => {
  const {post, issues} = setup({create(issue, items) {
    items.push(issue);
    throw new Error('response lost');
  }});
  const payload = submission();
  const uncertain = await post(payload);
  assert.equal(uncertain.status, 503);
  assert.deepEqual(await uncertain.json(), {status: 'unknown'});
  assert.equal((await (await post(payload)).json()).number, 1);
  assert.equal(issues.length, 1);
});

test('absence in the issue list leaves an uncertain request locked', async () => {
  let attempts = 0;
  const {post} = setup({create() {
    attempts++;
    return new Response('', {status: 503});
  }});
  const payload = submission();
  for (let i = 0; i < 5; i++) assert.deepEqual(await (await post(payload)).json(), {status: 'unknown'});
  assert.equal(attempts, 1);
});

test('upstream explicit denials and limits do not report success', async () => {
  for (const status of [401, 403, 429]) {
    const {post, issues} = setup({create: () => new Response('', {status})});
    assert.equal((await (await post(submission())).json()).status, 'not_sent');
    assert.equal(issues.length, 0);
  }
});

test('a forged origin, invalid challenge, malformed request or anchor makes no issue', async () => {
  const {post, issues, calls} = setup();
  assert.equal((await post(submission(), {Origin: 'https://example.invalid'})).status, 403);
  assert.equal((await post(submission({consent: false}))).status, 400);
  assert.equal((await post(submission({title: 'a'.repeat(121)}))).status, 400);
  assert.equal((await post(submission({text: '   '}))).status, 400);
  assert.equal(calls.length, 0);
  assert.equal((await (await post(submission({anchor: 'missing'}))).json()).status, 'not_sent');
  assert.equal(issues.length, 0);
  for (const verify of [{success: false}, {success: true, hostname: 'example.invalid', action: 'reader-feedback'},
    {success: true, hostname: 'maokami.github.io', action: 'other'}]) {
    const rejected = setup({verify});
    assert.equal((await rejected.post(submission())).status, 403);
    assert.equal(rejected.issues.length, 0);
  }
  assert.equal((await setup({rate: false}).post(submission())).status, 429);
});

test('a different draft with the same ID cannot use its receipt or create a second issue', async () => {
  const {post, issues} = setup();
  const payload = submission();
  await post(payload);
  assert.equal((await post({...payload, text: 'Other content'})).status, 409);
  assert.equal(issues.length, 1);
});

test('recovery ignores copied markers on human issues and unlabeled bot issues', async () => {
  const {post, issues} = setup({create(issue, items) {
    items.push({...issue, user: {login: 'reader', type: 'User'}});
    items.push({...issue, labels: []});
    return new Response('', {status: 503});
  }});
  const payload = submission();
  assert.equal((await post(payload)).status, 503);
  assert.equal((await post(payload)).status, 503);
  assert.equal(issues.length, 2);
});

test('the minute and daily quotas cap GitHub attempts and reset at the bucket boundary', async t => {
  let now = Date.UTC(2026, 11, 5);
  t.mock.method(Date, 'now', () => now);
  const {post, issues, changes} = setup();
  for (let minute = 0; minute < 8; minute++) {
    for (let n = 0; n < 5; n++) assert.equal((await post(submission())).status, 200);
    const before = changes();
    assert.equal((await post(submission())).status, 429);
    assert.equal(changes(), before, 'minute limit must not write a reservation or quota');
    now += 60_000;
  }
  const before = changes();
  assert.equal((await post(submission())).status, 429);
  assert.equal(changes(), before, 'daily limit must not write a reservation or quota');
  assert.equal(issues.length, 40);
  now += 24 * 60 * 60_000;
  assert.equal((await post(submission())).status, 200);
});

test('every chapter and edition determine the canonical passage URL and trailer', async () => {
  const trailer = /\n\n(https:\S+)\n\n[\s\S]*\n\nChapter: (0[1-6])\n\nEdition: (en|ko)\n\nPassage: (\S+)\n\nBook-Source-Commit: ([a-f0-9]{40})\n\nKind: (question|correction)\n\n<!-- reader-intake: [\w-]{43} -->$/;
  for (const edition of ['en', 'ko']) {
    const {post, issues, object} = setup({manifest: url => {
      const chapter = url.pathname.match(/chapter-(\d{2})/)[1];
      return Response.json({revision, anchors: ['ch' + chapter, 'C' + chapter + '-WORKSHOP']});
    }});
    object.takeSubmissionQuota = () => true;
    for (let i = 1; i <= 6; i++) {
      const chapter = String(i).padStart(2, '0');
      const anchor = i % 2 ? 'ch' + chapter : 'C' + chapter + '-WORKSHOP';
      const mode = i % 2 ? 'question' : 'correction';
      const response = await post(submission({edition, chapter, anchor, mode, quote: ''}));
      assert.equal(response.status, 200);
      const issue = issues.at(-1);
      const expected = site + '/' + (edition === 'ko' ? 'ko/' : '') + 'chapter-' + chapter + '/#' + anchor;
      assert.equal(issue.title, '[Chapter ' + chapter + '] 표기 정정');
      assert.ok(issue.body.includes(mode === 'question' ? '\n\n## 질문\n\n' : '\n\n## 수정 제안과 근거\n\n'));
      assert.ok(!issue.body.includes('\n\n> '), 'an empty quote adds no block quote');
      assert.deepEqual(trailer.exec(issue.body).slice(1), [expected, chapter, edition, anchor, revision, mode]);
    }
  }
  const {post, calls} = setup();
  for (const chapter of ['00', '07', '1', '38']) {
    assert.equal((await post(submission({chapter}))).status, 400);
  }
  assert.equal((await post(submission({anchor: 'ch01 s4'}))).status, 400);
  assert.equal(calls.length, 0);
});

test('local origins are accepted only when ALLOW_LOCAL_ORIGIN is set', async () => {
  const local = {Origin: 'http://localhost:8787'};
  const strict = setup({verify: {...verified, hostname: 'localhost'}});
  assert.equal((await strict.post(submission(), local)).status, 403);
  assert.equal((await strict.post(submission())).status, 403, 'a localhost challenge is not valid in production');
  assert.equal(strict.calls.length, 1);
  const dev = setup({local: true, verify: {...verified, hostname: 'localhost'}});
  const response = await dev.post(submission(), local);
  assert.equal(response.status, 200);
  assert.equal(response.headers.get('Access-Control-Allow-Origin'), 'http://localhost:8787');
  assert.equal((await dev.post(submission(), {Origin: 'http://localhost.example:8787'})).status, 403);
  assert.equal((await dev.post(submission(), {Origin: 'https://localhost'})).status, 403);
});

test('a dedicated GitHub App signs and requests an installation token scoped to Issues', async () => {
  const {privateKey, publicKey} = await crypto.subtle.generateKey({
    name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256', modulusLength: 2048, publicExponent: Uint8Array.of(1, 0, 1),
  }, true, ['sign', 'verify']);
  const key = Buffer.from(await crypto.subtle.exportKey('pkcs8', privateKey)).toString('base64');
  const signingKey = {publicKey, pem: '-----BEGIN PRIVATE KEY-----\n' + key + '\n-----END PRIVATE KEY-----'};
  const good = setup({signingKey});
  assert.equal((await good.post(submission())).status, 200);
  const denied = setup({signingKey, mint: 403});
  assert.equal((await denied.post(submission())).status, 503);
  assert.equal(denied.issues.length, 0);
});

test('the Worker routes preflights and rejects bad methods and oversized bodies before verifying', async () => {
  const {env, fakeFetch, calls} = setup();
  const url = 'https://feedback.invalid/submit';
  const headers = {Origin: origin, 'Content-Type': 'application/json', 'CF-Connecting-IP': '192.0.2.1'};
  const route = (path, options) => worker.fetch(new Request(path, {headers, ...options}), env, undefined, fakeFetch);
  const preflight = await route(url, {method: 'OPTIONS'});
  assert.equal(preflight.status, 204);
  assert.equal(preflight.headers.get('Access-Control-Allow-Origin'), origin);
  assert.equal((await route(url, {method: 'GET'})).status, 405);
  assert.equal((await route(url + '/other', {method: 'OPTIONS'})).status, 404);
  for (const body of ['{', 'x'.repeat(32 * 1024 + 1)]) {
    assert.equal((await route(url, {method: 'POST', body})).status, 400);
  }
  assert.equal(calls.length, 0);
});

test('the Durable Object calls the runtime fetch with its global receiver', async t => {
  const {post, issues} = setup({runtime: t});
  assert.equal((await post(submission())).status, 200);
  assert.equal(issues.length, 1);
});
