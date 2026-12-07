// Reader intake for the public textbook site.
// Public readers cannot open issues in the private source repository, so this
// Worker verifies a Turnstile token and files a `textbook feedback` issue there
// with a dedicated Issues-only GitHub App.
const SITE_ORIGIN = 'https://maokami.github.io';
const SITE_HOSTNAME = 'maokami.github.io';
const SITE = SITE_ORIGIN + '/lean4-compiler-verification-public';
const REPOSITORY_NAME = 'lean4-compiler-verification';
const REPOSITORY = 'Maokami/' + REPOSITORY_NAME;
const API = 'https://api.github.com';
const ISSUES = API + '/repos/' + REPOSITORY + '/issues';
const ISSUE_URL = 'https://github.com/' + REPOSITORY + '/issues/';
const LABEL = 'textbook feedback';
const ACTION = 'reader-feedback';
const MAX_BYTES = 32 * 1024;
const MINUTE = 60_000;
const DAY = 24 * 60 * MINUTE;
// Local origins are for `wrangler dev` only and require ALLOW_LOCAL_ORIGIN=true.
const LOCAL_ORIGIN = /^http:\/\/(localhost|127\.0\.0\.1)(:[0-9]{1,5})?$/;
const LOCAL_HOSTNAMES = new Set(['localhost', '127.0.0.1']);

function result(status, code, detail = {}) {
  return Response.json({status, ...detail}, {status: code});
}
const blocked = code => result('blocked', code);
const unsent = (code, reason) => result('not_sent', code, {reason});
const unknown = () => result('unknown', 503);
// The source repository is private, so readers get the receipt number only.
const received = number => result('received', 200, {number});

const localAllowed = env => env.ALLOW_LOCAL_ORIGIN === 'true';

function allowedOrigin(origin, env) {
  return origin === SITE_ORIGIN || (localAllowed(env) && LOCAL_ORIGIN.test(origin ?? ''));
}

async function readSubmission(request) {
  if (request.headers.get('Content-Type') !== 'application/json' || !request.body) return null;
  const reader = request.body.getReader();
  const decoder = new TextDecoder('utf-8', {fatal: true});
  let bytes = 0;
  let json = '';
  try {
    for (;;) {
      const {value, done} = await reader.read();
      if (done) break;
      bytes += value.byteLength;
      if (bytes > MAX_BYTES) {
        void reader.cancel().catch(() => {});
        return null;
      }
      json += decoder.decode(value, {stream: true});
    }
    return JSON.parse(json + decoder.decode());
  } catch {
    return null;
  }
}

function normalize(input) {
  if (!input || input.consent !== true) return null;
  const {id, mode, edition, chapter, anchor, revision, title, text, quote, token} = input;
  if (typeof id !== 'string' || !/^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/.test(id)
      || !['question', 'correction'].includes(mode) || !['en', 'ko'].includes(edition)
      || typeof chapter !== 'string' || !/^0[1-6]$/.test(chapter)
      // The anchor becomes one body line and a URL fragment.
      || typeof anchor !== 'string' || !/^[^\s<>]{1,240}$/.test(anchor)
      || typeof revision !== 'string' || !/^[a-f0-9]{40}$/.test(revision)
      || typeof title !== 'string' || !title.trim() || /[\r\n]/.test(title) || [...title.trim()].length > 120
      || typeof text !== 'string' || !text.trim() || text.length > 4000
      || typeof quote !== 'string' || quote.length > 1500
      || typeof token !== 'string' || !token || token.length > 2048) return null;
  return {id, mode, edition, chapter, anchor, revision, title: title.trim(), text: text.trim(), quote};
}

async function verifyChallenge(fetcher, env, token, ip) {
  const response = await fetcher('https://challenges.cloudflare.com/turnstile/v0/siteverify', {
    method: 'POST', redirect: 'manual', signal: AbortSignal.timeout(6000),
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify({secret: env.TURNSTILE_SECRET, response: token, remoteip: ip}),
  });
  if (!response.ok) return false;
  const answer = await response.json();
  const hostname = answer.hostname === SITE_HOSTNAME || (localAllowed(env) && LOCAL_HOSTNAMES.has(answer.hostname));
  return answer.success === true && hostname && answer.action === ACTION;
}

export default {
  async fetch(request, env, _context, fetcher = fetch) {
    const url = new URL(request.url);
    if (url.pathname !== '/submit') return blocked(404);
    const origin = request.headers.get('Origin');
    if (!allowedOrigin(origin, env)) return blocked(403);
    const headers = {'Access-Control-Allow-Origin': origin, 'Cache-Control': 'no-store', Vary: 'Origin'};
    if (request.method === 'OPTIONS') {
      return new Response(null, {status: 204, headers: {...headers,
        'Access-Control-Allow-Methods': 'POST', 'Access-Control-Allow-Headers': 'Content-Type',
        'Access-Control-Max-Age': '600'}});
    }
    async function submit() {
      if (request.method !== 'POST') return blocked(405);
      const ip = request.headers.get('CF-Connecting-IP');
      if (!ip) return blocked(403);
      if (!(await env.INTAKE_RATE.limit({key: ip})).success) return blocked(429);
      const input = await readSubmission(request);
      const submission = normalize(input);
      if (!submission) return blocked(400);
      if (!env.TURNSTILE_SECRET) return blocked(503);
      try {
        if (!(await verifyChallenge(fetcher, env, input.token, ip))) return blocked(403);
      } catch {
        return blocked(503);
      }
      return env.INTAKE.getByName('textbook').fetch(new Request('https://intake.internal/', {
        method: 'POST', body: JSON.stringify({...submission, retry: input.retry === true}),
      }));
    }
    // A response lost between the object and the Worker may follow an Issue write.
    let response;
    try { response = await submit(); } catch { response = unknown(); }
    return new Response(response.body, {status: response.status, headers: {...Object.fromEntries(response.headers), ...headers}});
  },
};

function base64url(bytes) {
  return btoa(String.fromCharCode(...bytes)).replaceAll('+', '-').replaceAll('/', '_').replace(/=+$/, '');
}
const encoder = new TextEncoder();
async function digest(value) {
  return base64url(new Uint8Array(await crypto.subtle.digest('SHA-256', encoder.encode(value))));
}

function github(token, options) {
  return {
    redirect: 'manual', signal: AbortSignal.timeout(8000), ...options,
    headers: {
      Authorization: 'Bearer ' + token, Accept: 'application/vnd.github+json',
      'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'lean4-compiler-reader-intake',
      'Content-Type': 'application/json',
    },
  };
}

async function installationToken(env, fetcher) {
  if (!env.GITHUB_APP_CLIENT_ID || !/^[0-9]+$/.test(env.GITHUB_INSTALLATION_ID ?? '')) throw new Error();
  const pem = env.GITHUB_APP_PRIVATE_KEY.match(/^\s*-----BEGIN PRIVATE KEY-----([\s\S]+)-----END PRIVATE KEY-----\s*$/);
  if (!pem) throw new Error();
  const key = await crypto.subtle.importKey('pkcs8', Uint8Array.from(atob(pem[1]), c => c.charCodeAt(0)),
    {name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256'}, false, ['sign']);
  const now = Math.floor(Date.now() / 1000);
  const claims = {iat: now - 60, exp: now + 540, iss: env.GITHUB_APP_CLIENT_ID};
  const unsigned = [JSON.stringify({alg: 'RS256', typ: 'JWT'}), JSON.stringify(claims)]
    .map(value => base64url(encoder.encode(value))).join('.');
  const signature = await crypto.subtle.sign('RSASSA-PKCS1-v1_5', key, encoder.encode(unsigned));
  // Narrow the token to this repository and Issues even if the App gains more.
  const response = await fetcher(API + '/app/installations/' + env.GITHUB_INSTALLATION_ID + '/access_tokens',
    github(unsigned + '.' + base64url(new Uint8Array(signature)), {
      method: 'POST', body: JSON.stringify({repositories: [REPOSITORY_NAME], permissions: {issues: 'write'}}),
    }));
  if (response.status !== 201) throw new Error();
  const credentials = await response.json();
  if (!credentials.token) throw new Error();
  return credentials.token;
}

function chapterURL({edition, chapter}) {
  return new URL(SITE + (edition === 'ko' ? '/ko' : '') + '/chapter-' + chapter + '/');
}

// Follows .github/ISSUE_TEMPLATE/correction.md, then ends with fixed trailer
// lines that automation can parse from the end of the body.
function issuePayload(submission, marker) {
  const location = chapterURL(submission);
  location.hash = submission.anchor;
  const {chapter, text, quote, edition, anchor, revision, mode, title} = submission;
  return {
    title: '[Chapter ' + chapter + '] ' + title,
    body: [
      '## 본문 위치', location.href, quote && '> ' + quote.replaceAll('\n', '\n> '),
      mode === 'question' ? '## 질문' : '## 수정 제안과 근거', text,
      '## 확인한 커밋', revision,
      'Chapter: ' + chapter, 'Edition: ' + edition, 'Passage: ' + anchor,
      'Book-Source-Commit: ' + revision, 'Kind: ' + mode, marker,
    ].filter(Boolean).join('\n\n'),
    labels: [LABEL],
  };
}

const declined = new Set([400, 401, 403, 404, 410, 422, 429]);
// Positive numbers are GitHub receipts. Null reserves a write that may have happened.
const LOCATION_REJECTED = 0;

export class ReaderIntake {
  constructor(state, env, fetcher = fetch.bind(globalThis), authorize = installationToken) {
    this.storage = state.storage;
    this.sql = state.storage.sql;
    this.env = env;
    this.fetcher = fetcher;
    this.authorize = authorize;
    this.sql.exec(`CREATE TABLE IF NOT EXISTS submissions
      (id TEXT PRIMARY KEY, fingerprint TEXT NOT NULL, started INTEGER NOT NULL, number INTEGER)`);
    this.sql.exec(`CREATE TABLE IF NOT EXISTS quota
      (kind TEXT PRIMARY KEY, bucket INTEGER NOT NULL, count INTEGER NOT NULL)`);
  }

  takeQuota(kind, duration, limit) {
    const bucket = Math.floor(Date.now() / duration);
    return this.sql.exec(`
      INSERT INTO quota VALUES (?, ?, 1)
      ON CONFLICT(kind) DO UPDATE SET bucket = excluded.bucket,
      count = CASE WHEN quota.bucket = excluded.bucket THEN quota.count + 1 ELSE 1 END
      WHERE quota.bucket != excluded.bucket OR quota.count < ?
      RETURNING count`, kind, bucket, limit).toArray().length > 0;
  }

  takeSubmissionQuota(now) {
    return this.sql.exec(`
      WITH limits(kind, bucket, maximum) AS (VALUES ('minute', ?, 5), ('daily', ?, 40))
      INSERT INTO quota
      SELECT kind, bucket, 1 FROM limits
      WHERE NOT EXISTS (
        SELECT 1 FROM quota JOIN limits USING (kind, bucket) WHERE count >= maximum
      )
      ON CONFLICT(kind) DO UPDATE SET bucket = excluded.bucket,
      count = CASE WHEN quota.bucket = excluded.bucket THEN quota.count + 1 ELSE 1 END
      RETURNING kind`, Math.floor(now / MINUTE), Math.floor(now / DAY)).toArray().length > 0;
  }

  confirmed(issue, marker) {
    return issue && Number.isSafeInteger(issue.number) && issue.number > 0
      && issue.html_url === ISSUE_URL + issue.number && !issue.pull_request
      && issue.user?.login === this.env.GITHUB_APP_SLUG + '[bot]' && issue.user?.type === 'Bot'
      && issue.labels?.some(label => label.name === LABEL)
      && issue.body?.endsWith('\n\n' + marker);
  }

  async recover(row, id, marker) {
    if (!this.takeQuota('lookup', DAY, 120)) return unknown();
    const token = await this.authorize(this.env, this.fetcher);
    const since = new Date(row.started - MINUTE).toISOString();
    const url = ISSUES + '?state=all&sort=created&direction=desc&per_page=100&since=' + encodeURIComponent(since);
    const response = await this.fetcher(url, github(token));
    if (!response.ok) return unknown();
    const issue = (await response.json()).find(item => this.confirmed(item, marker));
    // Absence (including out-of-page results) never authorizes another create.
    if (!issue) return unknown();
    this.sql.exec('UPDATE submissions SET number = ? WHERE id = ?', issue.number, id);
    return received(issue.number);
  }

  rejectLocation(id) {
    // Keep the rejection so a late copy of this request cannot create an Issue.
    this.sql.exec('UPDATE submissions SET number = ? WHERE id = ?', LOCATION_REJECTED, id);
    return unsent(422, 'location');
  }

  async fetch(request) {
    const {id, retry, ...submission} = await request.json();
    const fingerprint = await digest(JSON.stringify(submission));
    const marker = '<!-- reader-intake: ' + await digest(id + ':' + fingerprint) + ' -->';
    try {
      const [row] = this.sql.exec('SELECT * FROM submissions WHERE id = ?', id).toArray();
      if (row) {
        if (row.fingerprint !== fingerprint) return result('conflict', 409);
        if (row.number === LOCATION_REJECTED) return unsent(422, 'location');
        return row.number ? received(row.number) : await this.recover(row, id, marker);
      }
      // An earlier request can still be waiting at Siteverify when a recheck arrives.
      const declinedAttempt = (code, reason) => retry ? unknown() : unsent(code, reason);
      const started = Date.now();
      // Keep the lookup, quota check and reservation synchronous in the same object.
      if (!this.takeSubmissionQuota(started)) return declinedAttempt(429, 'limit');
      this.sql.exec('INSERT INTO submissions (id, fingerprint, started) VALUES (?, ?, ?)', id, fingerprint, started);
      const reject = (code, reason) => {
        this.sql.exec('DELETE FROM submissions WHERE id = ?', id);
        return declinedAttempt(code, reason);
      };
      let token;
      try {
        const location = await this.fetcher(new URL('reader-location.json', chapterURL(submission)), {
          cache: 'no-store', redirect: 'manual', signal: AbortSignal.timeout(6000),
        });
        if (location.status === 404) return this.rejectLocation(id);
        if (!location.ok) return reject(503, 'location-unavailable');
        const {revision, anchors} = await location.json();
        if (revision !== submission.revision || !anchors.includes(submission.anchor)) return this.rejectLocation(id);
        if (!this.env.GITHUB_APP_SLUG) return reject(503, 'github');
        token = await this.authorize(this.env, this.fetcher);
      } catch {
        return reject(503, 'service');
      }
      // The reservation must be durable before GitHub can create an Issue.
      await this.storage.sync();
      const response = await this.fetcher(ISSUES, github(token, {
        method: 'POST', body: JSON.stringify(issuePayload(submission, marker)),
      }));
      if (declined.has(response.status)) {
        const limit = response.status === 429 || (response.status === 403
          && (response.headers.get('Retry-After') || response.headers.get('X-RateLimit-Remaining') === '0'));
        return reject(limit ? 429 : 503, limit ? 'limit' : 'github');
      }
      if (response.status !== 201) return unknown();
      const issue = await response.json();
      if (!this.confirmed(issue, marker)) return unknown();
      this.sql.exec('UPDATE submissions SET number = ? WHERE id = ?', issue.number, id);
      return received(issue.number);
    } catch {
      return unknown();
    }
  }
}
