import {
  DOCUMENT_LIMIT,
  openDrafts,
  type DraftKey,
  type DraftRecord,
  type Drafts,
} from './workbook-drafts.ts';

interface WorkbookDescriptor {
  book: string;
  edition: 'en' | 'ko';
  chapter: string;
  exercise: string;
  revision: string;
  starter: string;
  editor: string;
  project: string;
  fallbackProject?: string;
  fallbackStarter?: string;
}

interface MountOptions {
  key: DraftKey;
  project: string;
  initial: string;
  url: URL;
  panel: HTMLElement;
  status: HTMLParagraphElement;
  title: string;
  t: (en: string, kr: string) => string;
  hasFallback: boolean;
}

interface PendingSnapshot {
  sequence: number;
  source: string;
}

interface TransferState {
  operation: number;
  record: DraftRecord | undefined;
  sequence: number;
  type: 'init' | 'replace';
}

interface WorkbookMessage {
  workbook?: number;
  token?: string;
  instance?: string;
  type?: string;
  project?: string;
  operation?: number;
  sequence?: number;
  source?: string;
}

const version = 1;
const encoder = new TextEncoder();
const fullscreenPage = new URL('./workbook.html', import.meta.url);
const descriptorDirectory = new URL('../workbooks/', fullscreenPage).pathname;
const idPattern = /^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/;

function readReaderTheme(): 'light' | 'dark' | 'system' {
  const bookId = document.documentElement.dataset.bookId || 'lean4-compiler-verification';
  const bookThemeKey = bookId + '-reader:theme';
  for (const key of ['textbook-reader:theme', bookThemeKey, 'pl-reader:theme']) {
    try {
      const raw = localStorage.getItem(key);
      if (raw !== null) {
        const parsed: unknown = JSON.parse(raw);
        if (parsed === 'light' || parsed === 'dark' || parsed === 'system') {
          if (key !== 'textbook-reader:theme' && localStorage.getItem('textbook-reader:theme') === null) {
            try {
              localStorage.setItem('textbook-reader:theme', JSON.stringify(parsed));
            } catch {}
          }
          return parsed;
        }
      }
    } catch {}
  }
  return 'system';
}

function syncStandaloneTheme(): void {
  const mode = readReaderTheme();
  const dark = matchMedia('(prefers-color-scheme: dark)').matches;
  const forced = matchMedia('(forced-colors: active)').matches;
  const enabled = !forced && (mode === 'dark' || (mode === 'system' && dark));
  document.documentElement.toggleAttribute('data-textbook-dark', enabled);
  document.documentElement.style.colorScheme = mode === 'light' || mode === 'dark' ? mode : '';
}

function localURL(path: string, base: string | URL = location.href): URL {
  const url = new URL(path, base);
  if (url.origin !== location.origin || url.username || url.password) throw new Error('Workbook URL');
  return url;
}

async function fetchLocal(url: URL): Promise<Response> {
  const response = await fetch(url, { redirect: 'error' });
  if (!response.ok) throw new Error('Workbook source');
  return response;
}

function exerciseURL(path: string): URL {
  const url = localURL(path);
  if (
    !url.pathname.startsWith(descriptorDirectory) ||
    !url.pathname.endsWith('.json') ||
    url.search ||
    url.hash
  ) {
    throw new Error('Workbook descriptor path');
  }
  return url;
}

function editorURL(base: string, project: string): URL {
  const url = new URL(base);
  const local = ['localhost', '127.0.0.1', '[::1]'].includes(url.hostname);
  if (
    !(url.protocol === 'https:' || (local && url.protocol === 'http:')) ||
    url.username ||
    url.password ||
    !idPattern.test(project)
  ) {
    throw new Error('Editor URL');
  }
  url.hash = new URLSearchParams({ project }).toString();
  return url;
}

function button(label: string, action: () => void): HTMLButtonElement {
  const element = document.createElement('button');
  element.type = 'button';
  element.textContent = label;
  element.onclick = action;
  return element;
}

function link(label: string, href: string | URL): HTMLAnchorElement {
  const element = document.createElement('a');
  element.textContent = label;
  element.href = String(href);
  element.target = '_blank';
  element.rel = 'noopener noreferrer';
  return element;
}

function download(source: string, filename: string): void {
  const url = URL.createObjectURL(new Blob([source], { type: 'text/plain;charset=utf-8' }));
  const anchor = document.createElement('a');
  anchor.href = url;
  anchor.download = filename + '.lean';
  anchor.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

const unsavedWorkbooks = new Set<HTMLIFrameElement>();

function warn(event: BeforeUnloadEvent): void {
  event.preventDefault();
  event.returnValue = true;
}

async function loadDescriptor(url: URL): Promise<{ descriptor: WorkbookDescriptor; key: DraftKey }> {
  const descriptor = (await (await fetchLocal(url)).json()) as WorkbookDescriptor;
  const { book, edition, chapter, exercise, revision, starter } = descriptor;
  const key: DraftKey = [book, edition, chapter, exercise, revision];
  if (
    !key.every((value: string) => typeof value === 'string' && idPattern.test(value)) ||
    !['ko', 'en'].includes(edition) ||
    typeof starter !== 'string'
  ) {
    throw new Error('Workbook descriptor');
  }
  return { descriptor, key };
}

async function starterFingerprint(source: string): Promise<string> {
  const hash = await crypto.subtle.digest('SHA-256', encoder.encode(source));
  return Array.from(new Uint8Array(hash), (part: number) => part.toString(16).padStart(2, '0')).join('');
}

function show(root: HTMLElement, descriptorURL: URL, standalone: boolean): void {
  const ko = document.documentElement.lang === 'ko';
  const t = (en: string, kr: string): string => (ko ? kr : en);
  const status = document.createElement('p');
  status.setAttribute('role', 'status');
  const open = button(t('Start practice here', '여기서 실습 시작'), () => {
    void launch();
  });
  open.setAttribute('aria-expanded', 'false');
  const panel = document.createElement('section');
  panel.hidden = true;
  const title = t('Lean workbook', 'Lean 실습');
  const controls = root.querySelector<HTMLElement>('.workbook-launch') ?? root;
  controls.prepend(open);
  root.append(status, panel);

  let loadingDescriptor: Promise<{ descriptor: WorkbookDescriptor; key: DraftKey }> | undefined;
  function readDescriptor(): Promise<{ descriptor: WorkbookDescriptor; key: DraftKey }> {
    loadingDescriptor ??= loadDescriptor(descriptorURL).catch((error: unknown) => {
      loadingDescriptor = undefined;
      throw error;
    });
    return loadingDescriptor;
  }

  if (standalone) {
    document.title = title;
    void launch();
  } else {
    const tabURL = new URL(fullscreenPage);
    tabURL.searchParams.set('exercise', descriptorURL.pathname);
    if (ko) tabURL.searchParams.set('lang', 'ko');
    open.after(link(t('Practice in a new tab ↗', '새 탭에서 실습 ↗'), tabURL));
    void updateLaunchLabel();
  }

  async function updateLaunchLabel(): Promise<void> {
    try {
      const { descriptor, key } = await readDescriptor();
      const storage = await openDrafts();
      const record = await storage.read(key);
      if (record?.source == null) return;
      const starter = await (await fetchLocal(localURL(descriptor.starter, descriptorURL))).text();
      if (
        record.starterHash === (await starterFingerprint(starter)) &&
        !open.disabled &&
        !panel.hasChildNodes()
      ) {
        open.textContent = t('Resume practice', '이어서 열기');
      }
    } catch {
      // The launch action can retry, and reports errors when the reader opens it.
    }
  }

  async function launch(): Promise<void> {
    if (panel.hasChildNodes()) {
      panel.hidden = !panel.hidden;
      status.hidden = panel.hidden;
      open.setAttribute('aria-expanded', String(!panel.hidden));
      return;
    }
    open.disabled = true;
    status.textContent = t('Loading workbook…', '실습을 불러오는 중…');
    try {
      const { descriptor, key } = await readDescriptor();
      if (standalone && !document.documentElement.dataset.bookId) {
        document.documentElement.dataset.bookId = descriptor.book;
        syncStandaloneTheme();
      }
      const { starter, project } = descriptor;
      const url = editorURL(descriptor.editor, project);
      const initial = await (await fetchLocal(localURL(starter, descriptorURL))).text();
      if (encoder.encode(initial).byteLength > DOCUMENT_LIMIT) throw new Error('Workbook starter size');
      let alternative: HTMLElement | undefined;
      if (descriptor.fallbackProject) {
        try {
          const fallback = editorURL('https://live.lean-lang.org/', descriptor.fallbackProject);
          const fallbackStarter = descriptor.fallbackStarter ?? starter;
          const code =
            fallbackStarter === starter
              ? initial
              : await (await fetchLocal(localURL(fallbackStarter, descriptorURL))).text();
          fallback.hash =
            'project=' +
            encodeURIComponent(descriptor.fallbackProject) +
            '&code=' +
            encodeURIComponent(code);
          alternative = link(
            t(
              'Official Playground ↗ (starter only, no autosave)',
              '공식 Playground ↗ (초기 코드, 자동 저장 없음)',
            ),
            fallback,
          );
        } catch {
          const note = document.createElement('p');
          note.textContent = t(
            'Official starter unavailable.',
            '공식 Playground 시작 코드를 불러오지 못했습니다.',
          );
          alternative = note;
        }
      }
      const hasFallback = alternative?.tagName === 'A';
      await mount({ key, project, initial, url, panel, status, title, t, hasFallback });
      if (alternative) panel.prepend(alternative);
      panel.hidden = false;
      open.hidden = standalone;
      open.setAttribute('aria-expanded', 'true');
      open.textContent = t('Show or hide editor', '편집기 열기·접기');
    } catch {
      status.textContent = t(
        'Could not load workbook. Try again.',
        '실습을 불러오지 못했습니다. 다시 시도하세요.',
      );
    } finally {
      open.disabled = false;
    }
  }
}

async function mount({
  key,
  project,
  initial,
  url,
  panel,
  status,
  title,
  t,
  hasFallback,
}: MountOptions): Promise<void> {
  const starterHash = await starterFingerprint(initial);
  let storage: Drafts | undefined;
  let current: DraftRecord | undefined;
  try {
    storage = await openDrafts();
    current = await storage.read(key);
  } catch {
    storage = undefined;
  }
  const compatible = (record: DraftRecord | undefined): boolean =>
    !record || record.starterHash === starterHash;
  const token = crypto.randomUUID().replaceAll('-', '');
  const frame = document.createElement('iframe');
  frame.className = 'workbook-frame';
  frame.title = title;
  url.searchParams.set('workbookParent', location.origin);
  url.searchParams.set('workbookToken', token);
  let instance: string | undefined;
  let reconnect: string | undefined;
  const post = (type: string, payload: Record<string, unknown>): void => {
    frame.contentWindow?.postMessage(
      {
        workbook: version,
        token,
        instance,
        type,
        ...payload,
      },
      url.origin,
    );
  };

  let applied = false;
  let busy = false;
  let dirty = 0;
  let acknowledged = 0;
  let pending: PendingSnapshot | undefined;
  let transfer: TransferState | undefined;
  let transferNumber = 0;
  let transferTimeout: ReturnType<typeof setTimeout> | undefined;
  let issue = current && !compatible(current) ? 'starter' : '';
  const channel =
    typeof BroadcastChannel === 'undefined' ? null : new BroadcastChannel('textbook-workbook-v1');
  const notify = (changedKey: DraftKey): void => {
    channel?.postMessage(changedKey);
  };
  const actions = document.createElement('div');
  actions.className = 'workbook-actions';
  const details = document.createElement('details');
  const summary = document.createElement('summary');
  summary.textContent = t('Saved work and earlier revisions', '저장한 풀이 및 이전 revision');
  const records = document.createElement('div');
  details.append(summary, records);
  const reset = button(t('Reset to starter', '초기 코드로 되돌리기'), () => {
    if (
      confirm(
        t('Replace this revision’s work with the starter?', '이 revision의 풀이를 초기 코드로 교체할까요?'),
      )
    ) {
      void replace(null);
    }
  });
  const retry = button(t('Retry save', '저장 재시도'), () => {
    void persist();
  });
  const reload = button(t('Open saved work', '저장된 풀이 열기'), () => location.reload());
  actions.append(reset, retry, reload);
  panel.append(actions, details);

  function initialize(nextInstance: string): void {
    instance = nextInstance;
    reconnect = undefined;
    applied = false;
    dirty = acknowledged = 0;
    pending = undefined;
    issue = compatible(current) ? '' : 'starter';
    offer('init', current, 0);
    update();
  }

  function offer(type: 'init' | 'replace', record: DraftRecord | undefined, sequence: number): void {
    clearTimeout(transferTimeout);
    const operation = ++transferNumber;
    transfer = { operation, record, sequence, type };
    post(type, {
      operation,
      sequence,
      source: compatible(record) ? (record?.source ?? initial) : initial,
    });
    if (type === 'replace') {
      transferTimeout = setTimeout(() => {
        transfer = undefined;
        issue = 'conflict';
        update();
      }, 5000);
    }
  }

  function update(): void {
    if (dirty > acknowledged) unsavedWorkbooks.add(frame);
    else unsavedWorkbooks.delete(frame);
    if (unsavedWorkbooks.size > 0) window.addEventListener('beforeunload', warn);
    else window.removeEventListener('beforeunload', warn);
    reset.disabled =
      !applied ||
      busy ||
      Boolean(transfer) ||
      dirty > acknowledged ||
      !storage ||
      issue === 'conflict' ||
      issue === 'starter';
    retry.hidden = !pending || !issue || issue === 'starter' || issue === 'conflict';
    reload.hidden = issue !== 'conflict';
    if (issue === 'conflict') {
      status.textContent = t(
        'Another tab saved a different version. Download this work from the editor before reopening.',
        '다른 탭이 다른 풀이를 저장했습니다. 다시 열기 전에 편집기에서 현재 풀이를 다운로드하세요.',
      );
    } else if (issue === 'starter') {
      status.textContent = t(
        'The starter changed under this revision. Download earlier work from the saved work list.',
        '같은 revision의 초기 코드가 달라졌습니다. 저장한 풀이 목록에서 이전 풀이를 다운로드할 수 있습니다.',
      );
    } else if (issue === 'limit') {
      status.textContent = t(
        'Storage limit reached. Download your work from the editor or remove saved work.',
        '저장 한도에 도달했습니다. 편집기에서 풀이를 다운로드하거나 저장한 풀이를 삭제하세요.',
      );
    } else if (issue || !storage) {
      status.textContent = t(
        'Autosave unavailable. Download your work from the editor.',
        '자동 저장을 사용할 수 없습니다. 편집기에서 풀이를 다운로드하세요.',
      );
    } else if (!applied) {
      status.textContent = t('Connecting to the editor…', '편집기에 연결하는 중…');
    } else if (dirty > acknowledged) {
      status.textContent = t('Saving…', '저장 중…');
    } else {
      status.textContent =
        current?.source != null
          ? t('Saved in this browser', '이 브라우저에 저장됨')
          : t('Autosave on', '자동 저장 사용 중');
    }
  }

  function failed(error: unknown): void {
    const err = error as { code?: string; name?: string } | null;
    if (err?.code === 'conflict') issue = 'conflict';
    else if (err?.name === 'QuotaExceededError' || err?.code?.endsWith('-limit')) issue = 'limit';
    else issue = 'storage';
  }

  async function persist(): Promise<void> {
    if (
      !pending ||
      busy ||
      !storage ||
      !compatible(current) ||
      issue === 'conflict' ||
      issue === 'starter'
    ) {
      return;
    }
    busy = true;
    const snapshot = pending;
    let saved = false;
    try {
      current = await storage.write(
        key,
        current?.generation ?? null,
        starterHash,
        snapshot.source === initial ? null : snapshot.source,
      );
      acknowledged = snapshot.sequence;
      post('ack', { sequence: acknowledged });
      notify(key);
      if (pending === snapshot) pending = undefined;
      if (dirty === acknowledged || pending) issue = '';
      saved = true;
    } catch (error) {
      failed(error);
    } finally {
      busy = false;
      update();
    }
    if (saved && pending) void persist();
    else if (reconnect) initialize(reconnect);
  }

  async function replace(source: string | null): Promise<void> {
    if (reset.disabled || !storage) return;
    busy = true;
    update();
    const sequence = acknowledged;
    try {
      const record = await storage.write(key, current?.generation ?? null, starterHash, source);
      notify(key);
      offer('replace', record, sequence);
      if (details.open) await list();
    } catch (error) {
      failed(error);
    } finally {
      busy = false;
      update();
      if (pending) void persist();
      else if (reconnect) initialize(reconnect);
    }
  }

  async function list(): Promise<void> {
    records.replaceChildren();
    if (!storage) return;
    const store = storage;
    try {
      const items = (await store.list(key[0]))
        .filter((entry): entry is DraftRecord & { source: string } => entry.source !== null)
        .sort((left, right) => right.savedAt - left.savedAt);
      for (const entry of items) {
        const row = document.createElement('p');
        const same = entry.key.every((part: string, index: number) => part === key[index]);
        const earlier =
          !same && entry.exercise.every((part: string, index: number) => part === key[index]);
        const preview = document.createElement('textarea');
        preview.readOnly = true;
        preview.hidden = true;
        preview.className = 'workbook-preview';
        preview.setAttribute('aria-label', t('Saved work preview', '저장한 풀이 미리보기'));
        const accept = button(
          t('Import into current revision', '현재 revision으로 가져오기'),
          () => {
            if (
              confirm(
                t('Replace the current work with this copy?', '현재 풀이를 이 사본으로 교체할까요?'),
              )
            ) {
              void replace(entry.source);
            }
          },
        );
        accept.hidden = true;
        row.append(
          entry.key.slice(1).join(' / '),
          ' ',
          new Date(entry.savedAt).toLocaleString(),
          ' ',
          button(t('Preview', '미리보기'), () => {
            preview.value = entry.source;
            preview.hidden = !preview.hidden;
            accept.hidden = !earlier || preview.hidden;
            accept.disabled = reset.disabled;
          }),
          ' ',
          button(t('Download', '다운로드'), () => download(entry.source, entry.key[3])),
          ' ',
          button(t('Delete saved copy', '저장 사본 삭제'), () => {
            void (async () => {
              if (!confirm(t('Delete this saved copy?', '이 저장 사본을 삭제할까요?'))) return;
              if (same && (!applied || busy || transfer || dirty > acknowledged)) return;
              if (same) {
                busy = true;
                update();
              }
              try {
                const deleted = await store.write(
                  entry.key,
                  entry.generation,
                  same ? starterHash : entry.starterHash,
                  null,
                );
                notify(entry.key);
                if (same) {
                  offer('replace', deleted, acknowledged);
                }
                await list();
              } catch (error) {
                failed(error);
                await list();
              } finally {
                if (same) busy = false;
                update();
                if (pending && issue !== 'conflict') void persist();
                else if (reconnect && !busy) initialize(reconnect);
              }
            })();
          }),
          preview,
          accept,
        );
        records.append(row);
      }
      if (!items.length) records.textContent = t('No saved work.', '저장한 풀이가 없습니다.');
    } catch {
      records.textContent = t('Could not read saved work.', '저장한 풀이를 읽을 수 없습니다.');
    }
  }

  async function refresh(): Promise<void> {
    if (!storage || !applied || busy || transfer || dirty > acknowledged || issue === 'conflict') {
      return;
    }
    const previous = current;
    const sequence = acknowledged;
    try {
      const newest = await storage.read(key);
      if (
        busy ||
        transfer ||
        dirty !== sequence ||
        previous !== current ||
        newest?.generation === previous?.generation
      ) {
        return;
      }
      if (compatible(newest)) offer('replace', newest, sequence);
      else issue = 'starter';
      if (details.open) void list();
      update();
    } catch (error) {
      failed(error);
      update();
    }
  }

  window.addEventListener('focus', () => void refresh());
  if (channel) {
    channel.onmessage = ({ data }: MessageEvent<unknown>) => {
      if (
        Array.isArray(data) &&
        data.length === key.length &&
        data.every((part: unknown, index: number) => part === key[index])
      ) {
        void refresh();
      }
    };
  }
  details.ontoggle = () => {
    if (details.open) void list();
  };
  if (storage && current?.source == null) {
    const earlier = await storage.history(key).catch(() => [] as DraftRecord[]);
    if (earlier.some((entry: DraftRecord) => entry.source !== null && entry.key[4] !== key[4])) {
      details.open = true;
    }
  }
  const timeout = setTimeout(() => {
    if (applied) return;
    status.textContent = hasFallback
      ? t(
          'Could not connect. Reload or open the official Playground.',
          '연결할 수 없습니다. 다시 로드하거나 공식 Playground를 여세요.',
        )
      : t('Could not connect. Reload the page.', '연결할 수 없습니다. 페이지를 다시 로드하세요.');
  }, 25000);
  window.addEventListener('message', (event: MessageEvent<unknown>) => {
    if (event.origin !== url.origin || event.source !== frame.contentWindow) return;
    const data = event.data as WorkbookMessage | null;
    if (!data || data.workbook !== version || data.token !== token) return;
    if (
      data.type === 'ready' &&
      data.project === project &&
      typeof data.instance === 'string' &&
      /^[0-9a-f-]{36}$/.test(data.instance) &&
      data.instance !== instance
    ) {
      if (busy) reconnect = data.instance;
      else initialize(data.instance);
      return;
    }
    if (!instance || data.instance !== instance) return;
    if (
      transfer &&
      data.operation === transfer.operation &&
      data.sequence === transfer.sequence &&
      (data.type === 'applied' || data.type === 'rejected')
    ) {
      const completed = transfer;
      transfer = undefined;
      clearTimeout(transferTimeout);
      if (data.type === 'applied') {
        current = completed.record;
        applied = true;
        issue = compatible(current) ? '' : 'starter';
        clearTimeout(timeout);
        void refresh();
      } else if (completed.type === 'replace') {
        issue = 'conflict';
      }
      update();
    } else if (
      applied &&
      typeof data.sequence === 'number' &&
      Number.isSafeInteger(data.sequence) &&
      data.sequence > acknowledged
    ) {
      if (data.type === 'dirty') {
        dirty = Math.max(dirty, data.sequence);
      } else if (data.type === 'oversize' && data.sequence === dirty) {
        pending = undefined;
        if (issue !== 'conflict' && issue !== 'starter') issue = 'limit';
      } else if (
        data.type === 'draft' &&
        data.sequence === dirty &&
        typeof data.source === 'string' &&
        data.source.length <= DOCUMENT_LIMIT &&
        encoder.encode(data.source).byteLength <= DOCUMENT_LIMIT
      ) {
        pending = { sequence: data.sequence, source: data.source };
        void persist();
      }
      update();
    }
  });
  frame.src = url.href;
  panel.append(frame);
  update();
}

const standalone = document.querySelector<HTMLElement>('[data-workbook-fullscreen]');
if (standalone) {
  const params = new URLSearchParams(location.search);
  document.documentElement.lang = params.get('lang') === 'ko' ? 'ko' : 'en';
  const bookParam = params.get('book');
  if (bookParam && idPattern.test(bookParam)) {
    document.documentElement.dataset.bookId = bookParam;
  }
  syncStandaloneTheme();
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', syncStandaloneTheme);
  matchMedia('(forced-colors: active)').addEventListener('change', syncStandaloneTheme);
  window.addEventListener('storage', syncStandaloneTheme);
  try {
    const path = params.get('exercise');
    if (!path) throw new Error('Missing exercise');
    show(standalone, exerciseURL(path), true);
  } catch {
    standalone.textContent =
      document.documentElement.lang === 'ko'
        ? '실습 주소가 올바르지 않습니다.'
        : 'Invalid workbook address.';
  }
} else {
  for (const root of document.querySelectorAll<HTMLElement>('[data-workbook-descriptor]')) {
    try {
      const descPath = root.dataset.workbookDescriptor;
      if (!descPath) throw new Error('Missing workbook descriptor');
      show(root, exerciseURL(descPath), false);
    } catch {
      const status = document.createElement('p');
      status.setAttribute('role', 'status');
      status.textContent =
        document.documentElement.lang === 'ko'
          ? '실습 주소가 올바르지 않습니다.'
          : 'Invalid workbook address.';
      root.append(status);
    }
  }
}
