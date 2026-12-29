// Verso links to directory indexes. Browsers require the filename on file: URLs.
if (location.protocol === 'file:') {
  document.addEventListener('DOMContentLoaded', () => {
    for (const link of document.querySelectorAll<HTMLAnchorElement>('a[href]')) {
      const url = new URL(link.href);
      if (url.protocol === 'file:' && url.pathname.endsWith('/')) {
        url.pathname += 'index.html';
        link.href = url.href;
      }
    }
  });
}

// Synchronize stored reader theme on standalone/minimal pages without .edition-switch.
(() => {
  if (document.querySelector('main .edition-switch')) return;
  const root = document.documentElement;
  const bookId = root.dataset.bookId || 'lean4-compiler-verification';
  const bookKey = bookId + '-reader:theme';
  const dark = matchMedia('(prefers-color-scheme: dark)');
  const forced = matchMedia('(forced-colors: active)');

  function syncTheme(): void {
    let mode: 'light' | 'dark' | 'system' = 'system';
    for (const key of ['textbook-reader:theme', bookKey, 'pl-reader:theme']) {
      try {
        const raw = localStorage.getItem(key);
        if (raw !== null) {
          const parsed: unknown = JSON.parse(raw);
          if (parsed === 'light' || parsed === 'dark' || parsed === 'system') {
            mode = parsed;
            if (key !== 'textbook-reader:theme' && localStorage.getItem('textbook-reader:theme') === null) {
              try {
                localStorage.setItem('textbook-reader:theme', JSON.stringify(parsed));
              } catch {}
            }
            break;
          }
        }
      } catch {}
    }
    const enabled = !forced.matches && (mode === 'dark' || (mode === 'system' && dark.matches));
    root.toggleAttribute('data-textbook-dark', enabled);
  }

  syncTheme();
  dark.addEventListener('change', syncTheme);
  forced.addEventListener('change', syncTheme);
  window.addEventListener('storage', syncTheme);
})();

// Verso's mobile drawer uses a label and a hidden checkbox.
(() => {
  const toggle = document.getElementById('toggle-toc-click');
  const checkbox = document.getElementById('toggle-toc') as HTMLInputElement | null;
  if (!toggle || !checkbox) return;
  toggle.tabIndex = 0;
  toggle.setAttribute('role', 'button');
  toggle.setAttribute(
    'aria-label',
    document.documentElement.lang === 'ko' ? '차례' : 'Table of contents',
  );
  toggle.setAttribute('aria-controls', 'toc');
  const sync = (): void => toggle.setAttribute('aria-expanded', String(checkbox.checked));
  sync();
  checkbox.addEventListener('change', sync);
  toggle.addEventListener('keydown', (event: KeyboardEvent) => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      toggle.click();
    }
  });
  window.addEventListener('keydown', (event: KeyboardEvent) => {
    if (
      event.key === 'Escape' &&
      !event.defaultPrevented &&
      !document.querySelector('dialog[open]') &&
      checkbox.checked &&
      toggle.getClientRects().length
    ) {
      event.preventDefault();
      toggle.click();
      toggle.focus();
    }
  });
})();

// Keep the original sections, IDs and permalink links available to the table of contents.
(() => {
  const disclosures = [...document.querySelectorAll('.chapter-appendix, main .reading-detail')];
  const alternate = document.querySelector<HTMLAnchorElement>('a.edition-link');
  const hasStudy = Boolean(document.querySelector('main .study'));
  if (!hasStudy && !disclosures.length && !alternate) return;
  if (alternate) {
    function updateAlternate(): void {
      if (!alternate || alternate.pathname.endsWith('/index.html') && !location.hash) return;
      const url = new URL(alternate.href);
      const question = new URL(location.href).searchParams.get('question');
      if (question) url.searchParams.set('question', question);
      const passage = location.hash ? document.getElementById(location.hash.slice(1)) : null;
      url.hash = passage?.dataset.currentPassage || location.hash;
      alternate.href = url.href;
    }
    updateAlternate();
    window.addEventListener('hashchange', updateAlternate);
  }

  function reveal(hash: string): void {
    if (!hash) return;
    let id: string;
    try {
      id = decodeURIComponent(hash.slice(1));
    } catch {
      return;
    }
    if (!id) return;
    let target = document.getElementById(id);
    if (hasStudy && target?.dataset.currentPassage) {
      const current = new URL(location.href);
      current.hash = target.dataset.currentPassage;
      location.replace(current.href);
      return;
    }
    if (hasStudy && !target && id.includes('-p-')) {
      const section = document.getElementById(id.split('-p-')[0]);
      if (section) {
        target = section;
        let notice = document.querySelector<HTMLElement>('.passage-moved');
        if (!notice) {
          notice = document.createElement('p');
          notice.className = 'passage-moved';
          notice.setAttribute('role', 'status');
        }
        notice.textContent =
          document.documentElement.lang === 'ko'
            ? '문단이 변경되어 해당 절의 처음으로 이동했습니다.'
            : 'This passage has changed. The link opens its section.';
        section.after(notice);
        section.scrollIntoView();
      }
    }
    if (target?.closest('details')) {
      for (
        let details = target.closest('details');
        details;
        details = details.parentElement?.closest('details') ?? null
      ) {
        details.open = true;
      }
      target.scrollIntoView();
    }
  }

  reveal(location.hash);
  window.addEventListener('hashchange', () => reveal(location.hash));
  document.addEventListener('click', (event: MouseEvent) => {
    const target = event.target instanceof Element ? event.target : null;
    const a = target?.closest<HTMLAnchorElement>('a[href]');
    if (!a) return;
    const url = new URL(a.href);
    if (
      url.pathname === location.pathname &&
      url.origin === location.origin &&
      url.hash === location.hash
    ) {
      reveal(url.hash);
    }
  });

  const printMedia = matchMedia('print');
  const scaled = new Map<HTMLElement, string | null>();
  let closed: HTMLDetailsElement[] | null = null;

  function fitPrintContent(): void {
    if (!closed || !printMedia.matches) return;
    for (const item of document.querySelectorAll<HTMLElement>(
      '.math.display > .katex-display, .math.inline > .katex, .table-scroll > table',
    )) {
      const parent = item.parentElement;
      if (!parent) continue;
      const available = parent.clientWidth;
      const width = item.getBoundingClientRect().width;
      if (!available || width <= available + 0.5) continue;
      const factor = (available - 1) / width;
      const rule = item.matches('table') ? 'zoom:' + factor : 'transform:scale(' + factor + ')';
      const style = item.getAttribute('style');
      scaled.set(item, style);
      item.setAttribute('style', (style || '') + ';' + rule);
      if (item.matches('table') && item.getBoundingClientRect().width > available + 0.5) {
        item.style.zoom = String((factor * (available - 1)) / item.getBoundingClientRect().width);
      }
    }
  }

  printMedia.addEventListener('change', fitPrintContent);
  window.addEventListener('beforeprint', () => {
    if (closed) return;
    closed = [];
    if (document.querySelector('.print-expand:checked')) {
      document.documentElement.dataset.printExpand = 'all';
      closed = [...document.querySelectorAll<HTMLDetailsElement>('details:not([open])')];
      closed.forEach((d: HTMLDetailsElement) => {
        d.open = true;
      });
    }
    fitPrintContent();
  });
  window.addEventListener('afterprint', () => {
    for (const [item, style] of scaled) {
      if (style === null) item.removeAttribute('style');
      else item.setAttribute('style', style);
    }
    scaled.clear();
    closed?.forEach((d: HTMLDetailsElement) => {
      d.open = false;
    });
    closed = null;
    delete document.documentElement.dataset.printExpand;
  });
})();

// Reader question markers and their shared desktop overlay and mobile sheet.
(() => {
  interface NoteEntry {
    block: HTMLElement;
    target: HTMLElement | null;
    marker: HTMLElement;
    card: HTMLElement;
    close: HTMLElement | null;
    back: HTMLElement | null;
  }

  interface BoxArea {
    left: number;
    right: number;
    top: number;
    bottom: number;
  }

  const isKo = document.documentElement.lang === 'ko';
  const timeFmt =
    typeof Intl !== 'undefined'
      ? new Intl.DateTimeFormat(isKo ? 'ko-KR' : 'en-US', {
          year: 'numeric',
          month: '2-digit',
          day: '2-digit',
          hour: '2-digit',
          minute: '2-digit',
          hour12: false,
        })
      : null;
  for (const el of document.querySelectorAll<HTMLTimeElement>('main time.reader-note-time[datetime]')) {
    const attr = el.getAttribute('datetime');
    if (!attr) continue;
    const dt = new Date(attr);
    if (timeFmt && !Number.isNaN(dt.getTime())) el.textContent = timeFmt.format(dt);
  }

  const noteBlocks = [...document.querySelectorAll<HTMLElement>('main .reader-notes[data-notes-for]')];
  if (!noteBlocks.length) return;
  const mainEl = document.querySelector<HTMLElement>('main');
  if (!mainEl) return;
  const main: HTMLElement = mainEl;

  const hasPopover = typeof HTMLElement.prototype.showPopover === 'function';
  const entries: NoteEntry[] = noteBlocks
    .map((block: HTMLElement) => {
      const marker = block.querySelector<HTMLElement>('.reader-note-marker');
      const card = block.querySelector<HTMLElement>('.reader-note-card');
      if (!marker || !card) return null;
      return {
        block,
        target: block.dataset.notesFor ? document.getElementById(block.dataset.notesFor) : null,
        marker,
        card,
        close: block.querySelector<HTMLElement>('.reader-note-close'),
        back: block.querySelector<HTMLElement>('.reader-note-return'),
      };
    })
    .filter((entry): entry is NoteEntry => entry !== null);

  const desktop = window.matchMedia('(min-width: 1024px)');
  const sheet = window.matchMedia('(max-width: 768px)');
  const viewportInset = 16;
  const markerGap = 8;
  let active: NoteEntry | null = null;

  for (const { card, marker } of entries) {
    card.hidden = true;
    if (hasPopover) card.setAttribute('popover', 'manual');
    marker.hidden = false;
    marker.setAttribute('aria-expanded', 'false');
  }
  main.dataset.readerNotesReady = 'true';

  function positionCard({ marker, card }: NoteEntry): void {
    if (sheet.matches) return;
    const anchor = marker.getBoundingClientRect();
    const bounds = card.getBoundingClientRect();
    const right = document.documentElement.clientWidth - viewportInset;
    const bottom = document.documentElement.clientHeight - viewportInset;
    const left = Math.min(anchor.left, right - bounds.width);
    const below = anchor.bottom + markerGap;
    const above = anchor.top - markerGap - bounds.height;
    const top = below + bounds.height <= bottom || above < viewportInset ? below : above;
    card.style.setProperty('--note-left', `${Math.max(viewportInset, left)}px`);
    card.style.setProperty('--note-top', `${Math.max(viewportInset, Math.min(top, bottom - bounds.height))}px`);
  }

  function closeCard(restoreFocus = false): void {
    if (!active) return;
    const { marker, card, target } = active;
    active = null;
    if (hasPopover) card.hidePopover();
    card.hidden = true;
    marker.setAttribute('aria-expanded', 'false');
    target?.classList.remove('reader-note-target-active');
    if (restoreFocus) marker.focus();
  }

  document.addEventListener('reader-dismiss', () => {
    if (active) closeCard();
  });

  function openCard(entry: NoteEntry): void {
    document.dispatchEvent(new Event('reader-dismiss'));
    const { marker, card, target, close } = entry;
    active = entry;
    card.hidden = false;
    if (hasPopover) card.showPopover();
    marker.setAttribute('aria-expanded', 'true');
    target?.classList.add('reader-note-target-active');
    positionCard(entry);
    close?.focus({ preventScroll: true });
  }

  for (const entry of entries) {
    entry.marker.addEventListener('click', () => {
      if (active === entry) closeCard(true);
      else openCard(entry);
    });
    entry.close?.addEventListener('click', () => closeCard(true));
    entry.back?.addEventListener('click', () => {
      closeCard();
      if (!entry.target) {
        entry.marker.focus();
        return;
      }
      if (!entry.target.hasAttribute('tabindex')) entry.target.tabIndex = -1;
      entry.target.focus({ preventScroll: true });
      entry.target.scrollIntoView({ block: 'center' });
    });
  }

  function openLinkedNote(id: string): boolean {
    const item = document.getElementById(id);
    const entry = item && entries.find((candidate: NoteEntry) => candidate.card.contains(item));
    if (!entry || !item) return false;
    for (let parent = entry.block.parentElement; parent; parent = parent.parentElement) {
      if (parent instanceof HTMLDetailsElement) parent.open = true;
    }
    entry.target?.scrollIntoView({ block: 'center' });
    layout();
    openCard(entry);
    const headerHeight =
      entry.card.querySelector<HTMLElement>('.reader-note-card-header')?.offsetHeight ?? 0;
    entry.card.scrollTop +=
      item.getBoundingClientRect().top - entry.card.getBoundingClientRect().top - headerHeight;
    return true;
  }

  for (const link of document.querySelectorAll<HTMLAnchorElement>('[data-reader-note-link]')) {
    link.addEventListener('click', (event: MouseEvent) => {
      if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
      const destination = new URL(location.href);
      destination.hash = link.hash;
      destination.searchParams.delete('question');
      if (!openLinkedNote(destination.hash.slice(1))) return;
      event.preventDefault();
      history.pushState(null, '', destination);
    });
  }

  function openLocationNote(): void {
    const legacy = new URL(location.href).searchParams.get('question');
    const id = /^#reader-note-(?:issues|discussions)-[1-9][0-9]*$/.test(location.hash)
      ? location.hash.slice(1)
      : /^[1-9][0-9]*$/.test(legacy || '')
        ? 'reader-note-discussions-' + legacy
        : '';
    if (id) openLinkedNote(id);
  }

  document.addEventListener('keydown', (event: KeyboardEvent) => {
    if (
      event.key !== 'Escape' ||
      event.defaultPrevented ||
      !active ||
      document.querySelector('dialog[open]')
    ) {
      return;
    }
    event.preventDefault();
    closeCard(active.block.contains(document.activeElement));
  });

  document.addEventListener('click', (event: MouseEvent) => {
    const target = event.target instanceof Element ? event.target : null;
    if (
      !active ||
      (target && active.block.contains(target)) ||
      target?.closest('dialog, [data-reader-note-link]') ||
      document.querySelector('dialog[open]')
    ) {
      return;
    }
    closeCard();
  });

  function overlaps(a: BoxArea, b: BoxArea | DOMRect): boolean {
    return a.left < b.right && a.right > b.left && a.top < b.bottom && a.bottom > b.top;
  }

  function layout(): void {
    const occupied: BoxArea[] = [];
    const viewportRight =
      main.querySelector('.content-wrapper > section')?.getBoundingClientRect().right ??
      document.documentElement.clientWidth;
    const code = desktop.matches ? [...main.querySelectorAll('pre, .hl.lean.block, .math.display')] : [];
    for (const entry of entries) {
      const { block, target } = entry;
      const collapsed = block.closest('details:not([open])');
      if (collapsed && active === entry) closeCard();
      block.classList.toggle(
        'is-side',
        desktop.matches && !!target && !collapsed && !block.closest('table, .table-scroll'),
      );
    }
    for (const { block, target, marker } of entries) {
      if (!block.classList.contains('is-side') || !target) continue;
      const targetRect = target.getBoundingClientRect();
      const rect = block.getBoundingClientRect();
      const width = marker.offsetWidth;
      const left = targetRect.right + markerGap;
      const right = left + width;
      const top = targetRect.top;
      const area: BoxArea = { left, right, top, bottom: top + marker.offsetHeight };
      const fits =
        targetRect.width &&
        right <= viewportRight &&
        !occupied.some((other: BoxArea) => overlaps(area, other)) &&
        !code.some((element: Element) => overlaps(area, element.getBoundingClientRect()));
      block.classList.toggle('is-side', Boolean(fits));
      if (fits) {
        block.style.setProperty('--marker-left', `${left - rect.left}px`);
        block.style.setProperty('--marker-top', `${top - rect.top}px`);
        occupied.push(area);
      }
    }
    if (active) {
      if (!active.marker.getClientRects().length) closeCard();
      else positionCard(active);
    }
  }

  let frame = 0;
  function scheduleLayout(): void {
    if (frame) return;
    frame = requestAnimationFrame(() => {
      frame = 0;
      layout();
    });
  }

  layout();
  if (document.readyState === 'complete') openLocationNote();
  else window.addEventListener('load', openLocationNote, { once: true });
  window.addEventListener('hashchange', openLocationNote);
  window.addEventListener('resize', scheduleLayout, { passive: true });
  window.addEventListener(
    'scroll',
    () => {
      if (active && !sheet.matches) positionCard(active);
    },
    { passive: true },
  );
  document.addEventListener(
    'toggle',
    (event: Event) => {
      if (event.target instanceof HTMLDetailsElement) scheduleLayout();
    },
    true,
  );
  if (typeof ResizeObserver === 'function') {
    const observer = new ResizeObserver(scheduleLayout);
    observer.observe(main);
    for (const { target } of entries) if (target) observer.observe(target);
  }
  document.fonts?.ready?.then(scheduleLayout);
})();

// Local receipts bridge the time between intake and the next published edition.
(() => {
  interface LocalReceipt {
    number: number;
    url?: string;
    title?: string;
    text?: string;
    quote?: string;
    anchor: string;
    session: string;
    edition: string;
    createdAt: string;
    mode: string;
  }

  const panel = document.querySelector<HTMLElement>('.study');
  if (!panel) return;
  const studyPanel: HTMLElement = panel;
  const ko = document.documentElement.lang === 'ko';
  const edition = ko ? 'ko' : 'en';
  const bookId = document.documentElement.dataset.bookId || 'lean4-compiler-verification';
  const session = studyPanel.dataset.session || studyPanel.dataset.chapter || '';
  const prefix = bookId + '-reader:receipt:' + edition + ':' + session + ':';
  const displayed = new Map<number, HTMLDivElement>();
  const receiptLifetime = 30 * 24 * 60 * 60 * 1000;
  const validIssueUrl = /^https:\/\/github\.com\/[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+\/issues\/([1-9][0-9]*)$/;

  function hide(number: number): void {
    const card = displayed.get(number);
    if (!card) return;
    const group = card.parentElement;
    card.remove();
    displayed.delete(number);
    if (group && !group.children.length) group.remove();
  }

  function discard(number: number): void {
    try {
      localStorage.removeItem(prefix + number);
    } catch {}
    hide(number);
  }

  function render(receipt: LocalReceipt | null | undefined): void {
    if (
      !receipt ||
      receipt.session !== session ||
      receipt.edition !== edition ||
      !Number.isSafeInteger(receipt.number) ||
      receipt.number < 1
    ) {
      return;
    }
    if (receipt.url !== undefined) {
      const m = validIssueUrl.exec(receipt.url);
      if (!m || Number(m[1]) !== receipt.number) return;
    }
    const { number } = receipt;
    const created = Date.parse(receipt.createdAt);
    if (
      !Number.isFinite(created) ||
      Date.now() - created >= receiptLifetime ||
      document.querySelector(
        `.reader-note-item[data-issue="${number}"], [data-review-source="issues/${number}"]`,
      )
    ) {
      discard(number);
      return;
    }
    if (displayed.has(number)) return;
    let target = receipt.anchor ? document.getElementById(receipt.anchor) : null;
    const aliases = new Set<HTMLElement>();
    while (target?.dataset.currentPassage && !aliases.has(target)) {
      aliases.add(target);
      target = document.getElementById(target.dataset.currentPassage);
    }
    const anchor = target?.id || '';
    let group = [...document.querySelectorAll<HTMLDivElement>('.reader-local-notes')].find(
      (node: HTMLDivElement) => node.dataset.notesFor === anchor,
    );
    if (!group) {
      group = document.createElement('div');
      group.className = 'reader-notes reader-local-notes';
      group.dataset.notesFor = anchor;
      (target?.closest('.table-scroll') || target || studyPanel).after(group);
    }
    const card = document.createElement('div');
    card.className = 'reader-local-receipt';
    const correction = receipt.mode === 'correction';
    const label = ko
      ? correction
        ? '내 정정 · 접수됨'
        : '내 질문 · 접수됨'
      : correction
        ? 'My correction · Received'
        : 'My question · Received';
    let headNode: HTMLElement;
    if (receipt.url) {
      const link = document.createElement('a');
      link.href = receipt.url;
      link.target = '_blank';
      link.rel = 'noopener noreferrer';
      link.textContent = label + ' (#' + number + ') ↗';
      headNode = link;
    } else {
      const strong = document.createElement('strong');
      strong.textContent = label + ' (#' + number + ')';
      headNode = strong;
    }
    const summary = document.createElement('p');
    summary.textContent = receipt.title || '';
    const close = document.createElement('button');
    close.type = 'button';
    close.textContent = '×';
    close.className = 'reader-local-receipt-close';
    close.setAttribute('aria-label', ko ? '영수증 숨기기' : 'Hide receipt');
    close.onclick = () => {
      discard(number);
      const destination = target || studyPanel.querySelector<HTMLElement>('[data-compose]');
      if (destination) {
        if (destination.tabIndex < 0) destination.tabIndex = -1;
        destination.focus({ preventScroll: true });
      }
    };
    card.append(headNode, close, summary);
    group.append(card);
    displayed.set(number, card);
  }

  function read(key: string): void {
    try {
      const raw = localStorage.getItem(key);
      if (raw !== null) render(JSON.parse(raw) as LocalReceipt);
    } catch {}
  }

  document.addEventListener('reader-receipt', (event: Event) => {
    const custom = event as CustomEvent<LocalReceipt>;
    render(custom.detail);
  });
  try {
    for (const key of Object.keys(localStorage)) {
      if (key.startsWith(prefix)) read(key);
    }
  } catch {}
  window.addEventListener('storage', (event: StorageEvent) => {
    if (!event.key?.startsWith(prefix)) return;
    if (event.newValue) read(event.key);
    else hide(Number(event.key.slice(prefix.length)));
  });
})();
