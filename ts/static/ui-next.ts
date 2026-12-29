// Personal annotations are local to this site's origin and shared by both editions.
(() => {
  type HighlightColor = 'amber' | 'mint' | 'sky' | 'rose';

  interface AnnotationItem {
    id: string;
    unitPath: string;
    passageId: string;
    order: number;
    section: string;
    sectionId: string;
    startOffset: number;
    endOffset: number;
    exactQuote: string;
    prefix: string;
    suffix: string;
    color: HighlightColor | null;
    note: string;
    createdAt: string;
    updatedAt: string;
  }

  interface AnnotationPayload {
    version: number;
    items: unknown[];
  }

  interface ProjectionPart {
    node: Node;
    math: boolean;
    start: number;
    end: number;
  }

  interface Projection {
    text: string;
    parts: ProjectionPart[];
  }

  interface ResolvedMatch {
    block: HTMLElement | null;
    start?: number;
    end?: number;
    score?: number;
    changed?: boolean;
  }

  interface PaintRange {
    start: number;
    end: number;
    item: AnnotationItem;
  }

  const mainEl = document.querySelector<HTMLElement>('main');
  if (!mainEl?.querySelector('.edition-switch')) return;
  const main: HTMLElement = mainEl;
  const root = document.documentElement;
  const ko = root.lang === 'ko';
  const t = (en: string, kr: string): string => (ko ? kr : en);
  const bookId = root.dataset.bookId || 'lean4-compiler-verification';
  const readerPrefix = bookId + '-reader:';
  const slug =
    main.querySelector<HTMLElement>('.study')?.dataset.slug ||
    (() => {
      const h1Id = main.querySelector<HTMLElement>('h1[id]')?.id || '';
      return /^(?:preface|part-[123])$/.test(h1Id) ? h1Id : undefined;
    })();
  const unitPath = slug ? (ko ? 'ko/' : '') + slug + '/' : '';
  const key = readerPrefix + 'annotations:v1';
  const colors = new Map<HighlightColor, string>([
    ['amber', t('Amber', '노랑')],
    ['mint', t('Mint', '초록')],
    ['sky', t('Sky', '파랑')],
    ['rose', t('Rose', '분홍')],
  ]);
  const name = t('Highlights & notes', '하이라이트·메모');
  const closeLabel = t('Close', '닫기');
  const noteLabel = t('Note', '메모');
  const missingLabel = t('Source changed', '원문 변경됨');
  const blocks = [...main.querySelectorAll<HTMLElement>('[data-passage][id]')];
  const excluded =
    'button,input,select,textarea,script,style,[contenteditable],.workbook,.lean-lab,.monaco-editor,.cm-editor,.study,.reader-notes,.pl-note-badge,.permalink-widget,a[href^="#"].anchor, [data-current-passage]';

  function make<K extends keyof HTMLElementTagNameMap>(
    tag: K,
    textContent = '',
    className = '',
  ): HTMLElementTagNameMap[K] {
    return Object.assign(document.createElement(tag), { textContent, className });
  }

  function button(
    label: string,
    action: (event: MouseEvent) => void,
    className = '',
  ): HTMLButtonElement {
    return Object.assign(make('button', label, className), {
      type: 'button' as const,
      onclick: action,
    });
  }

  function dialog(label: string, className: string): HTMLDialogElement {
    const node = make('dialog', '', className);
    node.setAttribute('aria-label', label);
    document.body.append(node);
    return node;
  }

  function open(node: HTMLDialogElement, trigger?: HTMLElement | null): void {
    if (node.open) return;
    document.dispatchEvent(new Event('reader-dismiss'));
    node.showModal();
    node.addEventListener(
      'close',
      () => {
        if (
          !document.querySelector('dialog[open]') &&
          document.activeElement === document.body &&
          trigger?.getClientRects().length
        ) {
          trigger.focus({ preventScroll: true });
        }
      },
      { once: true },
    );
  }

  const status = make('div', '', 'pl-annotations-status');
  status.setAttribute('role', 'status');
  const toolbar = make('div', '', 'pl-highlight-toolbar');
  toolbar.hidden = true;
  toolbar.setAttribute('role', 'group');
  toolbar.setAttribute('aria-label', name);
  toolbar.setAttribute('aria-keyshortcuts', 'Alt+H');
  document.body.append(toolbar, status);
  const drawer = dialog(name, 'pl-annotation-dialog pl-annotation-drawer');
  const editor = dialog(noteLabel, 'pl-annotation-dialog pl-note-editor');
  let launch: HTMLButtonElement | undefined;
  let selection: AnnotationItem[] | null = null;
  let selected: HTMLElement | null = null;
  let positionFrame = 0;
  const count = make('span', '', 'pl-annotations-count');
  const locations = new Map<string, ResolvedMatch>();

  const unitPathPattern =
    /^(?:ko\/)?(?:chapter-(?:0[0-9]|10)|preface|part-[123])\/$/;

  function unpack(rawPayload: unknown): AnnotationItem[] {
    const payload = rawPayload as AnnotationPayload | null;
    if (payload?.version !== 1 || !Array.isArray(payload.items)) throw new Error('Invalid backup');
    return payload.items.map((rawItem: unknown): AnnotationItem => {
      const item = rawItem as Record<string, unknown> | null;
      const strings = [
        'id',
        'unitPath',
        'passageId',
        'exactQuote',
        'prefix',
        'suffix',
        'note',
        'createdAt',
        'updatedAt',
      ] as const;
      if (
        !item ||
        !strings.every((field) => typeof item[field] === 'string') ||
        !/^[a-zA-Z0-9_-]{1,128}$/.test(item.id as string) ||
        !unitPathPattern.test(item.unitPath as string) ||
        !(item.passageId as string) ||
        !(item.exactQuote as string) ||
        !(item.color === null || colors.has(item.color as HighlightColor)) ||
        !(item.color || item.note) ||
        !Number.isFinite(Date.parse(item.createdAt as string)) ||
        !Number.isFinite(Date.parse(item.updatedAt as string)) ||
        typeof item.startOffset !== 'number' ||
        !Number.isSafeInteger(item.startOffset) ||
        item.startOffset < 0 ||
        item.endOffset !== item.startOffset + (item.exactQuote as string).length
      ) {
        throw new Error('Invalid annotation');
      }
      return {
        id: item.id as string,
        unitPath: item.unitPath as string,
        passageId: item.passageId as string,
        startOffset: item.startOffset,
        endOffset: item.endOffset as number,
        exactQuote: item.exactQuote as string,
        prefix: item.prefix as string,
        suffix: item.suffix as string,
        color: (item.color as HighlightColor | null) ?? null,
        note: item.note as string,
        createdAt: item.createdAt as string,
        updatedAt: item.updatedAt as string,
        order:
          typeof item.order === 'number' && Number.isSafeInteger(item.order) && item.order >= 0
            ? item.order
            : Number.MAX_SAFE_INTEGER,
        section: typeof item.section === 'string' ? item.section : '',
        sectionId: typeof item.sectionId === 'string' ? item.sectionId : '',
      };
    });
  }

  function read(): AnnotationItem[] {
    const value = localStorage.getItem(key);
    return value === null ? [] : unpack(JSON.parse(value));
  }

  function notify(message: string): void {
    status.textContent = message;
  }

  let items: AnnotationItem[] = [];
  try {
    items = read();
  } catch {
    notify(t('Personal annotations could not be read.', '개인 주석을 읽을 수 없습니다.'));
  }

  function update(
    change: (previous: AnnotationItem[]) => AnnotationItem[] | null,
    feedback: (text: string) => void = notify,
  ): boolean {
    try {
      const next = change(read());
      if (next === null) {
        feedback(
          t('This annotation was deleted in another tab.', '다른 탭에서 이 주석을 삭제했습니다.'),
        );
        return false;
      }
      localStorage.setItem(key, JSON.stringify({ version: 1, items: next }));
      items = next;
    } catch {
      feedback(
        t(
          'Could not save on this device. Check available storage.',
          '기기에 저장할 수 없습니다. 저장 공간을 확인해 주세요.',
        ),
      );
      return false;
    }
    notify('');
    refresh();
    return true;
  }

  window.addEventListener('storage', (event: StorageEvent) => {
    if (event.storageArea !== localStorage || (event.key !== key && event.key !== null)) return;
    try {
      items = read();
      refresh();
    } catch {
      notify(t('Personal annotations could not be synced.', '개인 주석을 동기화할 수 없습니다.'));
    }
  });

  // A formula contributes one TeX token. Wrapping that token keeps both KaTeX trees intact.
  function projection(block: HTMLElement): Projection {
    let text = '';
    const parts: ProjectionPart[] = [];
    function visit(node: Node): void {
      const math =
        node instanceof Element && node.matches('.katex,.math.inline,.math.display');
      if (node.nodeType === Node.TEXT_NODE || math) {
        const tex =
          math && node instanceof Element
            ? (node.querySelector('annotation')?.textContent ?? node.textContent ?? '')
            : '';
        const value = math ? '$' + tex + '$' : (node.textContent ?? '');
        if (value) parts.push({ node, math, start: text.length, end: text.length + value.length });
        text += value;
      } else if (
        node instanceof Element &&
        !node.matches(excluded) &&
        (node === block || !node.matches('[data-passage]'))
      ) {
        node.childNodes.forEach(visit);
      }
    }
    visit(block);
    return { text, parts };
  }

  function selectionAnchor(range: Range, block: HTMLElement): AnnotationItem | null {
    const { text, parts } = projection(block);
    let start: number | undefined;
    let end: number | undefined;
    for (const part of parts) {
      if (!range.intersectsNode(part.node)) continue;
      const from =
        part.node === range.startContainer && !part.math
          ? part.start + range.startOffset
          : part.start;
      const to =
        part.node === range.endContainer && !part.math
          ? part.start + range.endOffset
          : part.end;
      if (from === to) continue;
      start ??= from;
      end = to;
    }
    return anchor(block, text, start, end);
  }

  function anchor(
    block: HTMLElement,
    text: string,
    start: number | undefined,
    end: number | undefined,
  ): AnnotationItem | null {
    if (start === undefined || end === undefined || !text.slice(start, end).trim()) return null;
    const now = new Date().toISOString();
    const section = block.closest('section');
    const heading = section?.querySelector<HTMLElement>(
      ':scope > :is(h2,h3,h4,h5,h6), :scope > header :is(h2,h3,h4,h5,h6)',
    );
    return {
      id: crypto.randomUUID(),
      unitPath,
      passageId: block.id,
      order: blocks.indexOf(block),
      section: (heading?.textContent || '').replace(/🔗/g, '').trim(),
      sectionId: heading?.id || '',
      startOffset: start,
      endOffset: end,
      exactQuote: text.slice(start, end),
      prefix: text.slice(Math.max(0, start - 48), start),
      suffix: text.slice(end, end + 48),
      color: null,
      note: '',
      createdAt: now,
      updatedAt: now,
    };
  }

  function passage(id: string): HTMLElement | null {
    const target = document.getElementById(id);
    const current = target?.dataset.currentPassage;
    return (current ? document.getElementById(current) : target)?.closest<HTMLElement>(
      '[data-passage]',
    ) ?? null;
  }

  interface CandidateMatch {
    block: HTMLElement;
    start: number;
    end: number;
    score: number;
  }

  function matches(
    item: AnnotationItem,
    block: HTMLElement,
    project: (b: HTMLElement) => Projection,
  ): CandidateMatch[] {
    const { text } = project(block);
    const quote = item.exactQuote;
    const candidates: CandidateMatch[] = [];
    for (let index = text.indexOf(quote); index !== -1; index = text.indexOf(quote, index + 1)) {
      const before = text.slice(Math.max(0, index - item.prefix.length), index);
      const after = text.slice(index + quote.length, index + quote.length + item.suffix.length);
      let score = 0;
      // Count matching context nearest the quote, allowing additions at the edges.
      while (score < before.length && before.at(-1 - score) === item.prefix.at(-1 - score)) {
        score++;
      }
      for (let i = 0; i < after.length && after[i] === item.suffix[i]; i++) score++;
      candidates.push({ block, start: index, end: index + quote.length, score });
    }
    return candidates;
  }

  function best(candidates: CandidateMatch[]): CandidateMatch | null {
    candidates.sort((a, b) => b.score - a.score);
    return candidates[0] && candidates[0].score !== candidates[1]?.score ? candidates[0] : null;
  }

  const minimumQuoteLength = 8;
  const minimumContextScore = 12;
  function resolve(
    item: AnnotationItem,
    project: (b: HTMLElement) => Projection,
  ): ResolvedMatch {
    const target = passage(item.passageId);
    const local = target ? matches(item, target, project) : [];
    const exact = local.find(
      (match) =>
        match.start === item.startOffset &&
        match.score === item.prefix.length + item.suffix.length,
    );
    if (exact) return exact;
    // A relocated quote needs independent support from its surrounding text.
    if (item.exactQuote.trim().length >= minimumQuoteLength) {
      const elsewhere = blocks
        .filter((block) => block !== target)
        .flatMap((block) => matches(item, block, project));
      const match = best([...local, ...elsewhere]);
      if (match && match.score >= minimumContextScore) return match;
    }
    return { block: target, changed: true };
  }

  function sameRange(rows: AnnotationItem[], targetAnchor: AnnotationItem): AnnotationItem | undefined {
    return rows.find((row) => {
      if (row.unitPath !== targetAnchor.unitPath || row.exactQuote !== targetAnchor.exactQuote) {
        return false;
      }
      const match = resolve(row, projection);
      return (
        !match.changed &&
        match.block?.id === targetAnchor.passageId &&
        match.start === targetAnchor.startOffset &&
        match.end === targetAnchor.endOffset
      );
    });
  }

  function saveSelection(
    rows: AnnotationItem[],
    targetAnchor: AnnotationItem,
    changes: Partial<Pick<AnnotationItem, 'color' | 'note'>>,
  ): AnnotationItem[] {
    const item = sameRange(rows, targetAnchor) || targetAnchor;
    return [
      ...rows.filter((row) => row.id !== item.id),
      { ...item, ...changes, updatedAt: new Date().toISOString() },
    ];
  }

  function mark(node: Node, item: AnnotationItem): void {
    const el = make('mark', '', 'pl-user-highlight');
    el.dataset.hlId = item.id;
    if (item.color) el.dataset.hlColor = item.color;
    (node as ChildNode).before(el);
    el.append(node);
  }

  function paint(ranges: PaintRange[], parts: ProjectionPart[]): void {
    for (const { node, math, start, end } of parts) {
      const overlaps = ranges.filter((range) => range.start < end && range.end > start);
      if (!overlaps.length) continue;
      if (math) {
        for (const { item } of overlaps) mark(node, item);
        continue;
      }
      const boundaries = [
        ...new Set([
          start,
          end,
          ...overlaps.flatMap((range) => [
            Math.max(start, range.start),
            Math.min(end, range.end),
          ]),
        ]),
      ].sort((a, b) => a - b);
      let textNode: Text | null = node as Text;
      for (let i = 1; i < boundaries.length; i++) {
        if (!textNode) break;
        const from = boundaries[i - 1];
        const to = boundaries[i];
        const tail: Text | null = to < end ? textNode.splitText(to - from) : null;
        for (const range of overlaps) {
          if (range.start <= from && range.end >= to) mark(textNode, range.item);
        }
        textNode = tail;
      }
    }
  }

  const rail = make('aside', '', 'pl-note-rail');
  rail.setAttribute('aria-label', t('Personal notes in view', '읽는 곳의 개인 메모'));

  function updateRail(): void {
    positionFrame = 0;
    if (
      !rail.isConnected ||
      !rail.parentElement?.getClientRects().length ||
      rail.contains(document.activeElement)
    ) {
      return;
    }
    const visible = items.filter((item) => {
      const block = locations.get(item.id)?.block;
      if (!item.note || !block?.getClientRects().length) return false;
      const rect = block.getBoundingClientRect();
      return rect.bottom > 64 && rect.top < innerHeight;
    });
    const signature = JSON.stringify(visible.map((item) => [item.id, item.note]));
    if (rail.dataset.visible === signature) return;
    rail.dataset.visible = signature;
    rail.replaceChildren(
      ...visible.map((item) => {
        const card = make('article', '', 'pl-note-card');
        card.append(
          make('p', item.note),
          button(t('Edit note', '메모 편집'), (event) =>
            edit(item, event.currentTarget as HTMLElement),
          ),
        );
        return card;
      }),
    );
  }

  function scheduleRail(): void {
    if (!positionFrame) positionFrame = requestAnimationFrame(updateRail);
  }
  addEventListener('scroll', scheduleRail, { passive: true });
  addEventListener('resize', scheduleRail, { passive: true });
  document.addEventListener('toggle', scheduleRail, true);

  function refresh(): void {
    const parents = new Set<Node>();
    for (const el of main.querySelectorAll('.pl-user-highlight')) {
      if (el.parentNode) parents.add(el.parentNode);
      el.replaceWith(...el.childNodes);
    }
    for (const parent of parents) if (parent.isConnected) parent.normalize();
    for (const badge of main.querySelectorAll('.pl-note-badge')) badge.remove();
    locations.clear();
    const cache = new Map<HTMLElement, Projection>();
    function project(block: HTMLElement): Projection {
      let cached = cache.get(block);
      if (!cached) {
        cached = projection(block);
        cache.set(block, cached);
      }
      return cached;
    }
    const ranges = new Map<HTMLElement, PaintRange[]>();
    for (const item of items.filter((item) => item.unitPath === unitPath)) {
      const match = resolve(item, project);
      locations.set(item.id, match);
      const { block, changed } = match;
      if (block && item.note) {
        const badge = button(
          t('Note', '메모'),
          (event) => edit(item, event.currentTarget as HTMLElement),
          'pl-note-badge',
        );
        block.after(badge);
      }
      if (!block || changed || !item.color || match.start === undefined || match.end === undefined) {
        continue;
      }
      const existing = ranges.get(block) || [];
      existing.push({ start: match.start, end: match.end, item });
      ranges.set(block, existing);
    }
    for (const [block, highlights] of ranges) paint(highlights, project(block).parts);
    count.textContent = '(' + items.length + ')';
    scheduleRail();
    if (drawer.open) renderList();
    document.dispatchEvent(new Event('reader-annotations-change'));
  }

  function colorButtons(
    chosen: HighlightColor | null,
    onSelect: (color: HighlightColor) => void,
  ): HTMLDivElement {
    const group = make('div', '', 'pl-highlight-colors');
    group.setAttribute('role', 'group');
    group.setAttribute('aria-label', t('Highlight color', '형광펜 색상'));
    for (const [color, label] of colors) {
      const control = button(label, () => onSelect(color));
      control.dataset.hlColor = color;
      control.setAttribute('aria-pressed', String(color === chosen));
      group.append(control);
    }
    return group;
  }

  function hideToolbar(): void {
    toolbar.hidden = true;
    selection = null;
    selected = null;
  }

  function place(rect: DOMRect): void {
    toolbar.hidden = false;
    const width = toolbar.offsetWidth;
    const height = toolbar.offsetHeight;
    const left = Math.min(rect.left, document.documentElement.clientWidth - width - 8);
    let top = rect.top - height - 8;
    if (top < 8) top = rect.bottom + 8;
    toolbar.style.left = Math.max(8, left) + 'px';
    toolbar.style.top = Math.max(8, Math.min(top, innerHeight - height - 8)) + 'px';
  }

  function cancelSelection(): void {
    getSelection()?.removeAllRanges();
    hideToolbar();
  }

  toolbar.addEventListener('pointerdown', (event: PointerEvent) => {
    const target = event.target instanceof Element ? event.target : null;
    if (target?.closest('button')) event.preventDefault();
  });

  let selectionFrame = 0;
  document.addEventListener('selectionchange', () => {
    if (selectionFrame) return;
    selectionFrame = requestAnimationFrame(() => {
      selectionFrame = 0;
      const current = getSelection();
      if (!current || current.isCollapsed) {
        if (selection && !toolbar.contains(document.activeElement)) hideToolbar();
        return;
      }
      if (document.querySelector('dialog[open]') || main.classList.contains('picking-passage')) {
        return;
      }
      const range = current.getRangeAt(0);
      const at = (node: Node): HTMLElement | null => {
        if (node.parentElement?.closest(excluded)) return null;
        const el = node instanceof Element ? node : node.parentElement;
        return el?.closest<HTMLElement>('[data-passage]') ?? null;
      };
      const start = at(range.startContainer);
      const end = at(range.endContainer);
      if (!start || !end || !blocks.includes(start) || !blocks.includes(end)) {
        hideToolbar();
        return;
      }
      const chosen = blocks
        .slice(blocks.indexOf(start), blocks.indexOf(end) + 1)
        .map((block) => selectionAnchor(range, block))
        .filter((item): item is AnnotationItem => item !== null);
      if (!chosen.length) {
        hideToolbar();
        return;
      }
      selection = chosen;
      selected = null;
      toolbar.replaceChildren(
        colorButtons(null, (color) => {
          cancelSelection();
          update((previous) =>
            chosen.reduce((rows, item) => saveSelection(rows, item, { color }), previous),
          );
        }),
        button(noteLabel, () => {
          cancelSelection();
          edit(
            sameRange(items, chosen[0]) || { ...chosen[0], color: 'amber' },
            start,
            chosen.slice(1),
          );
        }),
      );
      place(range.getBoundingClientRect());
    });
  });

  main.addEventListener('click', (event: MouseEvent) => {
    const target = event.target instanceof Element ? event.target : null;
    const el = target?.closest<HTMLElement>('.pl-user-highlight');
    const sel = getSelection();
    if (!el || !sel?.isCollapsed) return;
    const item = items.find((row) => row.id === el.dataset.hlId);
    if (!item) return;
    selected = el;
    selection = null;
    toolbar.replaceChildren(
      colorButtons(item.color, (color) => {
        hideToolbar();
        update((previous) =>
          previous.map((row) =>
            row.id === item.id ? { ...row, color, updatedAt: new Date().toISOString() } : row,
          ),
        );
      }),
      button(noteLabel, () => edit(item, el)),
      button(t('Copy quote', '인용 복사'), () => {
        void (async () => {
          try {
            await navigator.clipboard.writeText(item.exactQuote);
            notify(t('Quote copied.', '인용문을 복사했습니다.'));
          } catch {
            notify(t('Could not copy the quote.', '인용문을 복사할 수 없습니다.'));
          }
        })();
      }),
      button(t('Delete', '삭제'), () => {
        hideToolbar();
        update((previous) => previous.filter((row) => row.id !== item.id));
      }),
    );
    place(el.getBoundingClientRect());
  });

  document.addEventListener('click', (event: MouseEvent) => {
    const target = event.target instanceof Element ? event.target : null;
    if (selected && !target?.closest('.pl-user-highlight,.pl-highlight-toolbar')) hideToolbar();
  });

  document.addEventListener('keydown', (event: KeyboardEvent) => {
    if (event.key === 'Escape' && !toolbar.hidden) hideToolbar();
    if (event.altKey && event.key.toLowerCase() === 'h' && !toolbar.hidden) {
      event.preventDefault();
      toolbar.querySelector<HTMLButtonElement>('button')?.focus();
    }
  });
  document.addEventListener('reader-dismiss', hideToolbar);
  addEventListener(
    'scroll',
    () => {
      if (selected) {
        place(selected.getBoundingClientRect());
      } else {
        const sel = getSelection();
        if (selection && sel && !sel.isCollapsed) {
          place(sel.getRangeAt(0).getBoundingClientRect());
        }
      }
    },
    { passive: true },
  );

  function edit(
    item: AnnotationItem,
    trigger?: HTMLElement | null,
    extra: AnnotationItem[] = [],
  ): void {
    if (trigger?.matches('[data-passage]')) trigger.tabIndex = -1;
    const existing = items.some((row) => row.id === item.id);
    let color = item.color;
    const title = make('h2', t('Personal note', '개인 메모'));
    const quote = make(
      'blockquote',
      [item.exactQuote, ...extra.map((row) => row.exactQuote)].join('\n'),
    );
    const field = make('textarea');
    field.value = item.note;
    field.rows = 5;
    field.maxLength = 20000;
    field.setAttribute('aria-label', noteLabel);
    field.autofocus = true;
    const message = make('p', '', 'pl-annotation-message');
    message.setAttribute('role', 'status');
    const feedback = (text: string): void => {
      message.textContent = text;
    };
    const actions = make('div', '', 'pl-annotation-actions');
    const swatches = make('div');
    function chooseColor(chosen: HighlightColor): void {
      color = chosen;
      swatches.replaceChildren(colorButtons(color, chooseColor));
    }
    if (item.color) chooseColor(item.color);
    const commit = button(t('Save', '저장'), () => {
      const note = field.value.trim();
      if (!color && !note) {
        feedback(t('Enter a note first.', '메모를 입력해 주세요.'));
        return;
      }
      if (
        update((previous) => {
          const changes = { color, note };
          let next: AnnotationItem[];
          if (existing) {
            if (!previous.some((row) => row.id === item.id)) return null;
            next = previous.map((row) =>
              row.id === item.id
                ? { ...row, ...changes, updatedAt: new Date().toISOString() }
                : row,
            );
          } else {
            next = saveSelection(previous, item, changes);
          }
          return extra.reduce(
            (rows, row) => saveSelection(rows, row, { color: color || 'amber' }),
            next,
          );
        }, feedback)
      ) {
        editor.close();
      }
    });
    actions.append(
      commit,
      button(closeLabel, () => editor.close()),
    );
    if (existing) {
      actions.append(
        button(t('Delete', '삭제'), () => {
          if (update((previous) => previous.filter((row) => row.id !== item.id), feedback)) {
            editor.close();
          }
        }),
      );
    }
    editor.replaceChildren(title, quote, field, swatches, message, actions);
    open(editor, trigger);
  }

  function ordered(): AnnotationItem[] {
    const chapter = (row: AnnotationItem): number => {
      if (/(?:^|\/)preface\/$/.test(row.unitPath)) return -10;
      const partMatch = row.unitPath.match(/part-([123])\/$/);
      if (partMatch) {
        const p = Number(partMatch[1]);
        return p === 1 ? 0.5 : p === 2 ? 5.5 : 7.5;
      }
      const chMatch = row.unitPath.match(/chapter-(\d+)/);
      if (chMatch) return Number(chMatch[1]);
      return 1000;
    };
    return [...items].sort(
      (a, b) =>
        chapter(a) - chapter(b) ||
        a.unitPath.localeCompare(b.unitPath) ||
        a.order - b.order ||
        a.startOffset - b.startOffset,
    );
  }

  function link(item: AnnotationItem, navigate = false): string {
    const url = new URL(item.unitPath + 'index.html', document.baseURI);
    const match = locations.get(item.id);
    url.hash = match?.block?.id || (match?.changed && item.sectionId) || item.passageId;
    if (navigate) url.searchParams.set('annotation', item.id);
    return url.href;
  }

  function go(item: AnnotationItem): void {
    if (item.unitPath !== unitPath) {
      location.href = link(item, true);
      return;
    }
    const match = locations.get(item.id);
    const block: HTMLElement =
      match?.block ||
      (item.sectionId ? document.getElementById(item.sectionId) : null) ||
      main.querySelector<HTMLElement>('h1') ||
      main;
    if (match?.changed) notify(missingLabel);
    for (let el: HTMLElement | null = block; el; el = el.parentElement) {
      if (el instanceof HTMLDetailsElement) el.open = true;
    }
    history.replaceState(history.state, '', link(item));
    const highlights = [...block.querySelectorAll<HTMLElement>('.pl-user-highlight')].filter(
      (el) => el.dataset.hlId === item.id,
    );
    const target = highlights[0] || block;
    target.scrollIntoView({ block: 'center' });
    block.tabIndex = -1;
    block.focus({ preventScroll: true });
    const animated = highlights.length ? highlights : [block];
    for (const el of animated) {
      el.classList.remove('pl-annotation-flash');
      requestAnimationFrame(() => el.classList.add('pl-annotation-flash'));
    }
  }

  function download(filename: string, content: string, type: string): void {
    const href = URL.createObjectURL(new Blob([content], { type }));
    const a = Object.assign(make('a'), { href, download: filename });
    a.click();
    setTimeout(() => URL.revokeObjectURL(href), 1000);
  }

  function markdown(): string {
    let chapter: string | undefined;
    let section: string | null = null;
    const chunks = ['# ' + name];
    const escape = (text: string): string => text.replace(/[\\`*_{}[\]<>#+.!|]/g, '\\$&');
    for (const item of ordered()) {
      if (chapter !== item.unitPath) {
        chapter = item.unitPath;
        section = null;
        chunks.push('## ' + chapter.replace(/\/$/, ''));
      }
      if (item.section && section !== item.section) {
        section = item.section;
        chunks.push('### ' + escape(section));
      }
      chunks.push(
        item.exactQuote
          .split('\n')
          .map((line) => '> ' + escape(line))
          .join('\n'),
      );
      if (item.note) chunks.push(escape(item.note));
      chunks.push('[' + t('Open passage', '문단 열기') + '](<' + link(item) + '>)');
    }
    return chunks.join('\n\n') + '\n';
  }

  const filters = make('div', '', 'pl-annotation-actions');
  const search = make('input');
  search.type = 'search';
  search.placeholder = t('Search notes and quotes', '메모와 인용문 검색');
  search.setAttribute('aria-label', search.placeholder);
  const colorFilter = make('select');
  const noteFilter = make('select');

  function options(
    select: HTMLSelectElement,
    label: string,
    rows: ReadonlyArray<readonly [string, string]>,
  ): void {
    select.setAttribute('aria-label', label);
    select.append(
      ...rows.map(([value, optLabel]) => Object.assign(make('option', optLabel), { value })),
    );
  }
  options(colorFilter, t('Filter by color', '색상 필터'), [
    ['', t('All colors', '모든 색상')],
    ...colors,
  ]);
  options(noteFilter, t('Filter by note', '메모 필터'), [
    ['', t('All entries', '모든 항목')],
    ['yes', t('With notes', '메모 있음')],
    ['no', t('Without notes', '메모 없음')],
  ]);
  const list = make('ul', '', 'pl-annotation-list');
  const message = make('p', '', 'pl-annotation-message');
  message.setAttribute('role', 'status');
  let all = !unitPath;
  const currentTab = button(t('Current chapter', '현재 장'), () => setScope(false));
  const allTab = button(t('Whole book', '전체 교재'), () => setScope(true));
  currentTab.disabled = !unitPath;

  function setScope(wholeBook: boolean): void {
    all = wholeBook;
    currentTab.setAttribute('aria-pressed', String(!all));
    allTab.setAttribute('aria-pressed', String(all));
    renderList();
  }

  const normalize = (text: string): string =>
    text.normalize().toLowerCase().replace(/\s+/g, ' ').trim();
  const includes = (entry: AnnotationItem, query: string): boolean =>
    normalize(entry.note + ' ' + entry.exactQuote).includes(query);

  function renderList(): void {
    const results = ordered().filter(
      (item) =>
        (all || item.unitPath === unitPath) &&
        (!colorFilter.value || item.color === colorFilter.value) &&
        (!noteFilter.value || Boolean(item.note) === (noteFilter.value === 'yes')) &&
        includes(item, normalize(search.value)),
    );
    message.textContent = results.length
      ? ''
      : t('No matching annotations.', '조건에 맞는 하이라이트·메모가 없습니다.');
    list.replaceChildren(
      ...results.map((item) => {
        const row = make('li');
        const label = make(
          'small',
          item.unitPath + (item.color ? ' · ' + colors.get(item.color) : ''),
        );
        const quote = make('a', item.exactQuote);
        quote.href = link(item, true);
        quote.onclick = (event: MouseEvent) => {
          if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
          event.preventDefault();
          drawer.close();
          go(item);
        };
        row.append(label, quote);
        if (item.note) row.append(make('p', item.note));
        if (locations.get(item.id)?.changed) {
          row.append(make('span', missingLabel, 'pl-source-changed'));
        }
        row.append(
          button(t('Edit', '편집'), (event) => edit(item, event.currentTarget as HTMLElement)),
        );
        return row;
      }),
    );
  }
  search.oninput = colorFilter.onchange = noteFilter.onchange = renderList;
  filters.append(currentTab, allTab, search, colorFilter, noteFilter);
  const actions = make('div', '', 'pl-annotation-actions');
  const input = make('input');
  input.type = 'file';
  input.accept = '.json,application/json';
  input.hidden = true;
  const backupMessage = make('p', '', 'pl-annotation-message');
  backupMessage.setAttribute('role', 'status');
  input.onchange = async () => {
    const file = input.files?.[0];
    if (!file) return;
    try {
      const incoming = unpack(JSON.parse(await file.text()));
      if (
        update(
          (previous) => {
            const merged = new Map(previous.map((item) => [item.id, item]));
            for (const item of incoming) {
              const old = merged.get(item.id);
              if (!old || Date.parse(item.updatedAt) > Date.parse(old.updatedAt)) {
                merged.set(item.id, item);
              }
            }
            return [...merged.values()];
          },
          (text) => {
            backupMessage.textContent = text;
          },
        )
      ) {
        backupMessage.textContent = t('Backup imported.', '백업을 가져왔습니다.');
      }
    } catch {
      backupMessage.textContent = t(
        'Invalid annotation backup.',
        '올바른 하이라이트·메모 백업이 아닙니다.',
      );
    } finally {
      input.value = '';
    }
  };
  actions.append(
    button(t('Export Markdown', 'Markdown 내보내기'), () =>
      download('learning-notes.md', markdown(), 'text/markdown'),
    ),
    button(t('Export JSON', 'JSON 내보내기'), () =>
      download(
        'learning-notes.json',
        JSON.stringify({ version: 1, items }, null, 2),
        'application/json',
      ),
    ),
    button(t('Import JSON', 'JSON 가져오기'), () => input.click()),
    button(closeLabel, () => drawer.close()),
  );
  drawer.append(
    make('h2', t('My highlights & notes', '내 하이라이트·메모')),
    filters,
    actions,
    input,
    backupMessage,
    message,
    list,
  );

  function openDrawer(): void {
    setScope(all);
    open(drawer, launch);
    search.focus();
  }

  window.readerAnnotations = {
    mount(tools: HTMLElement, lane: HTMLElement | null): void {
      launch = button(name, openDrawer, 'pl-annotations-launch');
      launch.setAttribute('aria-haspopup', 'dialog');
      launch.append(' ', count);
      tools.append(launch);
      lane?.append(rail);
      // Verso renders KaTeX in its earlier DOMContentLoaded listener.
      document.addEventListener(
        'DOMContentLoaded',
        () => {
          refresh();
          const url = new URL(location.href);
          const item = items.find(
            (row) => row.id === url.searchParams.get('annotation') && row.unitPath === unitPath,
          );
          if (item) requestAnimationFrame(() => go(item));
        },
        { once: true },
      );
    },
    note(block: HTMLElement): void {
      const { text } = projection(block);
      const item = anchor(block, text, 0, text.length);
      if (item) edit(sameRange(items, item) || item, block);
    },
    commands(query: string): AnnotationCommandItem[] {
      const title = t('Open my highlights & notes', '내 하이라이트·메모 열기');
      const command: AnnotationCommandItem[] = normalize(
        title + ' notes highlights 메모 형광펜',
      ).includes(query)
        ? [{ title, open: openDrawer }]
        : [];
      if (!query) return command;
      return [
        ...command,
        ...ordered()
          .filter((item) => includes(item, query))
          .map((item) => ({
            title: noteLabel + ' · ' + (item.note || item.exactQuote).slice(0, 160),
            href: link(item, true),
            open: () => go(item),
          })),
      ];
    },
  };

  const styles = document.createElement('style');
  styles.textContent = `
:root {
  --pl-ink: #241b14;
  --pl-amber: #ffdf83;
  --pl-mint: #a7e8bc;
  --pl-sky: #b6dcff;
  --pl-rose: #ffc3d9;
}
:root[data-textbook-dark] {
  --pl-ink: #fffaf2;
  --pl-amber: #674d14;
  --pl-mint: #23543b;
  --pl-sky: #204d70;
  --pl-rose: #722e50;
}
[data-hl-color="amber"] { --pl-swatch: var(--pl-amber); }
[data-hl-color="mint"] { --pl-swatch: var(--pl-mint); }
[data-hl-color="sky"] { --pl-swatch: var(--pl-sky); }
[data-hl-color="rose"] { --pl-swatch: var(--pl-rose); }
.pl-user-highlight,
.pl-highlight-colors button[data-hl-color] {
  background: var(--pl-swatch);
  color: var(--pl-ink);
}
.pl-user-highlight {
  border-radius: .16em;
  cursor: pointer;
  print-color-adjust: exact;
}
.pl-user-highlight :is(.katex, .term-ref) { color: inherit; }
.pl-highlight-toolbar,
.pl-annotation-dialog,
.pl-note-card,
.pl-annotations-status:not(:empty) {
  background: var(--textbook-surface, Canvas);
  color: var(--textbook-ink, CanvasText);
  border: 1px solid var(--textbook-border, GrayText);
  border-radius: .75rem;
  box-shadow: 0 4px 18px #0003;
  font: .9rem/1.45 system-ui, sans-serif;
  box-sizing: border-box;
}
.pl-highlight-toolbar {
  display: flex;
  position: fixed;
  z-index: 108;
  width: max-content;
  max-width: calc(100vw - 16px);
  flex-wrap: wrap;
  gap: .35rem;
  padding: .45rem;
}
.pl-highlight-toolbar[hidden] { display: none; }
.pl-highlight-colors,
.pl-annotation-actions {
  display: flex;
  flex-wrap: wrap;
  gap: .35rem;
  align-items: center;
}
:is(.pl-highlight-toolbar, .pl-annotation-dialog, .pl-note-card) button,
.pl-note-badge {
  border: 1px solid var(--textbook-border, GrayText);
  border-radius: .4rem;
  padding: .32rem .55rem;
  background: var(--textbook-raised, Canvas);
  color: inherit;
  cursor: pointer;
  font: inherit;
}
.pl-note-badge { font: .76rem/1.3 system-ui, sans-serif; }
.pl-annotations-count {
  margin-inline-start: .2rem;
  padding: .07em .3em;
  border: 1px solid var(--textbook-border, GrayText);
  border-radius: .7em;
  font-variant-numeric: tabular-nums;
}
:is(.pl-highlight-toolbar, .pl-annotation-dialog, .pl-note-card) button:is(:hover, [aria-pressed="true"]) {
  text-decoration: underline;
  border-color: currentColor;
}
.pl-highlight-colors button[data-hl-color] {
  background: var(--pl-swatch);
  color: var(--pl-ink);
}
.pl-annotation-dialog {
  width: min(32rem, calc(100% - 1rem));
  max-height: calc(100dvh - 2rem);
  padding: 1rem;
  overflow: auto;
  overscroll-behavior: contain;
}
.pl-annotation-dialog::backdrop { background: #09171d66; }
.pl-annotation-dialog h2 { margin: 0 0 .65rem; font-size: 1.25rem; }
.pl-annotation-dialog :is(textarea, input[type="search"], select) {
  max-width: 100%;
  box-sizing: border-box;
  font: inherit;
  color: inherit;
  background: var(--textbook-raised, Canvas);
  border: 1px solid var(--textbook-border, GrayText);
  border-radius: .35rem;
  padding: .4rem;
}
.pl-annotation-dialog textarea { width: 100%; margin: .55rem 0; resize: vertical; }
.pl-note-editor blockquote {
  margin: 0;
  max-height: 8rem;
  overflow: auto;
  padding-inline-start: .7rem;
  border-inline-start: 2px solid currentColor;
  white-space: pre-wrap;
}
.pl-annotation-drawer {
  inset: 0 0 0 auto;
  margin: 0;
  max-height: 100dvh;
  height: 100dvh;
}
.pl-annotation-drawer .pl-annotation-actions + .pl-annotation-actions { margin-top: .65rem; }
.pl-annotation-list { padding: 0; list-style: none; margin-bottom: 0; }
.pl-annotation-list li {
  display: grid;
  gap: .35rem;
  justify-items: start;
  padding: .65rem 0;
  border-top: 1px solid var(--textbook-border, GrayText);
}
.pl-annotation-list a { color: var(--textbook-link, LinkText); }
.pl-annotation-list p, .pl-note-card p { white-space: pre-wrap; margin: 0; }
.pl-note-card p {
  max-height: 8em;
  overflow: auto;
  margin-bottom: .4rem;
}
.pl-note-card { padding: .55rem; box-shadow: none; }
.pl-note-rail { display: grid; gap: .45rem; padding: .45rem; }
.pl-note-rail:empty, .pl-annotation-message:empty { display: none; }
.pl-source-changed { font-size: .8rem; border: 1px solid; border-radius: .3rem; padding: .1rem .35rem; }
.pl-annotation-dialog, .pl-note-card { overflow-wrap: anywhere; }
.pl-annotations-status:not(:empty) {
  position: fixed;
  z-index: 109;
  inset: auto 1rem 1rem auto;
  max-width: calc(100vw - 2rem);
  padding: .5rem .75rem;
  pointer-events: none;
}
.pl-annotation-flash { animation: pl-annotation-flash .55s ease-in-out 3 alternate; }
@keyframes pl-annotation-flash {
  from, to { outline: 2px solid transparent; }
  50% { outline: 2px solid currentColor; }
}
@container main (min-width: 60rem) {
  .pl-note-badge { display: none; }
  .pl-note-rail {
    grid-row: 2;
    position: sticky;
    top: 0;
    z-index: 1;
    max-height: 45dvh;
    overflow: auto;
    background: var(--textbook-surface, Canvas);
  }
}
@media screen {
  html[data-context-lane-visible] #toc .split-toc:not(.book) { display: none; }
  html[data-context-lane-visible] #toc .split-tocs { margin-top: .75rem; }
  html[data-context-lane-visible] #toc .split-toc.book {
    margin-top: 0;
    padding-top: 0;
    border-top: 0;
  }
  #toc .course-toc [aria-current="page"] {
    font-weight: 600;
    background: #eaf2ef;
    color: #163d35;
    border-inline-start: 2.5px solid #20554a;
  }
  html[data-textbook-dark] #toc .course-toc [aria-current="page"] {
    background: var(--textbook-raised, #293641);
    color: var(--textbook-ink, #e6edf3);
    border-inline-start-color: var(--textbook-link, #9be3cb);
  }
  .context-lane strong {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: .5rem;
  }
  .context-lane a.context-lane-top {
    padding: .15rem .45rem;
    border-inline-start: 0;
    border: 1px solid var(--textbook-border, #d9e3e0);
    border-radius: .35rem;
    font-size: .78rem;
    font-weight: 500;
    color: var(--textbook-muted, #485967);
    white-space: nowrap;
    flex: none;
  }
  .context-lane a.context-lane-top:is(:hover, :focus-visible) {
    border-color: currentColor;
    color: var(--textbook-link, #175246);
    background: var(--textbook-raised, #eff6f3);
  }
  .reader-resume {
    display: flex;
    align-items: center;
    gap: .25rem;
    width: fit-content;
    max-width: 100%;
    margin: .15rem 0 1rem;
    padding: .2rem .3rem .2rem .75rem;
    border: 1px solid var(--textbook-border, #c4d0cc);
    border-radius: 999px;
    background: var(--textbook-surface, #f5f9f8);
    color: var(--textbook-link, #1b473e);
    font: 500 .86rem/1.4 system-ui, -apple-system, BlinkMacSystemFont, sans-serif;
    box-sizing: border-box;
  }
  .reader-resume-link {
    color: inherit;
    text-decoration: none;
    padding: .2rem .25rem .2rem 0;
    overflow-wrap: anywhere;
  }
  .reader-resume-link:is(:hover, :focus-visible) { text-decoration: underline; }
  .reader-resume-dismiss {
    display: inline-grid;
    place-items: center;
    flex: none;
    width: 1.7rem;
    height: 1.7rem;
    padding: 0;
    border: 0;
    border-radius: 999px;
    background: transparent;
    color: var(--textbook-muted, #526578);
    font: 500 1.05rem/1 system-ui, sans-serif;
    cursor: pointer;
  }
  .reader-resume-dismiss:is(:hover, :focus-visible) {
    background: var(--textbook-raised, #e4f2ec);
    color: var(--textbook-ink, #163d35);
  }
  html[data-textbook-dark] .reader-resume {
    background: var(--textbook-surface, #202a32);
    border-color: var(--textbook-border, #516471);
    color: var(--textbook-link, #9be3cb);
  }
  html[data-textbook-dark] .reader-resume-dismiss { color: var(--textbook-muted, #abbac7); }
  html[data-textbook-dark] .reader-resume-dismiss:is(:hover, :focus-visible) {
    background: var(--textbook-raised, #293641);
    color: var(--textbook-ink, #e6edf3);
  }
}
@media (max-width: 700px) {
  .reader-resume { border-radius: .75rem; }
  .reader-resume-dismiss { min-width: 44px; min-height: 44px; }
}
@media (max-width: 40rem) {
  .pl-note-editor {
    inset: auto 0 0;
    max-height: 82dvh;
    margin: 0 auto;
  }
}
@media (prefers-reduced-motion: reduce) {
  .pl-annotation-flash { animation: none; outline: 2px solid currentColor; }
}
@media (forced-colors: active) {
  .pl-user-highlight { outline: 1px solid currentColor; text-decoration: underline; }
  .pl-highlight-colors button { border-color: ButtonText; }
  .reader-resume { border-color: ButtonText; }
  #toc .course-toc [aria-current="page"] { border-inline-start-color: Highlight; }
}
@media print {
  .pl-highlight-toolbar, .pl-annotation-dialog, .pl-note-badge,
  .pl-annotations-status, .pl-note-rail, .pl-annotations-launch { display: none !important; }
  .pl-user-highlight { background: var(--pl-swatch); color: #241b14; }
  :root, :root[data-textbook-dark] {
    --pl-amber: #ffedba;
    --pl-mint: #d5f1dc;
    --pl-sky: #d7e9f8;
    --pl-rose: #fbdce7;
  }
}
`;
  document.head.append(styles);
})();

// Reader controls live outside the addressable manuscript.
(() => {
  type ThemeMode = 'system' | 'light' | 'dark';

  interface CommandIndexRow {
    kind: 'section' | 'term' | 'result' | 'lean';
    href: string;
    en: string;
    ko?: string;
    number?: string;
  }

  interface IndexedCommandRow extends CommandIndexRow {
    names: string[];
    text: string;
  }

  interface RecentReadingPosition {
    edition: 'en' | 'ko';
    unit: string;
    sectionId: string;
    title?: string | null;
  }

  interface XrefEntry {
    title: string;
    number: string;
    section: string;
    summary: string;
  }

  const root = document.documentElement;
  const mainEl = document.querySelector<HTMLElement>('main');
  const editions = mainEl?.querySelector('.edition-switch');
  if (!mainEl || !editions || mainEl.querySelector('.reader-tools')) return;
  const main: HTMLElement = mainEl;
  const ko = root.lang === 'ko';
  const lang: 'en' | 'ko' = ko ? 'ko' : 'en';
  const t = (en: string, kr: string): string => (ko ? kr : en);
  const bookId = root.dataset.bookId || 'lean4-compiler-verification';
  const readerPrefix = bookId + '-reader:';
  const unit =
    main.querySelector<HTMLElement>('.study')?.dataset.slug ||
    (() => {
      const h1Id = main.querySelector<HTMLElement>('h1[id]')?.id || '';
      return /^(?:preface|part-[123])$/.test(h1Id) ? h1Id : undefined;
    })();
  const annotations = window.readerAnnotations;

  function element<K extends keyof HTMLElementTagNameMap>(
    tag: K,
    textContent = '',
    className = '',
  ): HTMLElementTagNameMap[K] {
    return Object.assign(document.createElement(tag), { textContent, className });
  }

  const button = (text: string, className = ''): HTMLButtonElement =>
    Object.assign(element('button', text, className), { type: 'button' as const });

  const tools = element('div', '', 'reader-tools');
  editions.after(tools);

  function read<T = unknown>(key: string): T | null {
    try {
      const raw = localStorage.getItem(readerPrefix + key);
      return raw === null ? null : (JSON.parse(raw) as T);
    } catch {
      return null;
    }
  }

  function save(key: string, value: unknown): boolean {
    try {
      localStorage.setItem(readerPrefix + key, JSON.stringify(value));
      return true;
    } catch {
      return false;
    }
  }

  function readThemePreference(modes: readonly ThemeMode[]): ThemeMode {
    const candidates = ['textbook-reader:theme', readerPrefix + 'theme', 'pl-reader:theme'];
    for (const storageKey of candidates) {
      try {
        const raw = localStorage.getItem(storageKey);
        if (raw !== null) {
          const parsed: unknown = JSON.parse(raw);
          if (typeof parsed === 'string' && (modes as readonly string[]).includes(parsed)) {
            const validMode = parsed as ThemeMode;
            if (storageKey !== 'textbook-reader:theme') {
              try {
                if (localStorage.getItem('textbook-reader:theme') === null) {
                  localStorage.setItem('textbook-reader:theme', JSON.stringify(validMode));
                }
              } catch {}
            }
            return validMode;
          }
        }
      } catch {}
    }
    return 'system';
  }

  function saveThemePreference(mode: ThemeMode): void {
    try {
      localStorage.setItem('textbook-reader:theme', JSON.stringify(mode));
    } catch {}
    save('theme', mode);
  }

  function themeControl(): void {
    const modes: readonly ThemeMode[] = ['system', 'light', 'dark'];
    const labels = [t('System', '시스템'), t('Light', '라이트'), t('Dark', '다크')];
    const toggle = button('', 'reader-theme');
    const dark = matchMedia('(prefers-color-scheme: dark)');
    const forced = matchMedia('(forced-colors: active)');
    let mode: ThemeMode = readThemePreference(modes);

    function apply(): void {
      const enabled =
        !forced.matches && (mode === 'dark' || (mode === 'system' && dark.matches));
      root.toggleAttribute('data-textbook-dark', enabled);
      toggle.textContent = t('Theme · ', '테마 · ') + labels[modes.indexOf(mode)];
      toggle.title =
        t('Switch to ', '다음 테마 · ') + labels[(modes.indexOf(mode) + 1) % modes.length];
    }

    toggle.onclick = () => {
      mode = modes[(modes.indexOf(mode) + 1) % modes.length];
      saveThemePreference(mode);
      apply();
    };
    dark.addEventListener('change', apply);
    forced.addEventListener('change', apply);
    window.addEventListener('storage', (event: StorageEvent) => {
      if (
        event.key === null ||
        event.key === 'textbook-reader:theme' ||
        event.key === readerPrefix + 'theme' ||
        event.key === 'pl-reader:theme'
      ) {
        mode = readThemePreference(modes);
        apply();
      }
    });
    tools.append(toggle);
    apply();
  }

  function commandPalette(): void {
    const launch = button(t('Search ⌘K', '검색 ⌘K'), 'command-launch');
    launch.setAttribute('aria-keyshortcuts', 'Control+k Meta+k');
    launch.setAttribute('aria-haspopup', 'dialog');
    tools.append(launch);
    const dialog = element('dialog', '', 'command-palette');
    const title = t('Search the book and personal notes', '교재 및 개인 메모 검색');
    dialog.setAttribute('aria-label', title);
    const input = element('input');
    input.type = 'search';
    input.placeholder = title;
    input.setAttribute('aria-label', title);
    input.setAttribute('role', 'combobox');
    input.setAttribute('aria-controls', 'command-results');
    input.setAttribute('aria-expanded', 'true');
    const close = button(t('Close', '닫기'));
    close.onclick = () => dialog.close();
    const list = element('div');
    list.id = 'command-results';
    list.setAttribute('role', 'listbox');
    const status = element('div');
    status.setAttribute('role', 'status');
    dialog.append(input, close, status, list);
    document.body.append(dialog);
    const normalize = (text: string): string =>
      text.normalize().toLowerCase().replace(/\s+/g, ' ').trim();
    const kinds: Record<CommandIndexRow['kind'], string> = {
      section: t('Section', '절'),
      term: t('Term', '용어'),
      result: t('Result', '정의·정리'),
      lean: 'Lean',
    };
    let rows: IndexedCommandRow[] | undefined;
    let current = 0;
    let previous: HTMLElement | null = null;

    function select(index: number): void {
      if (!list.children.length) return;
      current = (index + list.children.length) % list.children.length;
      const active = list.children[current] as HTMLElement;
      for (const item of list.children) {
        item.setAttribute('aria-selected', String(item === active));
      }
      input.setAttribute('aria-activedescendant', active.id);
      active.scrollIntoView({ block: 'nearest' });
    }

    function search(): void {
      const query = normalize(input.value);
      const words = query.split(' ');
      const found = (rows || []).filter((row) =>
        words.every((word) => row.text.includes(word)),
      );
      const rank = (row: IndexedCommandRow): number =>
        row.number === query || row.names.includes(query)
          ? 0
          : row.names.some((n) => n.startsWith(query))
            ? 1
            : 2;
      found.sort((a, b) => rank(a) - rank(b));
      list.replaceChildren();
      input.removeAttribute('aria-activedescendant');
      const personal = annotations?.commands(query) || [];
      const results: AnnotationCommandItem[] = [
        ...personal,
        ...found.map((row) => ({
          title: kinds[row.kind] + ' · ' + ((lang === 'ko' ? row.ko : row.en) || row.en),
          href: (ko && row.ko && row.kind !== 'lean' ? 'ko/' : '') + row.href,
        })),
      ];
      status.textContent = results.length ? '' : t('No matches', '검색 결과가 없습니다');
      for (const row of results.slice(0, 30)) {
        const item = element('a', row.title);
        item.href = row.href || '#';
        item.id = 'command-' + list.children.length;
        item.tabIndex = -1;
        item.setAttribute('role', 'option');
        item.onclick = (event: MouseEvent) => {
          dialog.close();
          if (row.open) {
            event.preventDefault();
            row.open();
          }
        };
        list.append(item);
      }
      select(0);
    }

    // Dismissing a transient control hides the focused button. Keep its
    // manuscript trigger before the layer clears its active state.
    function returnTarget(active: Element | null): HTMLElement | null {
      if (!active) return null;
      if (active.closest('.passage-actions')) {
        const passage = main.querySelector<HTMLElement>('.passage-active');
        if (passage && !passage.hasAttribute('tabindex')) passage.tabIndex = -1;
        return passage;
      }
      if (active.closest('.term-popover')) {
        return main.querySelector<HTMLElement>('.term-ref[aria-expanded=true]');
      }
      if (active.closest('.reader-note-card')) {
        return (
          active
            .closest('.reader-notes')
            ?.querySelector<HTMLElement>('.reader-note-marker') ?? null
        );
      }
      if (active.closest('.reader-pdf-menu')) {
        return tools.querySelector<HTMLElement>('.reader-pdf-toggle');
      }
      return active instanceof HTMLElement ? active : null;
    }

    async function open(): Promise<void> {
      if (document.querySelector('dialog[open]')) return;
      previous = returnTarget(document.activeElement);
      document.dispatchEvent(new Event('reader-dismiss'));
      dialog.showModal();
      input.focus();
      input.select();
      search();
      if (rows) return;
      status.textContent = t('Loading…', '불러오는 중…');
      try {
        const response = await fetch('static/command-index.json');
        const parsed = (await response.json()) as CommandIndexRow[];
        rows = parsed.map((row) => {
          const names = [row.en, row.ko]
            .filter((v): v is string => Boolean(v))
            .map(normalize);
          return { ...row, names, text: names.join(' ') };
        });
        search();
      } catch {
        status.textContent = t(
          'Index unavailable. Use the book search.',
          '색인을 불러올 수 없습니다. 기존 검색을 이용하세요.',
        );
      }
    }

    launch.onclick = () => {
      void open();
    };
    dialog.onclose = () => {
      if (dialog.open) return;
      (previous?.getClientRects().length && previous !== document.body
        ? previous
        : launch
      ).focus({ preventScroll: true });
    };
    input.oninput = search;
    document.addEventListener('reader-annotations-change', () => {
      if (dialog.open) search();
    });
    dialog.onkeydown = (event: KeyboardEvent) => {
      if (event.isComposing) return;
      if (event.key === 'Escape') dialog.close();
      else if (event.target !== input) return;
      else if (event.key === 'Enter') (list.children[current] as HTMLElement | undefined)?.click();
      else if (event.key === 'ArrowDown') select(current + 1);
      else if (event.key === 'ArrowUp') select(current - 1);
      else return;
      event.preventDefault();
    };
    document.addEventListener('keydown', (event: KeyboardEvent) => {
      const target = event.target instanceof HTMLElement ? event.target : null;
      if (
        event.defaultPrevented ||
        event.isComposing ||
        !(event.metaKey || event.ctrlKey) ||
        event.key.toLowerCase() !== 'k' ||
        target?.isContentEditable ||
        target?.closest('input,textarea,select,.workbook,.lean-lab,.monaco-editor,.cm-editor,dialog')
      ) {
        return;
      }
      event.preventDefault();
      void open();
    });
  }

  function formatResumeUnit(unitSlug: string): string {
    if (unitSlug === 'preface') return ko ? '서문' : 'Preface';
    const part = unitSlug.match(/^part-([123])$/);
    if (part) return ko ? '제' + part[1] + '부 들어가며' : 'Part ' + part[1] + ' Intro';
    const chapter = unitSlug.match(/^chapter-(\d+)$/);
    if (chapter) return ko ? Number(chapter[1]) + '장' : 'Chapter ' + Number(chapter[1]);
    return '';
  }

  function formatResumeLabel(recent: RecentReadingPosition): string {
    const unitLabel = formatResumeUnit(recent.unit);
    const sectionTitle = (typeof recent.title === 'string' ? recent.title : '')
      .replace(/\u00a0/g, ' ')
      .replace(/^§\s*/, '')
      .replace(/\s+/g, ' ')
      .trim();
    const target = sectionTitle
      ? unitLabel
        ? unitLabel + ' · ' + sectionTitle
        : sectionTitle
      : unitLabel;
    return t('Continue reading: ', '이어 읽기: ') + target + ' →';
  }

  function mountCoverResume(key: string, recent: RecentReadingPosition | null): void {
    if (
      location.hash ||
      !main.querySelector('.titlepage') ||
      recent?.edition !== lang ||
      !/^(chapter-(?:0[0-9]|10)|preface|part-[123])$/.test(recent.unit) ||
      typeof recent.sectionId !== 'string' ||
      !recent.sectionId
    ) {
      return;
    }
    const resume = element('div', '', 'reader-resume');
    const link = element('a', formatResumeLabel(recent), 'reader-resume-link');
    link.href =
      (ko ? 'ko/' : '') + recent.unit + '/index.html#' + encodeURIComponent(recent.sectionId);
    const dismiss = button('×', 'reader-resume-dismiss');
    dismiss.title = t('Close', '닫기');
    dismiss.setAttribute('aria-label', t('Dismiss continue reading', '이어 읽기 닫기'));
    dismiss.onclick = () => {
      const hadFocus = resume.contains(document.activeElement);
      resume.remove();
      try {
        localStorage.removeItem(readerPrefix + key);
      } catch {}
      if (hadFocus) tools.querySelector<HTMLButtonElement>('button')?.focus({ preventScroll: true });
    };
    resume.append(link, dismiss);
    tools.after(resume);
  }

  function revealCurrentBookEntry(): void {
    const toc = document.getElementById('toc');
    const activeEntry = toc?.querySelector<HTMLElement>('.split-toc.book [aria-current="page"]');
    if (!toc || !activeEntry || toc.clientHeight <= 0 || !activeEntry.getClientRects().length) {
      return;
    }
    const tocRect = toc.getBoundingClientRect();
    const entryRect = activeEntry.getBoundingClientRect();
    if (entryRect.top < tocRect.top + 8 || entryRect.bottom > tocRect.bottom - 8) {
      toc.scrollTop += entryRect.top - tocRect.top - (toc.clientHeight - entryRect.height) / 2;
    }
  }

  function readingPosition(): void {
    const key = 'recent:' + lang;
    mountCoverResume(key, read<RecentReadingPosition>(key));
    if (!unit) {
      revealCurrentBookEntry();
      return;
    }
    const currentUnit = unit;
    const headings = [...main.querySelectorAll<HTMLElement>('h2[id],h3[id]')].filter(
      (h) => !h.closest('.study'),
    );
    if (!headings.length) {
      revealCurrentBookEntry();
      return;
    }
    const label = t('On this page', '이 장의 절');
    const lane = element('nav', '', 'context-lane');
    lane.setAttribute('aria-label', label);
    const header = element('strong');
    header.append(element('span', label));
    const topHeading = main.querySelector<HTMLElement>('h1[id]');
    if (topHeading) {
      const topLink = element('a', t('↑ Top', '↑ 맨 위'), 'context-lane-top');
      topLink.href = new URL('#' + topHeading.id, location.href).href;
      const topLabel = t('Back to top of chapter', '장 맨 위로 이동');
      topLink.title = topLabel;
      topLink.setAttribute('aria-label', topLabel);
      header.append(topLink);
    }
    lane.append(header);
    const links = headings.map((h) => {
      const link = element('a', (h.textContent || '').replace(/🔗/g, '').trim(), h.localName);
      link.href = new URL('#' + h.id, location.href).href;
      lane.append(link);
      return link;
    });
    main.append(lane);

    function syncLaneVisibility(): void {
      const visible = lane.isConnected && getComputedStyle(lane).display !== 'none';
      root.toggleAttribute('data-context-lane-visible', visible);
    }
    syncLaneVisibility();
    if (typeof ResizeObserver === 'function') {
      const laneObserver = new ResizeObserver(syncLaneVisibility);
      laneObserver.observe(main);
      laneObserver.observe(lane);
    }
    window.addEventListener('resize', syncLaneVisibility, { passive: true });
    matchMedia('print').addEventListener('change', syncLaneVisibility);
    revealCurrentBookEntry();

    let active: HTMLAnchorElement | undefined;
    let frame = 0;
    let lastSaved: HTMLAnchorElement | undefined;
    function update(): void {
      frame = 0;
      const line = (document.querySelector('header')?.getBoundingClientRect().bottom || 0) + 32;
      let index = -1;
      headings.forEach((h, i) => {
        if (h.getClientRects().length && h.getBoundingClientRect().top <= line) index = i;
      });
      const next = links[Math.max(index, 0)];
      if (active !== next) {
        active?.removeAttribute('aria-current');
        active = next;
        active.setAttribute('aria-current', 'location');
        lane.scrollTop = active.offsetTop - lane.clientHeight / 2;
      }
      if (index >= 0 && active !== lastSaved) {
        save(key, {
          edition: lang,
          unit: currentUnit,
          sectionId: headings[index].id,
          title: active.textContent,
        });
        lastSaved = active;
      }
    }
    function schedule(): void {
      if (!frame) frame = requestAnimationFrame(update);
    }
    if ('IntersectionObserver' in window) {
      const observer = new IntersectionObserver(schedule);
      headings.forEach((h) => observer.observe(h));
    }
    window.addEventListener('scroll', schedule, { passive: true });
    window.addEventListener('resize', schedule);
    document.addEventListener('toggle', schedule, true);
    update();
  }

  function previews(): void {
    const card = element('aside', '', 'xref-preview');
    card.setAttribute('role', 'tooltip');
    card.id = 'xref-preview';
    card.hidden = true;
    document.body.append(card);
    const base = new URL('.', document.baseURI);
    let index: Promise<Record<string, XrefEntry>> | undefined;
    let active: HTMLAnchorElement | null = null;
    let timer: ReturnType<typeof setTimeout> | undefined;

    function close(): void {
      clearTimeout(timer);
      active?.removeAttribute('aria-describedby');
      active = null;
      card.hidden = true;
    }

    function position(): void {
      if (card.hidden || !active) return;
      const rect = active.getBoundingClientRect();
      card.style.left =
        Math.max(8, Math.min(rect.left, root.clientWidth - card.offsetWidth - 8)) + 'px';
      const above = rect.top - card.offsetHeight;
      card.style.top =
        Math.max(8, rect.bottom + card.offsetHeight < innerHeight ? rect.bottom : above) + 'px';
    }

    async function show(link: HTMLAnchorElement, href: string): Promise<void> {
      index ??= fetch('static/xref-index.json')
        .then((response) => response.json() as Promise<Record<string, XrefEntry>>)
        .catch(() => ({}));
      const entries = await index;
      if (active !== link || main.classList.contains('picking-passage')) return;
      let entry: XrefEntry | undefined = entries[href];
      if (!entry) {
        const [page, section] = href.split('#');
        // A section number alone does not identify a numbered result.
        const result = (link.textContent || '').match(
          /(?:Definition|Lemma|Theorem|Proposition|Corollary|Example|정의|보조정리|따름정리|정리|명제|예제?)\s+((?:A\.)?\d+(?:\.\d+)+)/i,
        );
        const matches = Object.entries(entries).filter(
          ([entryKey, row]) =>
            entryKey.startsWith(page + '#') &&
            row.section === section &&
            (!result || result[1] === row.number),
        );
        if (matches.length !== 1) return;
        entry = matches[0][1];
      }
      document.dispatchEvent(new Event('reader-dismiss'));
      active = link;
      link.setAttribute('aria-describedby', card.id);
      const head = element('strong', entry.title);
      const body = element('div', entry.summary);
      card.replaceChildren(head, body);
      window.studyMath?.render(head, entry.title);
      window.studyMath?.render(body, entry.summary);
      card.hidden = false;
      position();
    }

    function enter(event: MouseEvent | FocusEvent): void {
      const target = event.target instanceof Element ? event.target : null;
      const link = target?.closest<HTMLAnchorElement>('a[href]');
      const related = event.relatedTarget instanceof Node ? event.relatedTarget : null;
      if (
        !link ||
        event.defaultPrevented ||
        main.classList.contains('picking-passage') ||
        !link.closest('[data-passage]') ||
        !link.hash ||
        !link.href.startsWith(base.href) ||
        (related && link.contains(related))
      ) {
        return;
      }
      close();
      active = link;
      const href = link.href.slice(base.href.length).replace('/#', '/index.html#');
      timer = setTimeout(() => {
        void show(link, href);
      }, 200);
    }

    function leave(): void {
      clearTimeout(timer);
      if (card.hidden) close();
      else timer = setTimeout(close, 200);
    }

    main.addEventListener('mouseover', enter);
    main.addEventListener('focusin', enter);
    main.addEventListener('mouseout', (event: MouseEvent) => {
      const target = event.target instanceof Node ? event.target : null;
      const related = event.relatedTarget instanceof Node ? event.relatedTarget : null;
      if (active && target && active.contains(target) && (!related || !active.contains(related))) {
        leave();
      }
    });
    main.addEventListener('focusout', (event: FocusEvent) => {
      if (event.target === active) close();
    });
    card.onmouseenter = () => clearTimeout(timer);
    card.onmouseleave = leave;
    document.addEventListener('reader-dismiss', close);
    document.addEventListener('click', close);
    document.addEventListener('keydown', (event: KeyboardEvent) => {
      if (event.key !== 'Escape' || !active) return;
      if (!card.hidden) event.preventDefault();
      close();
    });
    window.addEventListener('resize', position);
    window.addEventListener('scroll', position, { passive: true });
  }

  function passageActions(): void {
    const panel = main.querySelector<HTMLElement>('.study');
    const start = button(t('Passage actions', '문단 도구'), 'passage-launch');
    tools.append(start);
    const bar = element('div', '', 'passage-actions');
    bar.hidden = true;
    bar.setAttribute('role', 'group');
    bar.setAttribute('aria-label', start.textContent || '');
    const ask = button(t('Ask / correct', '질문/정정'));
    const confused = button(t('Confused', '헷갈려요'));
    const copy = button('¶');
    copy.title = t('Copy passage link', '문단 링크 복사');
    copy.setAttribute('aria-label', copy.title);
    const hint = element('div');
    hint.setAttribute('role', 'status');
    bar.append(ask, confused, copy);

    let block: HTMLElement | undefined;
    let hoverTimer: ReturnType<typeof setTimeout> | undefined;
    let leaveTimer: ReturnType<typeof setTimeout> | undefined;
    let key = '';
    let moving = false;

    if (annotations) {
      const note = button(t('Note', '메모'), 'passage-note');
      note.onclick = () => {
        const currentBlock = block;
        hide();
        if (currentBlock) annotations.note(currentBlock);
      };
      bar.append(note);
    }
    const icons = [
      'M5 4h14a2 2 0 0 1 2 2v10a2 2 0 0 1-2 2h-9l-6 4v-4a2 2 0 0 1-1-2V6a2 2 0 0 1 2-2 M8 9h8 M8 13h5',
      'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0 M9 9a3 3 0 1 1 5 2.2c-1 .8-2 1-2 2.8 M12 17v.2',
      'M10 14l4-4 M8 12l-2 2a4 4 0 0 0 6 6l3-3 M16 12l2-2a4 4 0 0 0-6-6L9 7',
      'M4 5h8 M4 5v15h15v-8 M9 15l1-4 8-8 3 3-8 8z M16 5l3 3',
    ];
    Array.from(bar.children).forEach((child, index) => {
      const control = child as HTMLElement;
      const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
      const path = document.createElementNS('http://www.w3.org/2000/svg', 'path');
      path.setAttribute('d', icons[index]);
      svg.setAttribute('viewBox', '0 0 24 24');
      svg.setAttribute('aria-hidden', 'true');
      svg.append(path);
      control.title ||= control.textContent || '';
      control.setAttribute('aria-label', control.title);
      control.prepend(svg);
    });
    bar.append(hint);
    document.body.append(bar);
    const wrapperEl = main.querySelector<HTMLElement>('.content-wrapper');
    if (!wrapperEl) return;
    const wrapper: HTMLElement = wrapperEl;

    function cancelLeave(): void {
      clearTimeout(leaveTimer);
      leaveTimer = undefined;
    }
    function closeBar(): void {
      cancelLeave();
      bar.hidden = true;
      block?.classList.remove('passage-active');
    }
    function hide(): void {
      clearTimeout(hoverTimer);
      closeBar();
    }
    function position(): void {
      if (bar.hidden || !block) return;
      const rect = block.getBoundingClientRect();
      if (rect.bottom < 0 || rect.top > innerHeight) {
        hide();
        return;
      }
      const style = getComputedStyle(wrapper);
      const gutter = !!style.getPropertyValue('--passage-gutter');
      bar.classList.toggle('in-gutter', gutter);
      // Keep controls outside the passage so quotes and selection offsets never include them.
      const anchorEl = block.closest<HTMLElement>('.table-scroll') || block;
      const focused = bar.querySelector<HTMLElement>(':focus');
      moving = true;
      if (gutter) {
        if (bar.parentElement !== document.body) document.body.append(bar);
        const right = wrapper.getBoundingClientRect().right;
        bar.style.left = right - (parseFloat(style.paddingRight) + bar.offsetWidth) / 2 + 'px';
        bar.style.top =
          Math.max(54, Math.min(rect.top, innerHeight - bar.offsetHeight - 6)) + 'px';
      } else if (anchorEl.nextElementSibling !== bar) {
        anchorEl.after(bar);
      }
      moving = false;
      if (focused && document.activeElement !== focused) focused.focus({ preventScroll: true });
    }
    new ResizeObserver(position).observe(wrapper);

    function show(target: HTMLElement | undefined): void {
      const sel = getSelection();
      if (
        !target ||
        main.classList.contains('picking-passage') ||
        (sel && !sel.isCollapsed) ||
        document.querySelector(
          'dialog[open],.study-selection:not([hidden]),.reader-note-card:not([hidden]),.term-popover:not([hidden]),.xref-preview:not([hidden]),.reader-pdf-menu:not([hidden])',
        )
      ) {
        return;
      }
      cancelLeave();
      block?.classList.remove('passage-active');
      block = target;
      block.classList.add('passage-active');
      key = 'confused:' + lang + ':' + block.id;
      confused.setAttribute('aria-pressed', String(!!read(key)));
      hint.textContent = '';
      bar.hidden = false;
      position();
    }

    function later(): void {
      // Closing this bar must not cancel the next passage's pending hover.
      if (leaveTimer === undefined && !bar.matches(':focus-within')) {
        leaveTimer = setTimeout(closeBar, 250);
      }
    }

    function trackPointer(event: PointerEvent, target: EventTarget | null): void {
      if (bar.hidden || !block || event.pointerType === 'touch') return;
      const node = target instanceof Node ? target : null;
      if ((node && block.contains(node)) || (node && bar.contains(node))) {
        cancelLeave();
        return;
      }
      if (
        bar.classList.contains('in-gutter') &&
        target instanceof Element &&
        !target.closest('[data-passage], .context-lane')
      ) {
        const passageRect = block.getBoundingClientRect();
        const toolbarRect = bar.getBoundingClientRect();
        const padding = 10;
        const { clientX: x, clientY: y } = event;
        // Keep hover across the gap while leaving the underlying page clickable.
        if (
          x >= Math.min(passageRect.left, toolbarRect.left) - padding &&
          x <= Math.max(passageRect.right, toolbarRect.right) + padding &&
          y >= Math.min(passageRect.top, toolbarRect.top) - padding &&
          y <= Math.max(passageRect.bottom, toolbarRect.bottom) + padding
        ) {
          cancelLeave();
          return;
        }
      }
      later();
    }

    main.addEventListener('pointerover', (event: PointerEvent) => {
      const evTarget = event.target instanceof Element ? event.target : null;
      const target = evTarget?.closest<HTMLElement>('[data-passage]');
      const related = event.relatedTarget instanceof Node ? event.relatedTarget : null;
      if (
        !target ||
        bar.matches(':focus-within') ||
        event.pointerType === 'touch' ||
        (related && target.contains(related))
      ) {
        return;
      }
      if (target === block && !bar.hidden) {
        cancelLeave();
        return;
      }
      clearTimeout(hoverTimer);
      hoverTimer = setTimeout(() => show(target), 300);
    });
    main.addEventListener('pointerout', (event: PointerEvent) => {
      const evTarget = event.target instanceof Element ? event.target : null;
      const target = evTarget?.closest<HTMLElement>('[data-passage]');
      const related = event.relatedTarget instanceof Node ? event.relatedTarget : null;
      if (!target || (related && target.contains(related))) return;
      clearTimeout(hoverTimer);
      trackPointer(event, event.relatedTarget);
    });
    document.addEventListener(
      'pointermove',
      (event: PointerEvent) => {
        if (bar.classList.contains('in-gutter')) trackPointer(event, event.target);
      },
      { passive: true },
    );
    document.addEventListener('pointerout', (event: PointerEvent) => {
      if (!event.relatedTarget) trackPointer(event, null);
    });
    main.addEventListener('focusin', (event: FocusEvent) => {
      const evTarget = event.target instanceof Element ? event.target : null;
      if (evTarget && bar.contains(evTarget)) return;
      const target = evTarget?.closest<HTMLElement>('[data-passage]');
      if (target && !evTarget?.closest('a,button,.term-ref')) show(target);
      else hide();
    });
    main.addEventListener('focusout', (event: FocusEvent) => {
      const related = event.relatedTarget instanceof Node ? event.relatedTarget : null;
      if (event.target === block && (!related || !bar.contains(related))) hide();
    });
    bar.onpointerenter = cancelLeave;
    bar.onpointerleave = (event: PointerEvent) => trackPointer(event, event.relatedTarget);
    bar.addEventListener('focusin', cancelLeave);
    bar.addEventListener('focusout', (event: FocusEvent) => {
      const related = event.relatedTarget instanceof Node ? event.relatedTarget : null;
      if (!moving && (!related || !bar.contains(related))) hide();
    });
    start.onclick = () => {
      const first = [...main.querySelectorAll<HTMLElement>('[data-passage]')].find(
        (p) => p.getClientRects().length && p.getBoundingClientRect().bottom > 56,
      );
      first?.scrollIntoView({ block: 'nearest' });
      show(first);
      ask.focus({ preventScroll: true });
    };
    bar.onkeydown = (event: KeyboardEvent) => {
      if (!['ArrowUp', 'ArrowDown'].includes(event.key) || !block) return;
      event.preventDefault();
      const visibleBlocks = [...main.querySelectorAll<HTMLElement>('[data-passage]')].filter(
        (p) => p.getClientRects().length,
      );
      const next =
        visibleBlocks[visibleBlocks.indexOf(block) + (event.key === 'ArrowDown' ? 1 : -1)];
      if (!next) return;
      next.scrollIntoView({ block: 'center' });
      show(next);
    };
    document.addEventListener('keydown', (event: KeyboardEvent) => {
      if (!event.defaultPrevented && event.key === 'Escape' && !bar.hidden) {
        event.preventDefault();
        if (bar.contains(document.activeElement) && block) {
          block.tabIndex = -1;
          block.focus({ preventScroll: true });
        }
        hide();
      }
    });
    for (const [control, action] of [
      [ask, 'ask'],
      [copy, 'copy'],
    ] as const) {
      control.onclick = () => {
        const currentBlock = block;
        hide();
        if (panel && currentBlock) {
          panel.dispatchEvent(
            new CustomEvent('passage-action', { detail: { block: currentBlock, action } }),
          );
        }
      };
    }
    confused.onclick = () => {
      if (!block) return;
      const on = confused.getAttribute('aria-pressed') !== 'true';
      if (!save(key, on)) {
        hint.textContent = t('Device storage unavailable', '기기에 저장할 수 없습니다');
      } else {
        confused.setAttribute('aria-pressed', String(on));
        const term =
          block.querySelector<HTMLElement>('.term-ref') ||
          block.closest('section')?.querySelector<HTMLElement>('.term-ref');
        hint.textContent = on ? t('Ask a question with 💬', '💬 질문 남기기') : '';
        if (on && term?.dataset.termId) {
          const review = element(
            'a',
            t('Review · ', '복습 · ') + (term.textContent || ''),
          );
          review.href =
            (ko ? 'ko/' : '') + 'glossary/index.html#term-' + term.dataset.termId;
          hint.replaceChildren(review);
        }
      }
      hint.title = hint.textContent || '';
      position();
    };
    document.addEventListener('selectionchange', () => {
      const sel = getSelection();
      if (sel && !sel.isCollapsed) hide();
    });
    document.addEventListener('reader-dismiss', hide);
    window.addEventListener('scroll', position, { passive: true });
    window.addEventListener('resize', position);
  }

  function pdfControl(): void {
    const pdfBase = root.dataset.pdfBase || '';
    if (!pdfBase) return;

    const base = pdfBase.replace(/\/+$/, '');
    const volumes: ReadonlyArray<readonly [file: string, label: string]> = [
      [`cv-book-${lang}.pdf`, t('Full book (PDF)', '전체 교재 (PDF)')],
      [
        `cv-part1-${lang}.pdf`,
        t('Part 1 · Meaning of Expressions & Optimizer', '제1부 · 식의 의미와 검증된 최적화기'),
      ],
      [
        `cv-part2-${lang}.pdf`,
        t('Part 2 · Stack Machine & Code Generation', '제2부 · 스택 기계와 코드 생성'),
      ],
      [
        `cv-part3-${lang}.pdf`,
        t('Part 3 · Shape Safety & Simulation Chain', '제3부 · 모양 안전성과 시뮬레이션 사슬'),
      ],
    ];

    const wrap = element('div', '', 'reader-pdf');
    const toggleLabel = t('Download textbook PDFs', '교재 PDF 다운로드');
    const toggle = button('PDF ▾', 'reader-pdf-toggle');
    toggle.title = toggleLabel;
    toggle.setAttribute('aria-label', toggleLabel);
    toggle.setAttribute('aria-haspopup', 'true');
    toggle.setAttribute('aria-expanded', 'false');

    const menu = element('div', '', 'reader-pdf-menu');
    menu.hidden = true;
    menu.setAttribute('role', 'group');
    menu.setAttribute('aria-label', toggleLabel);

    const items = volumes.map(([filename, text]) => {
      const link = element('a', text, 'reader-pdf-link');
      link.href = `${base}/${filename}`;
      link.target = '_blank';
      link.rel = 'noopener noreferrer';
      link.onclick = () => closeMenu(false);
      menu.append(link);
      return link;
    });

    function positionMenu(): void {
      if (menu.hidden) return;
      const rect = toggle.getBoundingClientRect();
      const left = Math.max(
        8,
        Math.min(rect.left, root.clientWidth - menu.offsetWidth - 8),
      );
      const below = rect.bottom + 6;
      const above = rect.top - menu.offsetHeight - 6;
      const top =
        below + menu.offsetHeight <= innerHeight - 8 || above < 8 ? below : above;
      menu.style.left = left + 'px';
      menu.style.top = Math.max(8, top) + 'px';
    }

    function closeMenu(restoreFocus = false): void {
      if (menu.hidden) return;
      menu.hidden = true;
      toggle.setAttribute('aria-expanded', 'false');
      if (restoreFocus) toggle.focus({ preventScroll: true });
    }

    function openMenu(focusFirst = false): void {
      document.dispatchEvent(new Event('reader-dismiss'));
      menu.hidden = false;
      toggle.setAttribute('aria-expanded', 'true');
      positionMenu();
      if (focusFirst) items[0]?.focus({ preventScroll: true });
    }

    toggle.onclick = () => {
      if (menu.hidden) openMenu(false);
      else closeMenu(true);
    };
    toggle.onkeydown = (event: KeyboardEvent) => {
      if (event.key === 'ArrowDown') {
        event.preventDefault();
        openMenu(true);
      }
    };
    menu.onkeydown = (event: KeyboardEvent) => {
      const idx = items.indexOf(document.activeElement as HTMLAnchorElement);
      if (event.key === 'ArrowDown') {
        event.preventDefault();
        items[(idx + 1 + items.length) % items.length]?.focus({ preventScroll: true });
      } else if (event.key === 'ArrowUp') {
        event.preventDefault();
        items[(idx - 1 + items.length) % items.length]?.focus({ preventScroll: true });
      }
    };
    document.addEventListener('reader-dismiss', () => closeMenu(false));
    document.addEventListener('click', (event: MouseEvent) => {
      const target = event.target instanceof Node ? event.target : null;
      if (!menu.hidden && target && !wrap.contains(target)) closeMenu(false);
    });
    document.addEventListener('keydown', (event: KeyboardEvent) => {
      if (event.key === 'Escape' && !menu.hidden && !event.defaultPrevented) {
        event.preventDefault();
        closeMenu(true);
      }
    });
    window.addEventListener('resize', positionMenu, { passive: true });
    window.addEventListener('scroll', positionMenu, { passive: true });

    wrap.append(toggle, menu);
    tools.append(wrap);
  }

  commandPalette();
  themeControl();
  readingPosition();
  annotations?.mount(tools, main.querySelector<HTMLElement>('.context-lane'));
  if (unit) {
    previews();
    passageActions();
    pdfControl();
    const print = button(t('Print', '인쇄'));
    print.onclick = () => window.print();
    const label = element('label');
    const expand = element('input', '', 'print-expand');
    expand.type = 'checkbox';
    label.append(expand, t('Include solutions & sources', '해답·출처 포함'));
    tools.append(print, label);
  } else {
    pdfControl();
  }
})();
