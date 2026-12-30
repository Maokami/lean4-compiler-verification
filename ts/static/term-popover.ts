// Leave the semantic text alone until its definitions are available.
(() => {
  interface GlossaryTermEntry {
    en: string;
    ko: string;
    symbol?: string | null;
    meaning_en: string;
    meaning_ko?: string | null;
    first_href: string;
    glossary_href: string;
    glossary_href_ko?: string | null;
  }

  interface GlossaryIndex {
    terms: Record<string, GlossaryTermEntry | undefined>;
  }

  const refs = document.querySelectorAll<HTMLElement>('main .term-ref');
  if (!refs.length) return;
  const sheet = matchMedia('(max-width: 768px)');
  const ko = document.documentElement.lang === 'ko';
  const dialog = document.createElement('div');
  dialog.id = dialog.className = 'term-popover';
  dialog.hidden = true;
  dialog.setAttribute('role', 'dialog');
  dialog.setAttribute('aria-labelledby', 'term-popover-title');
  const title = document.createElement('strong');
  title.id = 'term-popover-title';
  const closeButton = document.createElement('button');
  closeButton.type = 'button';
  closeButton.setAttribute('aria-label', ko ? '닫기' : 'Close');
  closeButton.textContent = '×';
  const definition = document.createElement('div');
  const first = document.createElement('a');
  first.textContent = ko ? '첫 등장' : 'First use';
  const glossary = document.createElement('a');
  glossary.textContent = ko ? '용어집에서 보기' : 'Glossary';
  dialog.append(closeButton, title, definition, first, glossary);

  let active: HTMLElement | null = null;
  let pinned = false;
  let timer: ReturnType<typeof setTimeout> | undefined;

  function position(): void {
    if (!active || sheet.matches) return;
    const anchor = active.getBoundingClientRect();
    const { width, height } = dialog.getBoundingClientRect();
    const right = document.documentElement.clientWidth - width - 12;
    const bottom = document.documentElement.clientHeight - height - 12;
    const top = anchor.bottom <= bottom ? anchor.bottom : anchor.top - height;
    dialog.style.setProperty('--term-left', Math.max(12, Math.min(anchor.left, right)) + 'px');
    dialog.style.setProperty('--term-top', Math.max(12, Math.min(top, bottom)) + 'px');
  }

  function close(restore = false): void {
    clearTimeout(timer);
    if (!active) return;
    const ref = active;
    active = null;
    pinned = false;
    dialog.hidden = true;
    ref.setAttribute('aria-expanded', 'false');
    if (restore) ref.focus({ preventScroll: true });
  }

  document.addEventListener('reader-dismiss', () => close());

  function open(ref: HTMLElement, entry: GlossaryTermEntry, pin: boolean): void {
    if (ref.closest('.picking-passage')) return;
    document.dispatchEvent(new Event('reader-dismiss'));
    active = ref;
    pinned = pin;
    title.textContent = ko ? entry.ko + ' (' + entry.en + ')' : entry.en + ' (' + entry.ko + ')';
    if (entry.symbol && window.studyMath) {
      const symbol = document.createElement('span');
      window.studyMath.typeset(symbol, entry.symbol);
      title.append(' ', symbol);
    }
    const meaning = (ko && entry.meaning_ko) || entry.meaning_en;
    // Card glosses already came from HTML. In Verso source, unescape prose
    // punctuation without changing literal code or TeX commands.
    const text =
      (ko && ref.dataset.gloss) ||
      meaning
        .replace(
          /\$`([^`]+)`|`([^`]+)`|\\([_{}[\]])/g,
          (_: string, tex?: string, code?: string, literal?: string) =>
            tex ? '$' + tex + '$' : (code ?? literal ?? ''),
        )
        .replace(/\[([^\]]+)\]\([^)]+\)/g, '$1');
    if (window.studyMath) window.studyMath.render(definition, text);
    else definition.textContent = text;
    first.href = (ko ? 'ko/' : '') + entry.first_href;
    glossary.href = (ko && entry.glossary_href_ko) || entry.glossary_href;
    ref.setAttribute('aria-expanded', 'true');
    dialog.hidden = false;
    position();
    if (pin) closeButton.focus({ preventScroll: true });
  }

  function leave(): void {
    clearTimeout(timer);
    if (!pinned) timer = setTimeout(() => close(), 250);
  }

  function enhance({ terms }: GlossaryIndex): void {
    document.body.append(dialog);
    for (const ref of refs) {
      const termId = ref.dataset.termId;
      const entry = termId ? terms[termId] : undefined;
      if (!entry) continue;
      ref.tabIndex = 0;
      ref.setAttribute('role', 'button');
      ref.setAttribute('aria-haspopup', 'dialog');
      ref.setAttribute('aria-controls', dialog.id);
      ref.setAttribute('aria-expanded', 'false');
      ref.addEventListener('click', (event: MouseEvent) => {
        // A passage pick can consume the click before the hover preview fires.
        clearTimeout(timer);
        if (event.defaultPrevented) return;
        if (active === ref && pinned) close(true);
        else open(ref, entry, true);
      });
      ref.addEventListener('keydown', (event: KeyboardEvent) => {
        if (event.defaultPrevented) return;
        if (event.key === 'Enter' || event.key === ' ') {
          event.preventDefault();
          ref.click();
        }
      });
      ref.addEventListener('mouseenter', () => {
        clearTimeout(timer);
        if (!sheet.matches && !pinned) timer = setTimeout(() => open(ref, entry, false), 250);
      });
      ref.addEventListener('mouseleave', leave);
    }
    dialog.addEventListener('mouseenter', () => clearTimeout(timer));
    dialog.addEventListener('mouseleave', leave);
    closeButton.addEventListener('click', () => close(true));
    document.addEventListener('keydown', (event: KeyboardEvent) => {
      if (event.key === 'Escape' && active && !event.defaultPrevented) {
        event.preventDefault();
        close(true);
      }
    });
    document.addEventListener('click', (event: MouseEvent) => {
      const target = event.target instanceof Element ? event.target : null;
      if (!target) return;
      if (!dialog.contains(target) && !target.closest('.term-ref')) {
        // focusin already dismissed us if focus moved to another control.
        // Preserve that destination even on platforms that don't focus on click.
        const control = target.closest(
          'a[href], button, input, select, textarea, summary, [tabindex], [contenteditable="true"]',
        );
        close(!control);
      }
    });
    document.addEventListener('focusin', (event: FocusEvent) => {
      const target = event.target instanceof Node ? event.target : null;
      if (active && target && !dialog.contains(target) && !active.contains(target)) close();
    });
    window.addEventListener('resize', position);
    window.addEventListener('scroll', position, true);
  }

  fetch('static/glossary-index.json')
    .then((response: Response) => response.json() as Promise<GlossaryIndex>)
    .then(enhance)
    .catch((error: unknown) => console.warn('Glossary unavailable', error));
})();
