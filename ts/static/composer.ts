(() => {
  type ComposeMode = 'question' | 'correction';
  type DestinationMode = 'copy' | 'issue';

  interface ComposeSelection {
    id?: string;
    passage?: string;
    quote?: string;
  }

  interface SubmissionAttempt {
    id: string;
    book: string;
    mode: ComposeMode;
    edition: 'en' | 'ko';
    chapter: string;
    revision: string;
    anchor: string;
    quote: string;
    title: string;
    text: string;
    consent: true;
    credit?: string;
  }

  interface ComposerDraft {
    subject?: string;
    text?: string;
    credit?: string;
    section?: string;
    quote?: string;
    passage?: string;
    attempt?: SubmissionAttempt;
    savedAt?: number;
  }

  interface IntakeReply {
    status?: string;
    number?: number;
    url?: string;
    reason?: string;
  }

  const panel = document.querySelector<HTMLElement>('.study');
  if (!panel) return;
  const studyPanel: HTMLElement = panel;

  // Reveal interactive compose buttons and remove the no-JS fallback paragraph.
  studyPanel.querySelector<HTMLElement>('.feedback-script-off')?.remove();
  const actionsBar = studyPanel.querySelector<HTMLElement>('.study-actions');
  if (actionsBar) actionsBar.hidden = false;

  const isKo = document.documentElement.lang === 'ko';
  const editionPrefix = isKo ? 'ko/' : '';
  const editionCode: 'en' | 'ko' = isKo ? 'ko' : 'en';
  const t = (en: string, ko: string): string => (isKo ? ko : en);
  const bookId = document.documentElement.dataset.bookId || 'lean4-compiler-verification';
  const chapter = studyPanel.dataset.chapter || studyPanel.dataset.session || '';
  const revision = studyPanel.dataset.revision || '';
  const siteUrl = (studyPanel.dataset.siteUrl || 'https://maokami.github.io/' + bookId + '/').replace(/\/?$/, '/');
  const destination: DestinationMode = studyPanel.dataset.destination === 'issue' ? 'issue' : 'copy';
  const issueUrlRaw = studyPanel.dataset.issueUrl || '';
  const intakeEndpoint = studyPanel.dataset.intakeEndpoint || '';
  const intakeSitekey = studyPanel.dataset.intakeSitekey || '';
  const chapterSlug = studyPanel.dataset.slug || 'chapter-' + chapter;
  const chapterTag = studyPanel.dataset.tag || 'Chapter ' + chapter;
  const intake = Boolean(intakeEndpoint && intakeSitekey);

  const mainEl = studyPanel.closest('main');
  if (!mainEl) return;
  const sections = [...mainEl.querySelectorAll<HTMLElement>('h1[id], h2[id], h3[id]')].filter(
    (h: HTMLElement) => !studyPanel.contains(h),
  );
  const nameOf = (h: HTMLElement): string =>
    (h.textContent || '').replace(/🔗/g, '').trim().replace(/^\d+(?:\.\d+)*\.\s*/, '');

  function readThemeMode(): 'light' | 'dark' | 'auto' {
    const bookThemeKey = bookId + '-reader:theme';
    for (const key of ['textbook-reader:theme', bookThemeKey, 'pl-reader:theme']) {
      try {
        const raw = localStorage.getItem(key);
        if (raw !== null) {
          const parsed: unknown = JSON.parse(raw);
          if (parsed === 'light' || parsed === 'dark') return parsed;
          if (parsed === 'system') return 'auto';
        }
      } catch {}
    }
    return document.documentElement.hasAttribute('data-textbook-dark') ? 'dark' : 'auto';
  }

  const noticeHtml = intake
    ? `<p>${t(
        'Submitting registers your message with the textbook maintainers. Leave out personal information.',
        '제출하면 교재 관리자에게 접수됩니다. 개인정보는 넣지 마세요.',
      )}</p>`
    : destination === 'issue'
      ? `<p class="handoff">${t(
          'Write in English or Korean. Sign in to GitHub to review and post the issue.',
          '영어 또는 한국어로 작성한 뒤 GitHub에서 내용을 확인하고 등록합니다.',
        )}</p>`
      : `<p class="handoff">${t(
          'The draft stays on this device until you copy and share it.',
          '초안은 이 기기에만 남습니다. 복사해서 보관하거나 전달하세요.',
        )}</p>`;

  const dialog = document.createElement('dialog');
  dialog.className = 'reader-composer feedback-composer';
  dialog.lang = document.documentElement.lang;
  dialog.setAttribute('aria-labelledby', 'composer-title');
  dialog.innerHTML = `<form>
    <div class="composer-fields">
    <div class="composer-heading"><div><small></small><h2 id="composer-title"></h2></div><button type="button" class="dismiss" aria-label="${t('Close editor', '작성 창 닫기')}">×</button></div>
    <label>${t('Link to', '연결 위치')}<select name="section"></select></label>
    <blockquote hidden></blockquote>
    <label>${t('Title (one line, up to 120 characters)', '제목 (한 줄, 120자 이내)')}<input name="subject" required></label>
    <label><span class="prompt"></span><textarea name="message" rows="5" required></textarea></label>
    <label>${t('Name to credit in the book (optional)', '책에 표시할 이름 (선택)')}<input name="credit" maxlength="40" autocomplete="off" placeholder="${t('Leave blank for Anonymous reader', '비워 두면 익명 독자로 표시')}"></label>
    <p class="credit-notice">${t('The name you enter will be published in the book if adopted. Leave blank to appear as “Anonymous reader”. Links and @mentions are not allowed.', '채택 시 입력한 이름이 책에 공개됩니다. 비워 두면 ‘익명 독자’로 표시됩니다. 링크와 @멘션은 넣을 수 없습니다.')}</p>
    <details class="math-help"><summary>${t('Insert a formula', '수식 넣기')}</summary>
      <div class="quote-choices"><span>${t('From this passage', '이 문단의 수식')}</span><div></div></div>
      <span>${t('Compiler verification notation', '컴파일러 검증 표기')}</span><div class="math-examples"></div>
      <p>${t('Choose a formula and edit its letters, or type LaTeX between <code>$</code> signs. Use <code>$$</code> on separate lines for display math.', '수식을 골라 수정하거나 <code>$</code> 사이에 LaTeX를 입력하세요. 여러 줄 수식은 앞뒤 줄에 <code>$$</code>를 씁니다.')}</p>
    </details>
    <div class="math-preview" hidden><small>${t('Math preview', '수식 미리보기')}</small><div></div></div>
    <details class="draft-preview"><summary>${t('Formatted draft preview', '초안 원문 미리보기')}</summary><textarea name="draft" rows="6" readonly aria-label="${t('Formatted draft', '완성된 초안')}"></textarea></details>
    ${noticeHtml}
    <label class="public-consent" ${intake ? '' : 'hidden'}><input type="checkbox" name="consent"> ${t('Submit this text and its passage link to the textbook maintainers under the repository’s contribution terms. Leave out personal information.', '작성한 내용과 문단 링크를 저장소 기여 조건에 따라 교재 관리자에게 제출합니다. 개인정보는 넣지 마세요.')}</label>
    <div class="intake-challenge" ${intake ? '' : 'hidden'}></div>
    <p class="long-draft" hidden>${t('This draft and its quote are too long for the GitHub link. Copy them and paste into the GitHub form.', '초안과 인용이 GitHub 링크에 담기에는 깁니다. 복사한 뒤 GitHub 입력란에 붙여 넣으세요.')} <button type="button" class="copy">${t('Copy draft', '초안 복사')}</button></p>
    <p class="contribution-terms">${t("By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback panel), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.", '기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.')}</p>
    </div>
    <footer>
      <div class="composer-feedback">
        <p class="intake-status status" role="status"></p>
        <p class="composer-hint" role="status"></p>
        <div class="composer-progress" role="progressbar" aria-labelledby="composer-progress-text" hidden></div>
        <p id="composer-progress-text" role="status"></p>
        <p class="composer-busy-close" role="alert" hidden>${t('Your feedback is being submitted. Please wait.', '현재 의견을 등록하는 중입니다. 잠시만 기다려 주세요.')}</p>
      </div>
      <div class="composer-close-guard" hidden>
        <strong></strong>
        <div class="composer-actions">
          <button type="button" class="primary continue-draft">${t('Keep writing', '계속 작성하기')}</button>
          <button type="button" class="save-draft">${t('Save draft and close', '임시 저장하고 닫기')}</button>
          <button type="button" class="discard-draft">${t('Discard and close', '내용 지우고 닫기')}</button>
        </div>
      </div>
      <div class="composer-actions composer-submit">
        <button type="button" class="cancel">${t('Close', '닫기')}</button>
        <button type="submit" class="primary"></button>
      </div>
    </footer>
    <section class="composer-receipt" hidden>
      <h2 id="composer-receipt-title" tabindex="-1"></h2>
      <p class="composer-receipt-status status" role="status"></p>
      <p class="composer-receipt-link-wrap" hidden><a target="_blank" rel="noopener noreferrer">${t('View on GitHub ↗', 'GitHub Issue에서 보기 ↗')}</a></p>
      <p class="composer-receipt-location"></p>
      <div class="composer-actions">
        <button type="button" class="new-question">${t('Write another question', '다른 질문 작성')}</button>
        <button type="button" class="primary acknowledge-receipt">${t('Done', '확인하고 닫기')}</button>
      </div>
    </section>
  </form>`;
  document.body.append(dialog);

  const form = dialog.querySelector('form')!;
  const subject = form.elements.namedItem('subject') as HTMLInputElement;
  const select = form.elements.namedItem('section') as HTMLSelectElement;
  const message = form.elements.namedItem('message') as HTMLTextAreaElement;
  const credit = form.elements.namedItem('credit') as HTMLInputElement;
  const consent = form.elements.namedItem('consent') as HTMLInputElement;
  const draftField = form.elements.namedItem('draft') as HTMLTextAreaElement;
  const CREDIT_LINK =
    /:\/\/|\bwww\.|\b(?:mailto|javascript|data):|\b[a-z0-9](?:[a-z0-9-]*[a-z0-9])?\.(?:com|org|net|io|dev|kr|edu|gov|co|me|ai|app|gg|xyz|info|biz|tv|cc|uk|jp|de|fr|cn|page|site|link|ly|to|sh|ac|or|re|go|ne)\b/i;
  const CREDIT_AUTOLINK = /(?:^|[\s(\[{'".,:;!?/])#\d+\b/;
  const submit = form.querySelector<HTMLButtonElement>('[type=submit]')!;
  const fields = form.querySelector<HTMLElement>('.composer-fields')!;
  const footer = form.querySelector<HTMLElement>('footer')!;
  const hint = footer.querySelector<HTMLElement>('.composer-hint')!;
  const progress = footer.querySelector<HTMLElement>('.composer-progress')!;
  const progressText = footer.querySelector<HTMLElement>('#composer-progress-text')!;
  const busyClose = footer.querySelector<HTMLElement>('.composer-busy-close')!;
  const guard = footer.querySelector<HTMLElement>('.composer-close-guard')!;
  const submitActions = footer.querySelector<HTMLElement>('.composer-submit')!;
  const receipt = form.querySelector<HTMLElement>('.composer-receipt')!;
  const receiptTitle = receipt.querySelector<HTMLHeadingElement>('h2')!;
  const receiptStatus = receipt.querySelector<HTMLElement>('.composer-receipt-status')!;
  const receiptLinkWrap = receipt.querySelector<HTMLElement>('.composer-receipt-link-wrap')!;
  const draftList = document.createElement('div');
  draftList.className = 'reader-draft-resume';
  actionsBar?.after(draftList);
  if (!draftList.parentNode) studyPanel.append(draftList);
  const status = dialog.querySelector<HTMLElement>('.intake-status')!;
  const quoteBox = dialog.querySelector<HTMLElement>('blockquote')!;
  const help = dialog.querySelector<HTMLDetailsElement>('.math-help')!;
  const choices = help.querySelector<HTMLElement>('.quote-choices')!;
  const preview = dialog.querySelector<HTMLElement>('.math-preview')!;
  const longDraft = dialog.querySelector<HTMLElement>('.long-draft')!;
  const copyBtn = dialog.querySelector<HTMLButtonElement>('.copy')!;

  function formulaButton(tex: string, label: string): HTMLButtonElement {
    const button = document.createElement('button');
    button.type = 'button';
    button.setAttribute('aria-label', 'Insert ' + label);
    button.title = label;
    studyMath.typeset(button, tex);
    button.onclick = () => {
      message.setRangeText('$' + tex + '$', message.selectionStart, message.selectionEnd, 'end');
      message.focus();
      saveEdits();
    };
    return button;
  }

  for (const [label, tex] of [
    ['big-step evaluation', String.raw`\rho \vdash e \Downarrow R`],
    ['semantic equivalence', String.raw`u \approx v`],
    ['sequential stack run', String.raw`\mathrm{run}\;\rho\;(p \mathbin{+\!\!+} q)\;s`],
    ['shape judgment', String.raw`\Gamma \vdash e : s`],
    ['small-step machine state', String.raw`\langle k,\, m :: s \rangle`],
  ] as const) {
    help.querySelector('.math-examples')!.append(formulaButton(tex, label));
  }

  for (const [index, h] of sections.entries()) {
    select.add(new Option(index === 0 ? t('This whole chapter', '이 장 전체') : nameOf(h), h.id));
  }
  const passageOption = new Option(t('Linked passage', '문단 연결'));
  passageOption.hidden = true;
  select.add(passageOption);

  const publicChapter = new URL(siteUrl + editionPrefix + chapterSlug + '/index.html');
  let copiedBody: string | undefined;
  let mode: ComposeMode = 'question';
  let quoted = '';
  let passage: string | undefined;
  let focusOrigin: HTMLElement | null = null;
  let draftScope = 'chapter';
  let currentSelection: ComposeSelection | undefined;
  let attempt: SubmissionAttempt | undefined;
  let busy = false;
  let done = false;
  let widget: string | undefined;
  let challengeToken = '';
  let challengeLoader: Promise<unknown> | undefined;
  let challengeFailed = false;

  function trimBlankEdges(raw: string): string {
    return raw.replace(/^(?:[ \t]*\r?\n)+/, '').replace(/(?:\r?\n[ \t]*)+$/, '');
  }

  function formatDraftBody(): string {
    const anchor = passage || select.value || sections[0]?.id || `ch${chapter}`;
    const sectionURL = new URL(publicChapter.href);
    sectionURL.hash = anchor;
    const chapterHeading = sections[0] ? nameOf(sections[0]) : chapterTag;
    const locationLine = `Chapter ${chapter} · ${chapterHeading} (${editionCode})`;
    const bodyHeading = mode === 'question' ? '## 질문' : '## 수정 제안과 근거';
    const messageBody = trimBlankEdges(message.value);
    const creditName = credit.value.trim();
    const parts: string[] = [
      '## 본문 위치',
      locationLine,
      sectionURL.href,
    ];
    if (quoted) {
      parts.push('> ' + quoted.replaceAll('\n', '\n> '));
    }
    if (subject.value.trim()) {
      parts.push('## 제목\n\n' + subject.value.trim());
    }
    parts.push(bodyHeading + '\n\n' + messageBody);
    const metaLines = [
      `Kind: ${mode}`,
      ...(creditName ? [`Credit: ${creditName}`] : []),
      `book-source-commit: ${revision}`,
      `Edition: ${editionCode}`,
    ];
    parts.push(metaLines.join('\n'));
    return parts.join('\n\n');
  }

  function buildIssueTarget(body: string): URL | null {
    if (destination !== 'issue' || !issueUrlRaw) return null;
    const target = new URL(issueUrlRaw);
    target.searchParams.set('template', mode === 'question' ? 'question.md' : 'correction.md');
    target.searchParams.set('title', `[${chapterTag}] ${subject.value.trim()}`);
    target.searchParams.set('body', body);
    return target;
  }

  function showQuote(): void {
    passageOption.hidden = !passage;
    passageOption.disabled = !passage;
    passageOption.value = passage || '';
    if (passage) select.value = passage;
    const formulas = studyMath.render(quoteBox, quoted);
    quoteBox.hidden = !quoted;
    choices.hidden = !formulas.length;
    choices
      .querySelector('div')!
      .replaceChildren(...formulas.map((tex: string) => formulaButton(tex, tex)));
  }

  const draftPrefix = bookId + '-reader:composer:' + editionPrefix + chapter + ':';
  const receiptPrefix = bookId + '-reader:receipt:';
  const draftKey = (): string => draftPrefix + mode + ':' + draftScope;
  const hasDraft = (draft: ComposerDraft | null | undefined): boolean =>
    Boolean(
      draft?.attempt ||
        draft?.subject?.trim() ||
        draft?.text?.trim() ||
        draft?.credit?.trim(),
    );

  const LEGACY_DRAFT_KEY = /^toyjax-feedback:(en|ko)([^:]+):(question|correction)(?::(.*))?$/;

  function isValidAttempt(val: unknown): val is SubmissionAttempt {
    if (!val || typeof val !== 'object' || Array.isArray(val)) return false;
    const rec = val as Record<string, unknown>;
    return (
      typeof rec.id === 'string' &&
      rec.id.length > 0 &&
      typeof rec.book === 'string' &&
      (rec.mode === 'question' || rec.mode === 'correction') &&
      (rec.edition === 'en' || rec.edition === 'ko') &&
      typeof rec.chapter === 'string' &&
      typeof rec.revision === 'string' &&
      typeof rec.anchor === 'string' &&
      typeof rec.quote === 'string' &&
      typeof rec.title === 'string' &&
      typeof rec.text === 'string' &&
      rec.consent === true &&
      (rec.credit === undefined || typeof rec.credit === 'string')
    );
  }

  function readDraft(
    storage: 'localStorage' | 'sessionStorage',
    key: string,
  ): ComposerDraft | null {
    try {
      const raw = window[storage].getItem(key);
      if (raw === null) return null;
      const draft = JSON.parse(raw) as Record<string, unknown> | null;
      if (
        draft &&
        (['subject', 'text', 'credit'] as const).every(
          (field) => draft[field] == null || typeof draft[field] === 'string',
        )
      ) {
        return draft as ComposerDraft;
      }
    } catch {
      return null;
    }
    return null;
  }

  function removeDraft(storage: 'localStorage' | 'sessionStorage', key: string): void {
    try {
      window[storage].removeItem(key);
    } catch {}
  }

  function loadDraft(key: string): ComposerDraft | null {
    const local = readDraft('localStorage', key);
    const fallback = readDraft('sessionStorage', key);
    return fallback &&
      (!local ||
        (fallback.savedAt || 0) > (local.savedAt || 0) ||
        (fallback.attempt && !local.attempt))
      ? fallback
      : local;
  }

  function persistDraftValue(key: string, value: string): boolean {
    try {
      localStorage.setItem(key, value);
      removeDraft('sessionStorage', key);
      return true;
    } catch {
      try {
        sessionStorage.setItem(key, value);
        return true;
      } catch {
        return false;
      }
    }
  }

  function migrateLegacySessionDrafts(): void {
    let keys: string[];
    try {
      keys = Object.keys(sessionStorage);
    } catch {
      return;
    }
    for (const legacyKey of keys) {
      const match = LEGACY_DRAFT_KEY.exec(legacyKey);
      if (!match) continue;
      const [, legEdition, legChapter, legMode, rawScope] = match;
      let parsed: Record<string, unknown> | null = null;
      try {
        const raw = sessionStorage.getItem(legacyKey);
        if (raw === null) continue;
        const json: unknown = JSON.parse(raw);
        if (json && typeof json === 'object' && !Array.isArray(json)) {
          parsed = json as Record<string, unknown>;
        }
      } catch {
        continue;
      }
      if (!parsed) continue;
      if (
        !(['subject', 'message', 'text', 'credit', 'section', 'quote', 'passage'] as const).every(
          (field) => parsed![field] == null || typeof parsed![field] === 'string',
        )
      ) {
        continue;
      }
      const validAttempt = isValidAttempt(parsed.attempt) ? parsed.attempt : undefined;
      if (parsed.attempt != null && !validAttempt) continue;
      const passageVal =
        typeof parsed.passage === 'string' && parsed.passage ? parsed.passage : undefined;
      const scope = rawScope || passageVal || 'chapter';
      const targetPrefix =
        bookId + '-reader:composer:' + (legEdition === 'ko' ? 'ko/' : '') + legChapter + ':';
      const targetKey = targetPrefix + legMode + ':' + scope;
      const subjectVal =
        typeof parsed.subject === 'string' ? parsed.subject : validAttempt?.title;
      const textVal =
        typeof parsed.text === 'string'
          ? parsed.text
          : typeof parsed.message === 'string'
            ? parsed.message
            : validAttempt?.text;
      const quoteVal =
        typeof parsed.quote === 'string' ? parsed.quote : validAttempt?.quote;
      const migrated: ComposerDraft = {
        ...(subjectVal !== undefined ? { subject: subjectVal } : {}),
        ...(textVal !== undefined ? { text: textVal } : {}),
        ...(typeof parsed.credit === 'string' ? { credit: parsed.credit } : {}),
        ...(typeof parsed.section === 'string' ? { section: parsed.section } : {}),
        ...(quoteVal !== undefined ? { quote: quoteVal } : {}),
        ...(passageVal !== undefined ? { passage: passageVal } : {}),
        ...(validAttempt ? { attempt: validAttempt } : {}),
        savedAt:
          typeof parsed.savedAt === 'number' && Number.isFinite(parsed.savedAt)
            ? parsed.savedAt
            : Date.now(),
      };
      if (!hasDraft(migrated)) {
        removeDraft('sessionStorage', legacyKey);
        continue;
      }
      const existing = loadDraft(targetKey);
      if (existing && hasDraft(existing)) {
        if (existing.attempt) {
          if (!validAttempt || validAttempt.id === existing.attempt.id) {
            removeDraft('sessionStorage', legacyKey);
          }
          continue;
        }
        if (!validAttempt) {
          removeDraft('sessionStorage', legacyKey);
          continue;
        }
      }
      if (persistDraftValue(targetKey, JSON.stringify(migrated))) {
        removeDraft('sessionStorage', legacyKey);
      }
    }
  }

  function migrateDrafts(): Map<string, ComposerDraft> {
    migrateLegacySessionDrafts();
    const entries = new Map<string, ComposerDraft>();
    for (const storage of ['sessionStorage', 'localStorage'] as const) {
      try {
        for (const key of Object.keys(window[storage])) {
          if (!key.startsWith(draftPrefix)) continue;
          const draft = readDraft(storage, key);
          if (!draft || !hasDraft(draft)) continue;
          const rest = key.slice(draftPrefix.length);
          const sep = rest.indexOf(':');
          const partMode = sep >= 0 ? rest.slice(0, sep) : rest;
          if (!['question', 'correction'].includes(partMode)) continue;
          const scoped = sep >= 0 ? key : key + ':' + (draft.passage || 'chapter');
          entries.set(scoped, loadDraft(scoped) ?? draft);
        }
      } catch {}
    }
    return entries;
  }

  function refreshDraftList(): void {
    const entries = migrateDrafts();
    draftList.replaceChildren();
    for (const [key, draft] of entries) {
      const rest = key.slice(draftPrefix.length);
      const sep = rest.indexOf(':');
      const draftMode = sep >= 0 ? rest.slice(0, sep) : rest;
      const scope = sep >= 0 ? rest.slice(sep + 1) : 'chapter';
      const m: ComposeMode = draftMode === 'correction' ? 'correction' : 'question';
      const button = document.createElement('button');
      button.type = 'button';
      const label =
        m === 'question'
          ? t('Resume unsent question', '임시 저장된 미전송 질문 이어쓰기')
          : t('Resume unsent correction', '임시 저장된 미전송 정정 이어쓰기');
      button.textContent = draft.subject?.trim() ? label + ' · ' + draft.subject.trim() : label;
      button.onclick = () => open(m, undefined, scope, draft);
      draftList.append(button);
    }
  }

  function clearDraft(submission?: { id: string; savedAt: number }): void {
    for (const storage of ['localStorage', 'sessionStorage'] as const) {
      for (const key of [draftKey(), draftPrefix + mode]) {
        const draft = readDraft(storage, key);
        if (!draft || (key !== draftKey() && (draft.passage || 'chapter') !== draftScope)) continue;
        if (
          submission &&
          (draft.attempt
            ? draft.attempt.id !== submission.id
            : (draft.savedAt || 0) > submission.savedAt)
        ) {
          continue;
        }
        removeDraft(storage, key);
      }
    }
  }

  function storeDraft(previousAttempt = attempt?.id): boolean {
    if (done) return false;
    const key = draftKey();
    const existing = loadDraft(key);
    if (existing?.attempt && existing.attempt.id !== previousAttempt) return false;
    const draft: ComposerDraft = {
      subject: subject.value,
      text: message.value,
      credit: credit.value,
      section: select.value,
      quote: quoted,
      passage,
      attempt,
      savedAt: Date.now(),
    };
    if (!hasDraft(draft)) {
      clearDraft();
      return true;
    }
    return persistDraftValue(key, JSON.stringify(draft));
  }

  const pendingMessage = t(
    'The result is unknown. Your draft is saved. Check this submission again to avoid creating a duplicate.',
    '접수 결과를 확인하지 못했습니다. 초안이 저장되었습니다. 중복 제출을 피하려면 이 접수를 다시 확인해 주세요.',
  );

  function open(
    modeName: ComposeMode,
    selection?: ComposeSelection,
    scope = selection?.passage || 'chapter',
    savedDraft?: ComposerDraft,
  ): void {
    if (dialog.open) return;
    const selEl = selection?.passage ? document.getElementById(selection.passage) : null;
    focusOrigin =
      selEl || (document.activeElement instanceof HTMLElement ? document.activeElement : null);
    if (selection && focusOrigin?.matches('[data-passage]')) focusOrigin.tabIndex = -1;
    mode = modeName;
    currentSelection = selection;
    draftScope = scope;
    const draft: ComposerDraft = savedDraft ?? migrateDrafts().get(draftKey()) ?? {};
    quoted = (hasDraft(draft) ? draft.quote : selection?.quote) || '';
    passage = hasDraft(draft) ? draft.passage : selection?.passage;
    if (passage && !draft.attempt) {
      passage = document.getElementById(passage)?.dataset.currentPassage || passage;
    }
    subject.value = draft.subject || '';
    message.value = draft.text || '';
    credit.value = draft.credit || '';
    attempt = draft.attempt;
    done = false;
    fields.hidden = footer.hidden = false;
    receipt.hidden = busyClose.hidden = true;
    setGuard(false);
    dialog.setAttribute('aria-labelledby', 'composer-title');
    delete status.dataset.validationError;
    consent.checked = Boolean(attempt);
    status.textContent = attempt ? pendingMessage : '';
    help.open = false;
    showQuote();
    if (!passage) {
      select.value = draft.section || selection?.id || sections[0]?.id || '';
      if (select.selectedIndex < 0) select.selectedIndex = 0;
    }
    quoteBox.scrollTop = 0;
    const question = mode === 'question';
    dialog.querySelector('small')!.textContent = sections[0] ? nameOf(sections[0]) : '';
    dialog.querySelector('h2')!.textContent = question
      ? t('Ask a question', '질문하기')
      : t('Suggest a correction', '정정 제안');
    dialog.querySelector('.prompt')!.textContent = question
      ? t('What would you like to ask?', '무엇이 궁금한가요?')
      : t('What would you change?', '어디를 고치면 좋을까요?');
    message.placeholder = question
      ? t('Which step or proof obligation is unclear?', '어느 단계나 증명 의무가 막혔나요?')
      : t('Describe the change and why it would help.', '바꾸려는 내용과 이유를 적어 주세요.');
    subject.placeholder = question
      ? t('What is your question about?', '어떤 내용에 대한 질문인가요?')
      : t('Briefly name the correction', '예: 정리 5.2 증명 전략에서 정규형 보조정리 설명');
    dialog.showModal();
    (subject.value ? message : subject).focus();
    update();
    if (intake) void prepareChallenge();
  }

  function creditError(): string {
    const value = credit.value.trim();
    if (!value) return '';
    if (Array.from(value).length > 40) {
      return t('Keep the credit name within 40 characters.', '표시 이름은 40자 이내로 입력해 주세요.');
    }
    if (value.includes('@') || CREDIT_LINK.test(value) || CREDIT_AUTOLINK.test(value)) {
      return t(
        'Links, @mentions, and issue numbers (#12) are not allowed in the credit name.',
        '표시 이름에는 링크, @멘션, 이슈 번호(#12)를 넣을 수 없습니다.',
      );
    }
    return '';
  }

  function update(): void {
    if (done) return;
    const body = formatDraftBody();
    draftField.value = body;

    const filled = Boolean(subject.value.trim() && message.value.trim());
    const verifying = intake && !challengeToken && !challengeFailed;
    progress.hidden = !(busy || verifying);
    progressText.textContent = busy
      ? t(
          'Submitting your feedback… Keep this window open.',
          '의견을 접수하는 중입니다… 창을 닫지 마세요.',
        )
      : verifying
        ? t('Checking verification challenge…', '제출 확인을 준비하는 중…')
        : '';
    hint.textContent = '';
    if (intake && filled && !busy) {
      if (!consent.checked) {
        hint.textContent = t(
          'Agree to the submission checkbox to enable “Submit feedback”.',
          '체크박스에 동의하면 ‘의견 보내기’ 버튼이 활성화됩니다.',
        );
      } else if (!challengeToken) {
        hint.textContent = challengeFailed
          ? t(
              'Verification is unavailable. Close and reopen the editor to retry.',
              '제출 확인을 할 수 없습니다. 작성 창을 닫았다가 다시 열어 주세요.',
            )
          : t(
              'Complete the verification to submit.',
              '제출 확인을 마치면 의견을 보낼 수 있습니다.',
            );
      }
    }
    const tooLong = Array.from(subject.value.trim()).length > 120;
    subject.setCustomValidity(
      tooLong
        ? t('Shorten the title to 120 characters.', '제목을 120자 이내로 줄여 주세요.')
        : '',
    );
    const badCredit = creditError();
    credit.setCustomValidity(badCredit);
    const formulas = studyMath.render(preview.lastElementChild!, message.value);
    preview.hidden = !formulas.length;

    if (intake || attempt) {
      subject.disabled =
        message.disabled =
        select.disabled =
        credit.disabled =
          Boolean(attempt || busy || done);
      for (const button of help.querySelectorAll<HTMLButtonElement>('button')) {
        button.disabled = message.disabled;
      }
      consent.disabled = busy || done;
      submit.classList.toggle('is-pending', busy || verifying);
      submit.textContent = busy
        ? t('Submitting…', '등록 중…')
        : attempt
          ? t('Check this submission again', '이 접수 다시 확인')
          : t('Submit feedback', '의견 보내기');
      submit.disabled =
        !intake ||
        busy ||
        done ||
        !consent.checked ||
        !challengeToken ||
        !subject.value.trim() ||
        !message.value.trim() ||
        tooLong ||
        Boolean(badCredit) ||
        message.value.length > 4000 ||
        quoted.length > 1500;
      if (badCredit) {
        status.textContent = badCredit;
        status.dataset.validationError = '1';
      } else if (message.value.length > 4000 || quoted.length > 1500) {
        status.textContent = t(
          'Use up to 4,000 characters of feedback and 1,500 characters of quoted text.',
          '의견은 4,000자, 인용은 1,500자까지 가능합니다.',
        );
        status.dataset.validationError = '1';
      } else if (status.dataset.validationError) {
        status.textContent = attempt ? pendingMessage : '';
        delete status.dataset.validationError;
      }
      longDraft.hidden = true;
      return;
    }

    if (destination === 'issue') {
      submit.textContent = t('Open GitHub issue form ↗', 'GitHub 이슈 양식 열기 ↗');
      const target = buildIssueTarget(body);
      const needsCopy = Boolean(target && target.href.length >= 7000);
      longDraft.hidden = !needsCopy;
      copyBtn.textContent =
        copiedBody === body ? t('Copied', '복사됨') : t('Copy draft', '초안 복사');
      submit.disabled =
        !subject.value.trim() ||
        !message.value.trim() ||
        tooLong ||
        Boolean(badCredit) ||
        (needsCopy && copiedBody !== body);
      return;
    }

    // destination === 'copy': privacy-safe local draft copy mode.
    longDraft.hidden = true;
    submit.textContent = t('Copy draft', '초안 복사');
    submit.disabled =
      !subject.value.trim() ||
      !message.value.trim() ||
      tooLong ||
      Boolean(badCredit);
  }

  function saveEdits(): void {
    if (status.dataset.copiedNotice) {
      status.textContent = '';
      delete status.dataset.copiedNotice;
    }
    update();
    storeDraft();
  }

  for (const field of [subject, message, credit]) field.addEventListener('input', saveEdits);
  consent.addEventListener('change', update);
  select.onchange = () => {
    quoted = '';
    passage = '';
    showQuote();
    saveEdits();
  };

  async function copyToClipboard(text: string): Promise<boolean> {
    try {
      await navigator.clipboard.writeText(text);
      return true;
    } catch {
      return (
        window.prompt(
          t('Copy the full draft, then choose OK.', '초안을 복사한 뒤 확인을 누르세요.'),
          text,
        ) !== null
      );
    }
  }

  copyBtn.onclick = async () => {
    const body = formatDraftBody();
    if (!(await copyToClipboard(body))) return;
    copiedBody = body;
    update();
  };

  async function prepareChallenge(): Promise<void> {
    if (widget !== undefined && !challengeFailed) return;
    try {
      if (widget !== undefined && window.turnstile) {
        window.turnstile.remove(widget);
        widget = undefined;
      }
      challengeFailed = false;
      update();
      if (!window.turnstile) {
        challengeLoader ??= new Promise((resolve, reject) => {
          const script = document.createElement('script');
          script.src = 'https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit';
          script.onload = resolve;
          script.onerror = () => {
            script.remove();
            reject(new Error());
          };
          document.head.append(script);
        });
        await challengeLoader;
      }
      if (!dialog.open || widget !== undefined || !window.turnstile) return;
      widget = window.turnstile.render(
        dialog.querySelector<HTMLElement>('.intake-challenge')!,
        {
          sitekey: intakeSitekey,
          action: 'reader-feedback',
          language: editionCode,
          size: 'compact',
          theme: readThemeMode(),
          callback: (token: string) => {
            challengeFailed = false;
            challengeToken = token;
            update();
          },
          'expired-callback': () => {
            challengeToken = '';
            update();
          },
          'error-callback': () => {
            challengeToken = '';
            challengeFailed = true;
            if (!attempt) {
              status.textContent = t(
                'Verification is unavailable. Your draft is saved.',
                '제출 확인을 불러올 수 없습니다. 초안이 저장되었습니다.',
              );
            }
            update();
          },
        },
      );
    } catch {
      challengeLoader = undefined;
      challengeFailed = true;
      update();
      if (!attempt) {
        status.textContent = t(
          'Verification is unavailable. Close and reopen the form to retry. Your draft is saved.',
          '제출 확인을 불러올 수 없습니다. 작성 창을 닫았다가 다시 열어 주세요. 초안이 저장되었습니다.',
        );
      }
    }
  }

  async function send(): Promise<void> {
    const previouslyUncertain = Boolean(attempt);
    if (!navigator.onLine) {
      status.textContent = attempt
        ? pendingMessage
        : t(
            'Offline. Nothing was sent. Your draft is saved.',
            '오프라인입니다. 전송되지 않았으며 초안이 저장되었습니다.',
          );
      return;
    }
    const creditName = credit.value.trim();
    attempt ??= {
      id: crypto.randomUUID(),
      book: bookId,
      mode,
      edition: editionCode,
      chapter,
      revision,
      anchor: passage || select.value,
      quote: quoted,
      title: subject.value.trim(),
      text: message.value.trim(),
      consent: true,
      ...(creditName ? { credit: creditName } : {}),
    };
    if (!storeDraft()) {
      if (!previouslyUncertain) attempt = undefined;
      status.textContent = t(
        'This tab could not save the draft for a safe retry. Nothing was sent by this attempt.',
        '이 탭에 재시도용 초안을 저장할 수 없어 이번 시도는 전송하지 않았습니다.',
      );
      return;
    }
    const submission = { id: attempt.id, savedAt: Date.now() };
    busy = true;
    update();
    status.textContent = '';
    const token = challengeToken;
    challengeToken = '';
    try {
      const response = await fetch(intakeEndpoint, {
        method: 'POST',
        credentials: 'omit',
        redirect: 'error',
        headers: { 'Content-Type': 'application/json' },
        signal: AbortSignal.timeout(22000),
        body: JSON.stringify({ ...attempt, token, retry: previouslyUncertain }),
      });
      const reply = (await response.json()) as IntakeReply;
      const validNumber =
        typeof reply.number === 'number' &&
        Number.isSafeInteger(reply.number) &&
        reply.number > 0;
      const validUrl =
        reply.url === undefined ||
        /^https:\/\/github\.com\/[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+\/issues\/[1-9][0-9]*$/.test(
          reply.url,
        );
      if (response.ok && reply.status === 'received' && validNumber && validUrl) {
        const issueNumber = reply.number as number;
        const { anchor, quote, title, text, edition: attemptEdition } = attempt;
        const received = {
          number: issueNumber,
          ...(reply.url ? { url: reply.url } : {}),
          title,
          text: Array.from(text).slice(0, 240).join(''),
          quote,
          anchor,
          session: chapter,
          edition: attemptEdition,
          createdAt: new Date().toISOString(),
          mode,
        };
        const receiptKey = receiptPrefix + attemptEdition + ':' + chapter + ':' + issueNumber;
        try {
          localStorage.setItem(receiptKey, JSON.stringify(received));
        } catch {}
        document.dispatchEvent(new CustomEvent('reader-receipt', { detail: received }));
        done = true;
        clearDraft(submission);
        attempt = undefined;
        fields.hidden = footer.hidden = true;
        receipt.hidden = false;
        const confirmation =
          mode === 'question'
            ? t('✓ Question received', '✓ 질문이 정상 접수되었습니다')
            : t('✓ Correction received', '✓ 정정 제안이 정상 접수되었습니다');
        receiptTitle.textContent = confirmation + ' (#' + issueNumber + ')';
        receiptStatus.textContent = t(
          `Feedback received. Submission #${issueNumber}.`,
          `접수되었습니다. 접수 번호 #${issueNumber}.`,
        );
        const receiptLink = receiptLinkWrap.querySelector<HTMLAnchorElement>('a')!;
        if (reply.url) {
          receiptLink.href = reply.url;
          receiptLinkWrap.hidden = false;
        } else {
          receiptLinkWrap.hidden = true;
        }
        receipt.querySelector('.composer-receipt-location')!.textContent =
          mode === 'question'
            ? t(
                'This passage now shows your receipt under “My question”.',
                '이 문단에 ‘내 질문 · 접수됨’으로 바로 표시됩니다.',
              )
            : t(
                'This passage now shows your receipt under “My correction”.',
                '이 문단에 ‘내 정정 · 접수됨’으로 바로 표시됩니다.',
              );
        receipt.querySelector('.new-question')!.textContent =
          mode === 'question'
            ? t('Write another question', '다른 질문 작성')
            : t('Write another correction', '다른 정정 제안 작성');
        dialog.setAttribute('aria-labelledby', receiptTitle.id);
        receiptTitle.focus();
      } else if (
        response.status === 422 &&
        reply.status === 'not_sent' &&
        reply.reason === 'location'
      ) {
        const fromOlderRevision = attempt.revision !== revision;
        attempt = undefined;
        consent.checked = false;
        if (fromOlderRevision) {
          quoted = currentSelection?.quote || '';
          passage = currentSelection?.passage || '';
          if (!passage && select.value === passageOption.value) select.selectedIndex = 0;
          showQuote();
        }
        status.textContent = fromOlderRevision
          ? t(
              'The earlier draft was not sent. Review the current passage before submitting.',
              '이전 초안은 전송되지 않았습니다. 현재 문단을 확인한 뒤 제출해 주세요.',
            )
          : t(
              'Nothing was sent. Reload the chapter to update the passage location. Your draft is saved.',
              '전송되지 않았습니다. 초안은 저장되었습니다. 장을 새로고침해 문단 위치를 갱신하세요.',
            );
      } else if (
        !previouslyUncertain &&
        (reply.status === 'not_sent' || reply.status === 'blocked')
      ) {
        attempt = undefined;
        status.textContent =
          response.status === 429
            ? t(
                'Nothing was sent. The submission limit was reached. Try again later.',
                '전송되지 않았습니다. 접수 한도에 도달했습니다. 나중에 다시 시도해 주세요.',
              )
            : t(
                'Nothing was sent. Your draft is saved. Verify and try again.',
                '전송되지 않았습니다. 초안이 저장되었습니다. 제출 확인 후 다시 시도해 주세요.',
              );
      } else {
        status.textContent = pendingMessage;
      }
    } catch {
      status.textContent = pendingMessage;
    } finally {
      busy = false;
      busyClose.hidden = true;
      update();
      if (!done) storeDraft(submission.id);
      if (widget !== undefined && window.turnstile) window.turnstile.reset(widget);
    }
  }

  form.onsubmit = async (e: SubmitEvent) => {
    e.preventDefault();
    if (submit.disabled || !guard.hidden) return;
    if (intake) {
      await send();
      return;
    }
    const body = formatDraftBody();
    if (destination === 'issue') {
      const target = buildIssueTarget(body);
      if (!target) return;
      if (target.href.length >= 7000) target.searchParams.delete('body');
      window.open(target.href, '_blank', 'noopener,noreferrer');
      status.textContent = t(
        'GitHub issue form opened in a new tab.',
        '새 탭에서 GitHub 이슈 양식을 열었습니다.',
      );
      status.dataset.copiedNotice = '1';
      return;
    }
    // destination === 'copy'
    if (await copyToClipboard(body)) {
      copiedBody = body;
      status.textContent = t('Draft copied.', '초안을 복사했습니다.');
      status.dataset.copiedNotice = '1';
      storeDraft();
    }
  };

  const continueDraft = guard.querySelector<HTMLButtonElement>('.continue-draft')!;
  const saveDraft = guard.querySelector<HTMLButtonElement>('.save-draft')!;
  const discardDraft = guard.querySelector<HTMLButtonElement>('.discard-draft')!;
  let confirmDiscard = false;

  function setGuard(show: boolean): void {
    guard.hidden = !show;
    submitActions.hidden = show;
    confirmDiscard = false;
    if (!show) return;
    guard.querySelector('strong')!.textContent = attempt
      ? t(
          'The result is still unknown. Deleting this draft may cause a duplicate submission.',
          '접수 결과를 아직 확인하지 못했습니다. 초안을 지우면 중복 등록될 수 있습니다.',
        )
      : destination === 'copy' && !intake
        ? t('Your draft is still open. Save it before closing?', '작성 중인 초안이 있습니다. 임시 저장하고 닫을까요?')
        : t('Your feedback has not been sent yet!', '아직 의견이 전송되지 않았습니다!');
    continueDraft.textContent = attempt
      ? t('Check this submission again', '이 접수 다시 확인')
      : t('Keep writing', '계속 작성하기');
    saveDraft.textContent = attempt
      ? t('Keep draft and close', '보관하고 닫기')
      : t('Save draft and close', '임시 저장하고 닫기');
    discardDraft.textContent = t('Discard and close', '내용 지우고 닫기');
    continueDraft.focus();
  }

  function requestClose(): void {
    if (busy) {
      busyClose.hidden = false;
      return;
    }
    if (!done && (subject.value.trim() || message.value.trim() || credit.value.trim())) {
      setGuard(true);
      return;
    }
    dialog.close();
  }

  for (const button of dialog.querySelectorAll<HTMLButtonElement>('.cancel,.dismiss')) {
    button.onclick = requestClose;
  }
  continueDraft.onclick = () => {
    setGuard(false);
    if (attempt && !submit.disabled) form.requestSubmit(submit);
    else (attempt ? consent : message).focus();
  };
  saveDraft.onclick = () => {
    if (storeDraft()) dialog.close();
    else {
      status.textContent = t(
        'This draft could not be saved. Keep the editor open to retain it.',
        '초안을 저장할 수 없습니다. 작성 내용을 보존하려면 창을 열어 두세요.',
      );
    }
  };
  discardDraft.onclick = () => {
    if (attempt && !confirmDiscard) {
      confirmDiscard = true;
      discardDraft.textContent = t('Discard despite duplicate risk', '중복 위험을 감수하고 지우기');
      return;
    }
    clearDraft();
    dialog.close();
  };
  receipt.querySelector<HTMLButtonElement>('.acknowledge-receipt')!.onclick = () => dialog.close();
  receipt.querySelector<HTMLButtonElement>('.new-question')!.onclick = () => {
    const origin = focusOrigin;
    const selection = passage ? { id: select.value, passage, quote: quoted } : currentSelection;
    dialog.close();
    open(mode, selection, draftScope);
    focusOrigin = origin;
  };
  dialog.addEventListener('cancel', (event: Event) => {
    event.preventDefault();
    requestClose();
  });
  dialog.addEventListener('close', () => {
    if (dialog.open) return;
    refreshDraftList();
    if (focusOrigin?.isConnected) {
      focusOrigin.focus({ preventScroll: true });
    } else {
      (
        draftList.querySelector<HTMLElement>('button') ||
        studyPanel.querySelector<HTMLElement>('[data-compose]')
      )?.focus({ preventScroll: true });
    }
  });
  refreshDraftList();
  window.addEventListener('storage', (event: StorageEvent) => {
    if (
      !dialog.open &&
      (!event.key ||
        event.key.startsWith(draftPrefix) ||
        event.key.startsWith('toyjax-feedback:'))
    ) {
      refreshDraftList();
    }
  });
  studyPanel.addEventListener('click', (event: MouseEvent) => {
    const target = event.target instanceof Element ? event.target : null;
    const el = target?.closest<HTMLElement>('[data-compose]');
    if (
      !el ||
      event.metaKey ||
      event.ctrlKey ||
      event.shiftKey ||
      event.altKey ||
      typeof dialog.showModal !== 'function'
    ) {
      return;
    }
    event.preventDefault();
    const composeMode: ComposeMode =
      el.dataset.compose === 'correction' ? 'correction' : 'question';
    open(composeMode);
  });
  studyPanel.addEventListener('compose', (e: Event) => {
    const custom = e as CustomEvent<{ mode: ComposeMode; selected?: ComposeSelection }>;
    open(custom.detail.mode, custom.detail.selected);
  });
})();
