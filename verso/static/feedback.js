// Question and correction drafts and reader intake for a chapter page.
//
// The build adds one <aside class="reader-feedback study"> ("Questions and feedback")
// per chapter page. Its [data-compose="question"|"correction"] buttons open the draft,
// and its data attributes configure this script:
//   data-chapter          two-digit chapter number
//   data-edition          "en" or "ko"
//   data-revision         book-source-commit of the build
//   data-site-url         canonical site root used in passage links
//   data-destination      "issue" (GitHub issue form) or "copy" (local draft)
//   data-issue-url        GitHub issue form for the "issue" destination
//   data-intake-endpoint  reader intake Worker (optional; docs/reader-intake.ko.md)
//   data-intake-sitekey   Turnstile site key for the Worker (optional)
// When both intake attributes are present, the reader can submit the draft
// without a GitHub account. The draft can always be copied.
(() => {
  const panel = document.querySelector('.reader-feedback');
  if (!panel) return;
  const main = panel.closest('main');
  const korean = panel.dataset.edition === 'ko';
  const t = (en, ko) => korean ? ko : en;
  const {chapter, revision, edition, intakeEndpoint, intakeSitekey} = panel.dataset;
  const intake = Boolean(intakeEndpoint && intakeSitekey);
  const sections = [...main.querySelectorAll('h1[id], h2[id], h3[id]')].filter(h => !panel.contains(h));
  const nameOf = h => h.textContent.replace(/🔗/g, '').trim();
  const chapterTitle = nameOf(sections[0]).replace(/^\d+\.\s*/, '');
  const siteRoot = new URL(panel.dataset.siteUrl || document.baseURI, location.href);
  const pagePath = (korean ? 'ko/' : '') + 'chapter-' + chapter + '/index.html';
  const passageURL = id => {
    const url = new URL(pagePath, siteRoot);
    url.hash = id;
    return url.href;
  };

  async function copyText(text) {
    try { await navigator.clipboard.writeText(text); return true; }
    catch { return window.prompt(t('Copy the text below, then choose OK.', '아래 내용을 복사한 뒤 확인을 누르세요.'), text) !== null; }
  }

  const destinations = {
    // A reader with access to the private repository files the draft as an issue.
    issue: {
      label: t('Open GitHub issue form ↗', 'GitHub 이슈 양식 열기'),
      note: t('The issue form needs a GitHub account with access to the source repository. If the form opens without your text, paste the copied draft.',
              '이슈 양식은 원본 저장소 접근 권한이 있는 GitHub 계정으로 열린다. 양식에 내용이 비어 있으면 복사한 초안을 붙여 넣는다.'),
      async send(draft) {
        const target = new URL(panel.dataset.issueUrl);
        target.searchParams.set('title', draft.title);
        target.searchParams.set('body', draft.body);
        if (target.href.length >= 7000) {
          // Long drafts do not fit in a URL, so the reader pastes them.
          if (!await copyText(draft.body)) return false;
          target.searchParams.delete('body');
        }
        window.open(target.href, '_blank', 'noopener,noreferrer');
        status.textContent = t('The issue form opened in a new tab. This draft stays here until you close the page.',
                               '새 탭에 이슈 양식을 열었습니다. 페이지를 닫기 전까지 이 초안이 남아 있습니다.');
        return true;
      },
    },
    // Public pages without intake keep the draft on the reader's device.
    copy: {
      label: t('Copy draft', '초안 복사'),
      note: t('The draft stays on this device. Copy it and keep it for later.',
              '초안은 이 기기에만 남는다. 복사해서 보관한다.'),
      async send(draft) {
        if (!await copyText(draft.body)) return false;
        status.textContent = t('Draft copied.', '초안을 복사했습니다.');
        return true;
      },
    },
  };
  const destination = destinations[panel.dataset.destination] || destinations.copy;

  const dialog = document.createElement('dialog');
  dialog.className = 'feedback-composer';
  dialog.lang = korean ? 'ko' : 'en';
  dialog.setAttribute('aria-labelledby', 'feedback-composer-title');
  dialog.innerHTML = `<form method="dialog">
    <div class="composer-heading"><div><small></small><h2 id="feedback-composer-title"></h2></div>
      <button type="button" class="dismiss" aria-label="${t('Close', '닫기')}">×</button></div>
    <label>${t('Section', '절')}<select name="section"></select></label>
    <blockquote hidden></blockquote>
    <label>${t('Title (one line, up to 120 characters)', '제목 (한 줄, 120자 이내)')}<input name="subject" maxlength="120" required></label>
    <label><span class="message-label"></span><textarea name="message" rows="5" required></textarea></label>
    <details class="draft-preview"><summary>${t('Draft', '초안')}</summary><textarea name="draft" rows="8" readonly></textarea></details>
    <p class="note"></p>
    <label class="intake-consent" ${intake ? '' : 'hidden'}><input type="checkbox" name="consent"> ${t(
      'Send this text and its passage link to the textbook maintainers as an issue in the source repository. Leave out personal information. Only maintainers can edit it after submission.',
      '작성한 내용과 문단 링크가 교재 관리자에게 원본 저장소 Issue로 전달됩니다. 개인정보는 넣지 마세요. 접수 후에는 관리자만 수정할 수 있습니다.')}</label>
    <div class="intake-challenge" ${intake ? '' : 'hidden'}></div>
    <p class="status" role="status"></p>
    <footer><button type="button" class="cancel">${t('Close', '닫기')}</button>
      <button type="button" class="copy">${t('Copy draft', '초안 복사')}</button>
      ${intake && destination !== destinations.copy ? `<button type="button" class="handoff">${destination.label}</button>` : ''}
      <button type="submit" class="primary"></button></footer>
  </form>`;
  document.body.append(dialog);
  const form = dialog.querySelector('form');
  const {section: select, subject, message, draft: preview, consent} = form.elements;
  // Keep leading indentation so a pasted Lean line stays a code line; drop only blank edges.
  const messageText = () => message.value.replace(/^(?:[ \t]*\r?\n)+/, '').trimEnd();
  const quoteBox = dialog.querySelector('blockquote');
  const status = dialog.querySelector('.status');
  const submit = dialog.querySelector('.primary');
  const copyButton = dialog.querySelector('.copy');
  const handoff = dialog.querySelector('.handoff');
  dialog.querySelector('small').textContent = t('Chapter ', '') + Number(chapter) + t('', '장') + ' · ' + chapterTitle;
  dialog.querySelector('.note').textContent = intake
    ? t('Submit without a GitHub account, or copy the draft.', 'GitHub 계정 없이 보내거나 초안을 복사할 수 있습니다.')
    : destination.note;
  if (!intake && destination === destinations.copy) copyButton.hidden = true;
  for (const h of sections) select.add(new Option(nameOf(h), h.id));

  // Intake state: `attempt` is the request whose result is not yet settled.
  let quoted = '', passage = '', focusOrigin, scope = 'chapter', currentSelection, mode = 'correction';
  let attempt, busy = false, done = false, widget, challengeToken = '', challengeLoader;
  const question = () => mode === 'question';
  const draftKey = () => 'toyjax-feedback:' + edition + chapter + ':' + mode + ':' + scope;
  function storeDraft() {
    if (done) return true;
    try {
      sessionStorage.setItem(draftKey(), JSON.stringify(
        {subject: subject.value, message: message.value, section: select.value, quote: quoted, passage, attempt}));
      return true;
    } catch { return false; }
  }
  function draft() {
    const quote = quoted ? quoted.split('\n').map(line => '> ' + line).join('\n') : '';
    const body = [
      '## 본문 위치', '',
      `Chapter ${chapter} · ${chapterTitle} (${edition})`,
      `Section: ${select.selectedOptions[0]?.textContent || ''}`,
      passageURL(passage || select.value), quote, '',
      question() ? '## 질문' : '## 수정 제안과 근거', '', messageText(), '',
      '## 확인한 커밋', '', `book-source-commit: ${revision}`, `Edition: ${edition}`,
    ].filter((line, i, lines) => line !== '' || lines[i - 1] !== '').join('\n');
    return {title: `[Chapter ${chapter}] ${subject.value.trim()}`, body};
  }
  const pendingMessage = t('The result is unknown. Your draft is saved. Check this submission again to avoid creating a duplicate.',
                           '접수 결과를 확인하지 못했습니다. 초안이 저장되었습니다. 중복 제출을 피하려면 이 접수를 다시 확인해 주세요.');
  function update() {
    preview.value = draft().body;
    const tooLong = Array.from(subject.value.trim()).length > 120;
    subject.setCustomValidity(tooLong ? t('Shorten the title to 120 characters.', '제목을 120자 이내로 줄여 주세요.') : '');
    const empty = !subject.value.trim() || !message.value.trim() || tooLong;
    if (!intake) {
      submit.textContent = destination.label;
      submit.disabled = empty;
      storeDraft();
      return;
    }
    subject.disabled = message.disabled = select.disabled = Boolean(attempt || busy || done);
    consent.disabled = busy || done;
    submit.textContent = attempt ? t('Check this submission again', '이 접수 다시 확인') : t('Submit feedback', '의견 보내기');
    const oversized = messageText().length > 4000 || quoted.length > 1500;
    submit.disabled = busy || done || !consent.checked || !challengeToken || empty || oversized;
    if (handoff) handoff.disabled = empty || busy;
    if (oversized) {
      status.textContent = t('Use up to 4,000 characters of feedback and 1,500 characters of quoted text. Choose a section or a shorter passage to reduce the quote.',
                             '의견은 4,000자, 인용은 1,500자까지 가능합니다. 절을 선택하거나 더 짧은 문단을 인용해 주세요.');
    }
    storeDraft();
  }
  function showQuote() {
    quoteBox.textContent = quoted;
    quoteBox.hidden = !quoted;
  }
  function open(selection, kind = 'correction') {
    if (dialog.open) return;
    mode = kind === 'question' ? 'question' : 'correction';
    dialog.querySelector('h2').textContent = question() ? t('Ask a question', '질문하기') : t('Suggest a correction', '정정 제안');
    dialog.querySelector('.message-label').textContent = question()
      ? t('Your question', '질문 내용') : t('Suggested change and reason', '수정 제안과 근거');
    focusOrigin = (selection && document.getElementById(selection.passage)) || document.activeElement;
    currentSelection = selection;
    scope = selection?.passage || 'chapter';
    let saved = {};
    try { saved = JSON.parse(sessionStorage.getItem(draftKey())) || {}; } catch {}
    attempt = saved.attempt;
    done = false;
    select.value = selection?.section || saved.section || location.hash.slice(1) || sections[0].id;
    if (select.selectedIndex < 0) select.value = sections[0].id;
    quoted = (attempt ? saved.quote : selection?.quote || (saved.section === select.value && saved.quote)) || '';
    passage = (attempt ? saved.passage : selection ? selection.passage : saved.section === select.value && saved.passage) || '';
    subject.value = saved.subject || '';
    message.value = saved.message || '';
    if (intake) consent.checked = Boolean(attempt);
    status.textContent = attempt ? pendingMessage : '';
    showQuote();
    update();
    dialog.showModal();
    (subject.value ? message : subject).focus();
    if (intake) void prepareChallenge();
  }

  async function prepareChallenge() {
    if (widget !== undefined) return;
    try {
      if (!window.turnstile) {
        challengeLoader ??= new Promise((resolve, reject) => {
          const script = document.createElement('script');
          script.src = 'https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit';
          script.onload = resolve;
          script.onerror = () => { script.remove(); reject(new Error()); };
          document.head.append(script);
        });
        await challengeLoader;
      }
      if (!dialog.open || widget !== undefined) return;
      widget = window.turnstile.render(dialog.querySelector('.intake-challenge'), {
        sitekey: intakeSitekey, action: 'reader-feedback', language: korean ? 'ko' : 'en', size: 'compact',
        callback: token => { challengeToken = token; update(); },
        'expired-callback': () => { challengeToken = ''; update(); },
        'error-callback': () => {
          challengeToken = '';
          if (!attempt) status.textContent = t('Verification is unavailable. Your draft is saved.', '제출 확인을 불러올 수 없습니다. 초안이 저장되었습니다.');
          update();
        },
      });
    } catch {
      challengeLoader = undefined;
      if (!attempt) status.textContent = t('Verification is unavailable. Close and reopen the form to retry. Your draft is saved.',
                                           '제출 확인을 불러올 수 없습니다. 작성 창을 닫았다가 다시 열어 주세요. 초안이 저장되었습니다.');
    }
  }

  async function sendToIntake() {
    const previouslyUncertain = Boolean(attempt);
    if (!navigator.onLine) {
      status.textContent = attempt ? pendingMessage : t('Offline. Nothing was sent. Your draft is saved.', '오프라인입니다. 전송되지 않았으며 초안이 저장되었습니다.');
      return;
    }
    attempt ??= {
      // The shared PL intake Worker picks this book's repository and Issue layout by name.
      book: 'lean4-compiler-verification', id: crypto.randomUUID(), mode, edition, chapter, revision,
      anchor: passage || select.value, quote: quoted, title: subject.value.trim(), text: messageText(), consent: true,
    };
    // Without a stored copy of the attempt, an unknown result could not be checked again safely.
    if (!storeDraft()) {
      if (!previouslyUncertain) attempt = undefined;
      status.textContent = t('This tab could not save the draft for a safe retry. Nothing was sent by this attempt.',
                             '이 탭에 재시도용 초안을 저장할 수 없어 이번 시도는 전송하지 않았습니다.');
      return;
    }
    busy = true;
    update();
    status.textContent = t('Checking submission…', '접수 확인 중…');
    const token = challengeToken;
    challengeToken = '';
    try {
      const response = await fetch(intakeEndpoint, {
        method: 'POST', credentials: 'omit', redirect: 'error',
        headers: {'Content-Type': 'application/json'}, signal: AbortSignal.timeout(22000),
        body: JSON.stringify({...attempt, token, retry: previouslyUncertain}),
      });
      const reply = await response.json();
      if (response.ok && reply.status === 'received' && Number.isSafeInteger(reply.number) && reply.number > 0) {
        // The source repository is private, so the reader gets the number without a link.
        done = true;
        attempt = undefined;
        try { sessionStorage.removeItem(draftKey()); } catch {}
        status.textContent = t('Feedback received. Submission #', '의견을 접수했습니다. 접수 번호 #') + reply.number;
      } else if (response.status === 422 && reply.status === 'not_sent' && reply.reason === 'location') {
        const fromOlderRevision = attempt.revision !== revision;
        attempt = undefined;
        consent.checked = false;
        if (fromOlderRevision) {
          quoted = currentSelection?.quote || '';
          passage = currentSelection?.passage || '';
          showQuote();
        }
        status.textContent = fromOlderRevision
          ? t('The earlier draft was not sent. Review the current passage before submitting.', '이전 초안은 전송되지 않았습니다. 현재 문단을 확인한 뒤 제출해 주세요.')
          : t('Nothing was sent. Reload the chapter to update the passage location. Your draft is saved.', '전송되지 않았습니다. 초안은 저장되었습니다. 장을 새로고침해 문단 위치를 갱신하세요.');
      } else if (!previouslyUncertain && (reply.status === 'not_sent' || reply.status === 'blocked')) {
        attempt = undefined;
        status.textContent = response.status === 429
          ? t('Nothing was sent. The submission limit was reached. Try again later.', '전송되지 않았습니다. 접수 한도에 도달했습니다. 나중에 다시 시도해 주세요.')
          : t('Nothing was sent. Your draft is saved. Verify and try again.', '전송되지 않았습니다. 초안이 저장되었습니다. 제출 확인 후 다시 시도해 주세요.');
      } else {
        // 409 conflict, 503 unknown and any other reply during a recheck stay unsettled.
        status.textContent = pendingMessage;
      }
    } catch {
      status.textContent = pendingMessage;
    } finally {
      busy = false;
      update();
      if (widget !== undefined) window.turnstile.reset(widget);
    }
  }

  subject.addEventListener('input', update);
  message.addEventListener('input', update);
  consent.addEventListener('change', update);
  select.addEventListener('change', () => { quoted = ''; passage = ''; showQuote(); update(); });
  copyButton.addEventListener('click', async () => {
    if (await copyText(draft().body)) status.textContent = t('Draft copied.', '초안을 복사했습니다.');
  });
  handoff?.addEventListener('click', () => destination.send(draft()));
  form.addEventListener('submit', async event => {
    event.preventDefault();
    if (submit.disabled) return;
    if (intake) await sendToIntake();
    else await destination.send(draft());
  });
  for (const b of dialog.querySelectorAll('.cancel, .dismiss')) b.addEventListener('click', () => { if (!busy) dialog.close(); });
  dialog.addEventListener('cancel', event => { if (busy) event.preventDefault(); });
  dialog.addEventListener('close', () => focusOrigin?.focus?.({preventScroll: true}));
  for (const compose of panel.querySelectorAll('[data-compose]')) {
    compose.addEventListener('click', () => open(undefined, compose.dataset.compose));
  }

  // Selecting text in a passage, or choosing a passage, offers a link and a draft.
  const menu = document.createElement('div');
  menu.className = 'passage-menu';
  menu.hidden = true;
  menu.setAttribute('role', 'group');
  menu.setAttribute('aria-label', t('Selected passage', '선택한 문단'));
  const button = label => Object.assign(document.createElement('button'), {type: 'button', textContent: label});
  const copyLink = button(t('Copy passage link', '문단 링크 복사'));
  const ask = button(t('Ask a question', '질문하기'));
  const propose = button(t('Suggest a correction', '정정 제안'));
  const close = button(t('Close', '닫기'));
  menu.append(copyLink, ask, propose, close);
  const announcer = document.createElement('div');
  announcer.className = 'passage-status';
  announcer.setAttribute('role', 'status');
  document.body.append(menu, announcer);
  let selected = null, trigger = null, timer;
  function announce(text) {
    clearTimeout(timer);
    announcer.textContent = text;
    timer = setTimeout(() => { announcer.textContent = ''; }, 5000);
  }
  function hide() {
    menu.hidden = true;
    if (trigger?.isConnected) trigger.focus({preventScroll: true});
    trigger = null;
  }
  const blockOf = node => (node?.nodeType === Node.ELEMENT_NODE ? node : node?.parentElement)?.closest('[data-passage]');
  function sectionOf(block) {
    let found = sections[0];
    for (const h of sections) {
      if (h.compareDocumentPosition(block) & Node.DOCUMENT_POSITION_FOLLOWING) found = h;
    }
    return found;
  }
  function quoteOf(fragment) {
    for (const br of fragment.querySelectorAll('br')) br.replaceWith('\n');
    for (const hover of fragment.querySelectorAll('.hover-info')) hover.remove();
    // KaTeX renders each formula three times (MathML, its TeX annotation and HTML); quote the TeX once.
    for (const math of fragment.querySelectorAll('.katex')) {
      const tex = math.querySelector('annotation[encoding="application/x-tex"]');
      math.replaceWith(tex ? tex.textContent : (math.querySelector('.katex-html') || math).textContent);
    }
    return fragment.textContent.trim();
  }
  function choose(block, quote) {
    selected = {section: sectionOf(block).id, passage: block.id, quote};
    menu.hidden = false;
  }
  copyLink.addEventListener('click', async () => {
    if (await copyText(passageURL(selected.passage))) { hide(); announce(t('Passage link copied.', '문단 링크를 복사했습니다.')); }
  });
  propose.addEventListener('click', () => { const chosen = selected; hide(); open(chosen, 'correction'); });
  ask.addEventListener('click', () => { const chosen = selected; hide(); open(chosen, 'question'); });
  close.addEventListener('click', hide);
  document.addEventListener('selectionchange', () => {
    const selection = getSelection();
    if (!selection.rangeCount || selection.isCollapsed) {
      if (!trigger && !menu.matches(':focus-within, :hover')) menu.hidden = true;
      return;
    }
    const range = selection.getRangeAt(0);
    const block = blockOf(range.startContainer);
    if (!block || !blockOf(range.endContainer) || !main.contains(block)) return;
    const quote = quoteOf(range.cloneContents());
    if (quote) { trigger = null; choose(block, quote); }
  });

  // A picker works with a tap or the keyboard when selecting text is awkward.
  const picker = panel.querySelector('.passage-picker');
  const blocks = [...main.querySelectorAll('[data-passage]')];
  let picking = false;
  function stopPicking() {
    picking = false;
    main.classList.remove('picking-passage');
    for (const block of blocks) block.removeAttribute('tabindex');
  }
  picker.addEventListener('click', () => {
    picking = true;
    main.classList.add('picking-passage');
    for (const block of blocks) block.tabIndex = 0;
    blocks[0]?.focus();
    announce(t('Choose a passage. Use Tab and Enter, or tap a paragraph. Escape cancels.',
               '문단을 누르거나 Tab으로 이동해 Enter를 누르세요. Esc로 취소합니다.'));
  });
  function pick(event) {
    if (!picking || (event.type === 'keydown' && event.key !== 'Enter' && event.key !== ' ')) return;
    const block = blockOf(event.target);
    if (!block) return;
    event.preventDefault();
    stopPicking();
    block.tabIndex = -1;
    trigger = block;
    choose(block, quoteOf(block.cloneNode(true)));
    copyLink.focus({preventScroll: true});
  }
  main.addEventListener('click', pick, true);
  main.addEventListener('keydown', pick);
  document.addEventListener('keydown', event => {
    if (event.key !== 'Escape') return;
    if (picking) { stopPicking(); announcer.textContent = ''; picker.focus(); }
    if (!menu.hidden) hide();
  });
  panel.querySelector('.feedback-actions').hidden = false;
  panel.querySelector('.feedback-script-off')?.remove();
})();
