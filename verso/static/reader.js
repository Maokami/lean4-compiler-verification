// Verso links to directory indexes. Browsers require the filename on file: URLs.
if (location.protocol === 'file:') {
  document.addEventListener('DOMContentLoaded', () => {
    for (const link of document.querySelectorAll('a[href]')) {
      const url = new URL(link.href);
      if (url.protocol === 'file:' && url.pathname.endsWith('/')) {
        url.pathname += 'index.html';
        link.href = url.href;
      }
    }
  });
}

// Verso's mobile drawer uses a label and a hidden checkbox.
(() => {
  const toggle = document.getElementById('toggle-toc-click');
  const checkbox = document.getElementById('toggle-toc');
  if (!toggle || !checkbox) return;
  toggle.tabIndex = 0;
  toggle.setAttribute('role', 'button');
  toggle.setAttribute('aria-label', document.documentElement.lang === 'ko' ? '차례' : 'Table of contents');
  toggle.setAttribute('aria-controls', 'toc');
  const sync = () => toggle.setAttribute('aria-expanded', String(checkbox.checked));
  sync();
  checkbox.addEventListener('change', sync);
  toggle.addEventListener('keydown', event => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      toggle.click();
    }
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && checkbox.checked && toggle.getClientRects().length) {
      toggle.click();
      toggle.focus();
    }
  });
})();

// Chapter pages: keep the reader's place across editions, open folded hints and the
// folded Solutions section that a link points into, and print them expanded.
(() => {
  if (!document.querySelector('main [data-passage]')) return;
  const korean = document.documentElement.lang === 'ko';
  const alternate = document.querySelector('a.edition-link');
  function updateAlternate() {
    // The Korean contents page lists chapter rows by ID, so keep its own fragment.
    if (!alternate || alternate.pathname.endsWith('/ko/index.html')) return;
    const url = new URL(alternate.href);
    url.hash = location.hash;
    alternate.href = url.href;
  }
  updateAlternate();
  window.addEventListener('hashchange', updateAlternate);
  // hashchange is queued after navigation; a quick click could still carry the old place.
  alternate?.addEventListener('click', updateAlternate);
  const hints = [...document.querySelectorAll('main .chapter-appendix, main details.reading-detail')];
  function reveal(hash) {
    let id;
    try { id = decodeURIComponent(hash.slice(1)); } catch { return; }
    if (!id) return;
    let target = document.getElementById(id);
    if (!target && id.includes('-p-')) {
      // The passage text changed; open its section instead.
      const section = document.getElementById(id.split('-p-')[0]);
      if (section) {
        target = section;
        let notice = document.querySelector('.passage-moved');
        if (!notice) {
          notice = document.createElement('p');
          notice.className = 'passage-moved';
          notice.setAttribute('role', 'status');
        }
        notice.textContent = korean
          ? '문단이 변경되어 해당 절의 처음으로 이동했습니다.'
          : 'This passage has changed. The link opens its section.';
        section.after(notice);
        section.scrollIntoView();
      }
    }
    if (target?.closest('details')) {
      for (let details = target.closest('details'); details; details = details.parentElement.closest('details')) {
        details.open = true;
      }
      target.scrollIntoView();
    }
  }
  reveal(location.hash);
  window.addEventListener('hashchange', () => reveal(location.hash));
  document.addEventListener('click', event => {
    const a = event.target.closest('a[href]');
    if (!a) return;
    const url = new URL(a.href);
    if (url.pathname === location.pathname && url.origin === location.origin && url.hash === location.hash) reveal(url.hash);
  });
  let closed = [];
  window.addEventListener('beforeprint', () => {
    closed = hints.filter(d => !d.open);
    closed.forEach(d => { d.open = true; });
  });
  window.addEventListener('afterprint', () => closed.forEach(d => { d.open = false; }));
})();
