// Highlight and scroll to targeted Lean declarations in static lean/*.html pages.
(() => {
  const codeEl = document.querySelector<HTMLElement>('main pre code');
  if (!codeEl) return;
  const code: HTMLElement = codeEl;

  const badge = document.querySelector<HTMLElement>('.lean-target-badge');
  const reducedMotion = Boolean(
    window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches,
  );

  function highlightTarget(smooth: boolean): void {
    for (const active of code.querySelectorAll('.lean-target-active')) {
      active.classList.remove('lean-target-active');
    }
    let id = '';
    try {
      id = decodeURIComponent(location.hash.replace(/^#/, ''));
    } catch {
      id = '';
    }
    if (!id) {
      if (badge) {
        badge.hidden = true;
        badge.textContent = '';
      }
      return;
    }
    const target = document.getElementById(id);
    if (!target || !code.contains(target)) {
      if (badge) {
        badge.hidden = true;
        badge.textContent = '';
      }
      return;
    }
    target.classList.add('lean-target-active');
    if (!target.hasAttribute('tabindex')) {
      target.tabIndex = -1;
    }
    if (badge) {
      badge.textContent = '#' + id;
      badge.hidden = false;
    }
    if (typeof target.scrollIntoView === 'function') {
      target.scrollIntoView({
        block: 'center',
        behavior: smooth && !reducedMotion ? 'smooth' : 'auto',
      });
    }
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', () => highlightTarget(false));
  } else {
    highlightTarget(false);
  }
  window.addEventListener('hashchange', () => highlightTarget(true));
})();
