// Reader questions and the chapter thread on GitHub Discussions, as in the PL and DT textbooks.
//
// verso/build_site.py adds <details class="discussion-panel"> to the chapter's
// "Questions and feedback" panel only when the DISCUSSIONS_* variables are set.
// The panel's data attributes configure this script:
//   data-chapter                  two-digit chapter number
//   data-repo                     https://github.com/OWNER/NAME
//   data-english-title            English chapter title; both editions share one thread
//   data-discussion-repo-id       repository node ID, for giscus
//   data-question-category-id     node ID of the "Q&A" category (reader questions)
//   data-discussion-category      name of the chapter thread category
//   data-discussion-category-id   node ID of that category
// Nothing leaves the page until the reader opens the panel: then the script lists the
// chapter's questions with the anonymous REST API and loads the giscus thread.
(() => {
  const panel = document.querySelector('.reader-feedback');
  const details = panel?.querySelector('.discussion-panel');
  if (!details) return;
  const korean = panel.dataset.edition === 'ko';
  const t = (en, ko) => korean ? ko : en;
  const {chapter, repo, englishTitle, discussionRepoId, questionCategoryId,
         discussionCategory, discussionCategoryId} = panel.dataset;
  const tag = '[Chapter ' + chapter + ']';
  const api = repo.replace('https://github.com/', 'https://api.github.com/repos/');
  const feed = details.querySelector('.question-feed');
  const refresh = details.querySelector('.refresh-questions');
  const help = details.querySelector('.discussion-help');

  // A question belongs to this chapter by its "[Chapter NN]" title or its "Chapter: NN" line.
  function isChapterQuestion(q) {
    if (q.category?.node_id !== questionCategoryId) return false;
    const field = /^Chapter:\s*(\d{1,2})\s*$/im.exec(q.body || '');
    return field ? Number(field[1]) === Number(chapter) : q.title.startsWith(tag);
  }
  const shortTitle = q => q.title.startsWith(tag) ? q.title.slice(tag.length).trim() || q.title : q.title;

  let request = 0;
  async function loadQuestions() {
    const current = ++request;
    refresh.hidden = false;
    refresh.disabled = true;
    feed.setAttribute('aria-busy', 'true');
    if (!feed.textContent) feed.textContent = t('Loading questions…', '질문을 불러오는 중…');
    try {
      const questions = [];
      for (let page = 1; questions.length < 6 && page <= 3; page++) {
        const response = await fetch(api + '/discussions?per_page=100&sort=updated&direction=desc&page=' + page);
        if (!response.ok) throw new Error(String(response.status));
        const items = await response.json();
        if (current !== request) return;
        questions.push(...items.filter(isChapterQuestion));
        if (items.length < 100) break;
      }
      const list = document.createElement('ul');
      for (const q of questions.slice(0, 6)) {
        const item = document.createElement('li');
        const link = Object.assign(document.createElement('a'),
          {href: q.html_url, textContent: shortTitle(q), target: '_blank', rel: 'noopener noreferrer'});
        const status = document.createElement('small');
        status.textContent = q.answer_chosen_at ? t('Answered', '답변 완료')
          : korean ? '답글 ' + q.comments + '개' : q.comments === 1 ? '1 reply' : q.comments + ' replies';
        item.append(link, ' ', status);
        list.append(item);
      }
      if (list.children.length) feed.replaceChildren(list);
      else feed.textContent = t('No questions for this chapter yet.', '아직 이 장의 질문이 없다.');
    } catch {
      if (current === request) {
        feed.textContent = t('Questions could not be loaded. Try Refresh or open All chapter questions.',
                             '질문을 불러오지 못했다. 새로고침하거나 이 장의 질문 전체를 연다.');
      }
    } finally {
      if (current === request) {
        refresh.disabled = false;
        feed.setAttribute('aria-busy', 'false');
      }
    }
  }

  function loadThread() {
    const script = document.createElement('script');
    script.src = 'https://giscus.app/client.js';
    script.crossOrigin = 'anonymous';
    script.async = true;
    Object.assign(script.dataset, {
      repo: new URL(repo).pathname.slice(1), repoId: discussionRepoId,
      category: discussionCategory, categoryId: discussionCategoryId,
      mapping: 'specific', term: 'Chapter ' + chapter + ' · ' + englishTitle, strict: '1',
      reactionsEnabled: '0', inputPosition: 'top', theme: 'light', lang: korean ? 'ko' : 'en',
    });
    script.onerror = () => help.append(t(' The comments could not load. Use the GitHub link.',
                                          ' 댓글 창을 불러오지 못했다. GitHub 링크를 이용한다.'));
    details.querySelector('.giscus').append(script);
  }

  refresh.addEventListener('click', loadQuestions);
  let started = false;
  details.addEventListener('toggle', () => {
    if (!details.open || started) return;
    started = true;
    loadQuestions();
    loadThread();
  });
})();
