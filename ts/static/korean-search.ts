(async () => {
  type PassageEntry = [chapter: string, href: string, text: string];

  const term = new URLSearchParams(location.search).get('q')?.trim();
  if (!term) return;
  const panel = document.getElementById('book-search');
  if (!panel) return;
  panel.hidden = false;
  const input = document.querySelector<HTMLInputElement>('.korean-search input');
  if (input) input.value = term;
  const heading = document.createElement('h2');
  heading.textContent = '검색 결과';
  const status = document.createElement('p');
  status.setAttribute('role', 'status');
  status.textContent = '검색 중…';
  panel.append(heading, status);
  panel.scrollIntoView();
  const words = term.toLocaleLowerCase().split(/\s+/);
  try {
    const response = await fetch('ko/search-passages.json');
    if (!response.ok) throw new Error();
    const passages = (await response.json()) as PassageEntry[];
    const list = document.createElement('ol');
    for (const [chapter, href, text] of passages) {
      const searchable = (chapter + ' ' + text).toLocaleLowerCase();
      if (!words.every((word) => searchable.includes(word))) continue;
      const start = Math.max(0, text.toLocaleLowerCase().indexOf(words[0]) - 30);
      const excerpt =
        (start ? '…' : '') +
        text.slice(start, start + 100) +
        (start + 100 < text.length ? '…' : '');
      const item = document.createElement('li');
      const link = document.createElement('a');
      link.href = href;
      link.textContent = chapter + ' · ' + excerpt;
      item.append(link);
      list.append(item);
    }
    status.textContent = list.childElementCount
      ? '찾은 문단 ' + list.childElementCount + '개'
      : '게시된 한국어 장에서 일치하는 문단을 찾지 못했습니다.';
    panel.append(list);
  } catch {
    status.textContent = '검색 자료를 불러오지 못했습니다. 잠시 후 다시 검색해 주세요.';
  }
  const english = document.createElement('a');
  english.href = 'search/?' + new URLSearchParams({ q: term }).toString();
  english.textContent = '영어판 전체에서 검색';
  panel.append(english);
})();
