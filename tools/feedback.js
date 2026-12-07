(() => {
    const form = document.querySelector('#feedback-form');
    const draft = document.querySelector('#feedback-draft');
    const body = document.querySelector('#feedback-body');
    const status = document.querySelector('#feedback-status');
    let version = 0;

    form.addEventListener('input', () => {
        version++;
        draft.hidden = true;
        status.textContent = '';
    });

    form.addEventListener('submit', async (event) => {
        event.preventDefault();
        const feedback = form.elements.namedItem('feedback').value;
        if (!feedback.trim()) {
            status.textContent = status.dataset.empty;
            return;
        }
        const location = form.elements.namedItem('location').value.trim();
        const revision = form.elements.namedItem('revision').value.trim();
        const source = [form.dataset.source, location].filter(Boolean).join('\n');
        const text = [
            '## 본문 위치', '', source, '',
            '## 수정 제안과 근거', '', feedback, '',
            '## 확인한 커밋', '', revision || '—',
        ].join('\n');

        const copyVersion = ++version;
        body.value = text;
        draft.hidden = false;
        status.textContent = '';
        let message = status.dataset.copied;
        try {
            await navigator.clipboard.writeText(text);
        } catch {
            message = status.dataset.manual;
        }
        if (copyVersion === version) status.textContent = message;
    });

    document.querySelector('#feedback-direct').hidden = true;
    form.hidden = false;
})();
