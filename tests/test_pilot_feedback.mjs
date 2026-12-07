import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';
import { join } from 'node:path';
import freshPreview from './preview.cjs';

const preview = freshPreview();

const scriptPath = fileURLToPath(new URL('../tools/feedback.js', import.meta.url));
const correction = 'https://github.com/Maokami/lean4-compiler-verification/issues/new?template=correction.md';

function renderedPage(filename) {
    return readFileSync(join(preview, filename), 'utf8');
}

function openChapter(lang, clipboard) {
    const page = renderedPage(`chapter01-${lang}.html`);
    assert.ok(page.includes(correction), 'The chapter must open the private correction template');
    const script = page.match(/<script>([\s\S]*?)<\/script>/)?.[1];
    assert.ok(script, 'The portable chapter must embed the feedback script');
    const listeners = new Map();
    const fields = {
        location: { value: '  C01-PROBE  ' },
        feedback: { value: '    #check Nat  \n\n전치 & shapes  \n' },
        revision: { value: ' e5937134 ' },
    };
    const form = {
        dataset: { source: `book/chapters/01/${lang}.html` },
        elements: { namedItem: (name) => fields[name] },
        hidden: true,
        addEventListener: (type, listener) => listeners.set(type, listener),
    };
    const draft = { hidden: true };
    const body = { value: '' };
    const status = { textContent: '', dataset: { copied: 'copied', manual: 'manual', empty: 'empty' } };
    const direct = { hidden: false };
    const elements = {
        '#feedback-form': form,
        '#feedback-draft': draft,
        '#feedback-body': body,
        '#feedback-status': status,
        '#feedback-direct': direct,
    };
    vm.runInNewContext(script, {
        document: { querySelector: (selector) => elements[selector] },
        navigator: { clipboard },
    }, { filename: scriptPath });
    assert.equal(form.hidden, false);
    assert.equal(direct.hidden, true);
    return {
        fields, draft, body, status,
        submit: () => {
            let prevented = false;
            const result = listeners.get('submit')({ preventDefault: () => { prevented = true; } });
            assert.equal(prevented, true);
            return result;
        },
        edit: () => listeners.get('input')(),
    };
}

test('only student chapters include the private feedback panel', () => {
    for (const chapter of ['01', '02', '03', '04', '05', '06']) {
        for (const lang of ['ko', 'en']) {
            const suffix = `${chapter}-${lang}.html`;
            const student = renderedPage(`chapter${suffix}`);
            assert.ok(student.includes('id="feedback-form"') && student.includes(correction), suffix);
            for (const kind of ['hints', 'solutions']) {
                const filename = kind + suffix;
                assert.doesNotMatch(renderedPage(filename), /href="#feedback"|id="feedback(?:-form)?"|issues\/new\?template=correction\.md/,
                    filename);
            }
        }
    }
});

for (const lang of ['ko', 'en']) {
    test(`copies the ${lang} draft with chapter context and retains it for GitHub`, async () => {
        const writes = [];
        const page = openChapter(lang, { writeText: async (text) => writes.push(text) });
        await page.submit();
        assert.equal(page.draft.hidden, false);
        assert.equal(page.status.textContent, 'copied');
        const expected = [
            '## 본문 위치', '', `book/chapters/01/${lang}.html`, 'C01-PROBE', '',
            '## 수정 제안과 근거', '', '    #check Nat  \n\n전치 & shapes  \n', '',
            '## 확인한 커밋', '', 'e5937134',
        ].join('\n');
        assert.equal(page.body.value, expected);
        assert.deepEqual(writes, [expected]);
    });
}

test('clipboard rejection keeps the body available and retry copies the same text', async () => {
    let writes = 0;
    const page = openChapter('ko', {
        writeText: async () => {
            if (++writes === 1) throw new Error('Clipboard denied');
        },
    });
    await page.submit();
    assert.equal(page.status.textContent, 'manual');
    assert.equal(page.draft.hidden, false);
    const firstBody = page.body.value;
    await page.submit();
    assert.equal(page.status.textContent, 'copied');
    assert.equal(page.body.value, firstBody);
    assert.equal(writes, 2);
});

test('missing clipboard leaves a manually copyable body and allows optional fields to be blank', async () => {
    const page = openChapter('en', undefined);
    page.fields.location.value = '';
    page.fields.revision.value = '';
    await page.submit();
    assert.equal(page.status.textContent, 'manual');
    assert.equal(page.draft.hidden, false);
    assert.match(page.body.value, /book\/chapters\/01\/en\.html\n\n## 수정 제안과 근거/);
    assert.match(page.body.value, /## 확인한 커밋\n\n—$/);
});

test('editing hides a stale draft and whitespace does not get copied', async () => {
    let writes = 0;
    const page = openChapter('en', { writeText: async () => { writes++; } });
    await page.submit();
    page.fields.feedback.value = ' \n ';
    page.edit();
    assert.equal(page.draft.hidden, true);
    assert.equal(page.status.textContent, '');
    await page.submit();
    assert.equal(page.status.textContent, 'empty');
    assert.equal(writes, 1);
});

test('a clipboard result for a previous edit does not overwrite the current status', async () => {
    let finishCopy;
    const page = openChapter('en', { writeText: () => new Promise((resolve) => { finishCopy = resolve; }) });
    const copying = page.submit();
    page.fields.feedback.value = 'second version';
    page.edit();
    finishCopy();
    await copying;
    assert.equal(page.draft.hidden, true);
    assert.equal(page.status.textContent, '');
});
