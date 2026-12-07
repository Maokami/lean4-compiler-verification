"""Add addressable passages to Verso's chapter HTML, before adding reader controls.

A passage is a paragraph or a preformatted block (shell commands and Lean output)
inside a tagged section. Its ID is the section tag, ``-p-`` and the first twelve
hex digits of the SHA-256 of its text, so a link keeps working as long as the
passage text and its section stay the same. The Korean edition copies the IDs of
the aligned English passages, so a link opens the same passage in both editions.
"""
import hashlib
from html import unescape
import re

# Verso emits paragraphs and preformatted blocks as complete p/pre elements.
ELEMENT = re.compile(r'<h[1-3]\b[^>]*\bid="(?P<section>[^"]+)"[^>]*>|'
                     r'<(?P<tag>p|pre)(?P<attrs>\s[^>]*|)>(?P<body>.*?)</(?P=tag)>', re.S)


def passage_text(body):
    return ' '.join(unescape(re.sub(r'<[^>]+>', '', body)).split())


def address_passages(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.index('</main>', start)
    section = None
    counts = {}

    def address(match):
        nonlocal section
        if match['section']:
            section = match['section']
            return match[0]
        if not section or re.search(r'\bid="', match['attrs']):
            return match[0]
        text = passage_text(match['body'])
        if not text:
            return match[0]
        base = f'{section}-p-{hashlib.sha256(text.encode()).hexdigest()[:12]}'
        counts[base] = count = counts.get(base, 0) + 1
        anchor = base if count == 1 else f'{base}-{count}'
        return f'<{match["tag"]} id="{anchor}" data-passage' + match[0][len(match['tag']) + 1:]

    return page[:start] + ELEMENT.sub(address, page[start:end]) + page[end:]
