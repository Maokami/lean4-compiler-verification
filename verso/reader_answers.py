"""Plain-text projections shared by static builds and trusted Pages notices."""
import re
import unicodedata


def disposition(record):
    value = record.get('disposition')
    return 'no-change' if value == 'no_change' else value


PUBLIC_FIELDS = {'public_question', 'answer_ko', 'answer_en'}


def validate_question(record, *, required=False):
    """Legacy reviews and non-public decisions have no question projection."""
    present = PUBLIC_FIELDS & record.keys()
    if not present and not required:
        return
    if missing := PUBLIC_FIELDS - present:
        raise ValueError(f'Missing public reader fields: {sorted(missing)}')
    question = record['public_question']
    if not isinstance(question, dict) or disposition(record) not in ('change', 'no-change'):
        raise ValueError('Only resolved Issues can have a public_question')
    if not re.fullmatch(r'[0-9a-f]{64}', str(question.get('note_hash', ''))):
        raise ValueError('Missing or invalid public_question.note_hash')
    if 'pr' in question and (type(question['pr']) is not int or question['pr'] <= 0):
        raise ValueError('Invalid public_question.pr')
    for key, limit in (('title', 120), ('excerpt', 240), ('quote', 500)):
        if key == 'quote' and key not in question:
            continue
        check_text(question.get(key), limit, key)
    for key in ('answer_ko', 'answer_en'):
        answer = record.get(key)
        check_text(answer, 1600, key)
        if (answer == record.get('reason_ko') or not 2 <= len(re.findall(r'[.!?。！？]+(?=\s|$)', answer)) <= 4
                or re.search(r'@|https?://|<!--|\]\(', answer, re.I)):
            raise ValueError(f'{key} must be a separate plain-text explanation in 2–4 sentences')


def check_text(value, limit, key):
    if (not isinstance(value, str) or not value.strip() or len(value) > limit
            or any(unicodedata.category(ch) in ('Cc', 'Cf') for ch in value)):
        raise ValueError(f'Invalid reader text in {key}')


def answer_text(record, ko):
    return record['answer_ko' if ko else 'answer_en']
