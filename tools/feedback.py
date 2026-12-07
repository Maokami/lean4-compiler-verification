"""Render the private correction-issue handoff in a portable chapter."""

from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ISSUES = "https://github.com/Maokami/lean4-compiler-verification/issues"

FEEDBACK_STYLE = """#feedback { margin-top: 2rem }
#feedback input, #feedback textarea { display: block; box-sizing: border-box;
width: 100%; padding: .5rem; font: inherit }
#feedback textarea { resize: vertical }
#feedback button, #feedback summary { min-height: 2.75rem; font: inherit }
#feedback button { padding: .25rem .75rem }
"""

STRINGS = {
    "ko": {
        "heading": "교재 의견",
        "location": "본문 위치 (선택, 예: 절 제목이나 과제 ID)",
        "feedback": "수정 제안 또는 질문과 근거",
        "revision": "확인한 커밋 (아는 경우)",
        "copy": "이슈 본문 복사",
        "draft": "복사할 이슈 본문",
        "empty": "의견을 입력해 주세요.",
        "copied": "초안을 복사했습니다. GitHub 양식에 붙여넣어 주세요.",
        "manual": "자동 복사에 실패했습니다. 아래 본문을 직접 복사하거나 다시 시도하세요.",
        "handoff": "GitHub 교정 양식 열기 (새 탭)",
        "instruction": "GitHub 양식에 제목을 쓰고 복사한 초안을 본문에 붙여넣으세요. 로그인이나 등록에 문제가 생기면 이 탭에 남은 초안으로 다시 시도하세요.",
        "direct": "GitHub 양식에서 제목과 본문을 직접 작성하세요.",
        "submit": "기존 저장소 접근 권한이 있는 GitHub 계정으로 양식을 연 뒤 Create issue를 눌러 등록하세요. GitHub가 이슈 번호를 표시하면 접수된 것입니다.",
        "check": "등록 여부가 확실하지 않으면 먼저 이슈 목록을 확인하세요.",
        "issue_list": "비공개 이슈 목록 (새 탭)",
    },
    "en": {
        "heading": "Textbook feedback",
        "location": "Location (optional, e.g. section title or exercise ID)",
        "feedback": "Correction or question, with supporting details",
        "revision": "Commit you checked (if known)",
        "copy": "Copy issue body",
        "draft": "Issue body to copy",
        "empty": "Enter your feedback.",
        "copied": "Draft copied. Paste it into the GitHub form.",
        "manual": "Automatic copy failed. Copy the body below manually or try again.",
        "handoff": "Open GitHub correction form (new tab)",
        "instruction": "Add a title to the GitHub form and paste your copied draft into the body. If sign-in or filing fails, use the draft in this tab to retry.",
        "direct": "Write the title and body directly in the GitHub form.",
        "submit": "Open the form with a GitHub account that already has repository access and select Create issue to file it. GitHub displays the issue number when it is filed.",
        "check": "If you are unsure whether GitHub filed it, check the issue list first.",
        "issue_list": "Private issue list (new tab)",
    },
}


PUBLIC_STRINGS = {
    "ko": {
        "copy": "의견 초안 복사", "draft": "의견 초안", "copied": "초안을 복사했습니다.",
        "instruction": "나중에 사용할 수 있도록 초안을 저장하세요.",
        "direct": "초안을 만들려면 JavaScript를 켜세요.",
        "destination": "의견 제출 페이지 열기",
    },
    "en": {
        "copy": "Copy feedback draft", "draft": "Feedback draft", "copied": "Draft copied.",
        "instruction": "Save a copy of your draft for later.",
        "direct": "Enable JavaScript to prepare a feedback draft.",
        "destination": "Open the feedback submission page",
    },
}


def feedback_panel(filename, lang, *, public=False, destination=None):
    labels = {key: escape(value) for key, value in STRINGS[lang].items()}
    script = (ROOT / "feedback.js").read_text(encoding="utf-8")
    jump = f'<p><a href="#feedback">{labels["heading"]}</a></p>'
    if public:
        labels.update(PUBLIC_STRINGS[lang])
        handoff = ""
        if destination:
            handoff = (f'\n<p><a href="{escape(destination)}" target="_blank" '
                       f'rel="noopener noreferrer">{labels["destination"]}</a></p>')
    else:
        handoff = """
<p><a href="{issues}/new?template=correction.md" target="_blank" rel="noopener noreferrer">{handoff}</a></p>
<p>{submit}</p>
<p>{check} <a href="{issues}" target="_blank" rel="noopener noreferrer">{issue_list}</a></p>""".format(
            issues=ISSUES, **labels,
        )
    panel = """<details id="feedback">
<summary>{heading}</summary>
<form id="feedback-form" data-source="book/chapters/{chapter}/{language}.html" hidden>
<p><label>{location}<input name="location" maxlength="300"></label></p>
<p><label>{feedback}<textarea name="feedback" rows="5" required></textarea></label></p>
<p><label>{revision}<input name="revision" maxlength="64"></label></p>
<button type="submit">{copy}</button>
<p id="feedback-status" role="status" data-copied="{copied}" data-manual="{manual}" data-empty="{empty}"></p>
<p id="feedback-draft" hidden><label>{draft}<textarea id="feedback-body" rows="8" readonly></textarea></label></p>
<p>{instruction}</p>
</form>
<p id="feedback-direct">{direct}</p>{handoff_html}
</details>
<script>{script}</script>""".format(
        chapter=escape(filename[7:9]), language=escape(lang), handoff_html=handoff, script=script, **labels,
    )
    return jump, panel
