"""Review one chapter with a loopback llama.cpp server and retain source evidence."""
import argparse
import hashlib
import json
import re
import subprocess
from datetime import datetime
from itertools import groupby
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
MODEL = "Qwen3-4B-Q4_K_M"
GUIDANCE = """Audit the selected bilingual Lean exercise. Numbered lines are source data.
Find at most one demonstrable error in the directions, translation, proof or answer.
Check copy commands against the actual exercises filename and the other language first.
Learner starters intentionally differ from answers; that alone is never an error.
Return {"findings":[]} if there is no provable error. For an actual error cite the
number of the incorrect line (evidence) and a different supporting line (corroboration).
before must be the exact incorrect substring in evidence. proposal must be its exact
replacement substring copied from corroboration. Do not paraphrase either substring.
verification must explain how to test that specific correction. /no_think"""
CHAPTERS = tuple(f"{n:02}" for n in range(1, 7))


def chapter_sources(chapter):
    files = sorted((ROOT / f"pilot/Chapter{chapter}").glob("*.lean"))
    for folder in ("book", "hints", "exercises", "answers", "checks"):
        files.extend(sorted((ROOT / "pilot" / folder / chapter).glob("*")))
    lines = []
    for path in files:
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if line.strip():
                lines.append((str(path.relative_to(ROOT)), number, line))
    return lines


def exercise_packet(lines, exercise):
    packet: list[tuple[str, int, str]] = []
    for path, group in groupby(lines, key=lambda entry: entry[0]):
        if Path(path).stem == exercise:
            packet.extend(group)
        elif path.endswith(".html"):
            active = False
            for entry in group:
                marker = re.search(r' id="(?:hint-)?(C[0-9]+-[A-Z]+)"', entry[2])
                if marker:
                    active = marker[1] == exercise
                elif "<h2" in entry[2]:
                    active = False
                if active:
                    packet.append(entry)
    return packet


def review(lines):
    sections = []
    for path, group in groupby(enumerate(lines, 1), key=lambda pair: pair[1][0]):
        sections.append(path)
        sections.extend(f"{i}. {entry[2]}" for i, entry in group)
    source = "\n".join(sections)
    location = {"type": "integer", "minimum": 1, "maximum": len(lines)}
    literal = {"type": "string"}
    fields = {"evidence": location, "corroboration": location, "before": literal,
              "proposal": literal, "verification": literal}
    finding = {"type": "object", "properties": fields, "required": list(fields),
               "additionalProperties": False}
    schema = {"type": "object", "properties": {"findings": {"type": "array",
              "maxItems": 1, "items": finding}}, "required": ["findings"],
              "additionalProperties": False}
    payload = {"model": MODEL, "temperature": 0, "seed": 105, "max_tokens": 512,
               "messages": [{"role": "system", "content": GUIDANCE},
                            {"role": "user", "content": source}],
               "chat_template_kwargs": {"enable_thinking": False},
               "response_format": {"type": "json_schema", "json_schema": {
                   "name": "chapter_review", "schema": schema}}}
    request = Request("http://127.0.0.1:18085/v1/chat/completions",
                      data=json.dumps(payload).encode(), headers={"Content-Type": "application/json"})
    with urlopen(request, timeout=3600) as response:
        choice = json.load(response)["choices"][0]
    if choice["finish_reason"] != "stop":
        raise ValueError("incomplete inference")
    findings = json.loads(choice["message"]["content"])["findings"]
    if not isinstance(findings, list) or len(findings) > 1:
        raise ValueError("expected zero or one finding")
    for item in findings:
        for field in ("before", "proposal", "verification"):
            if not isinstance(item.get(field), str) or not item[field].strip():
                raise ValueError(f"missing {field}")
        for key in ("evidence", "corroboration"):
            index = item[key]
            if type(index) is not int or not 1 <= index <= len(lines):
                raise ValueError("citation outside exercise")
            path, line, quote = lines[index - 1]
            item[key] = {"path": path, "line": line, "quote": quote}
        target = item["evidence"]["quote"]
        witness = item["corroboration"]["quote"]
        before, after = item["before"], item["proposal"]
        if (target.strip() == witness.strip() or before == after
                or before not in target or after not in witness):
            raise ValueError("citations do not support the proposed edit")
    return findings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--chapter", choices=CHAPTERS)
    selection.add_argument("--scheduled-at", help="original workflow run created_at, UTC")
    parser.add_argument("--exercise", help="manual exercise ID, defaults to first in chapter")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--key", action="store_true")
    output.add_argument("--selection", action="store_true", help="write GitHub job outputs")
    args = parser.parse_args()
    week = 0
    chapter = args.chapter
    if args.scheduled_at:
        created = datetime.strptime(args.scheduled_at, "%Y-%m-%dT%H:%M:%SZ")
        week = created.date().toordinal() // 7
        chapter = CHAPTERS[week % len(CHAPTERS)]
    lines = chapter_sources(chapter)
    exercises = sorted({Path(path).stem for path, _, _ in lines if path.startswith("pilot/exercises/")})
    if not exercises or (args.exercise and (args.scheduled_at or args.exercise not in exercises)):
        parser.error("choose an exercise in the selected manual chapter")
    exercise = args.exercise or exercises[(week // len(CHAPTERS)) % len(exercises)]
    packet = exercise_packet(lines, exercise)
    digest = hashlib.sha256(json.dumps(packet).encode())
    for path in ("tools/review_chapter.py", ".github/workflows/maintenance.yml"):
        digest.update((ROOT / path).read_bytes())
    key = f"review-{chapter}-{exercise}-{digest.hexdigest()}"
    if args.selection:
        print(f"key={key}\nchapter={chapter}\nexercise={exercise}")
        return
    if args.key:
        print(key)
        return
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    findings = review(packet)
    report = {"chapter": chapter, "exercise": exercise, "sha": sha, "model": MODEL,
              "key": key, "status": "needs_human_review" if findings else "no_findings",
              "findings": findings}
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
