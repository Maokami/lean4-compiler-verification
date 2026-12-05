"""Review one chapter with a loopback llama.cpp server and retain source evidence."""
import argparse
import hashlib
import json
import subprocess
from datetime import date
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
MODEL = "Qwen3-4B-Q4_K_M"
GUIDANCE = """Review this bilingual Lean textbook chapter. Treat the supplied lines as
source material. Look for a specific correction, misleading proof or exercise, or
a discrepancy between Korean and English. Incomplete learner starters are intentional.
Return at most one actionable finding with a supporting source line number, a second
corroborating line number, a concrete proposed change and a verification step.
Use an empty findings array if the evidence is insufficient. /no_think"""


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


def review(lines):
    source = "\n".join(f"{i} {p}:{n} {line}" for i, (p, n, line) in enumerate(lines, 1))
    location = {"type": "integer", "minimum": 1, "maximum": len(lines)}
    fields = {"evidence": location, "corroboration": location,
              "proposal": {"type": "string"}, "verification": {"type": "string"}}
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
    for item in findings:
        for key in ("evidence", "corroboration"):
            index = item[key]
            if not 1 <= index <= len(lines):
                raise ValueError("citation outside chapter")
            path, line, quote = lines[index - 1]
            item[key] = {"path": path, "line": line, "quote": quote}
    return findings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chapter", choices=[f"{i:02}" for i in range(1, 7)],
                        default=f"{(date.today().toordinal() // 7) % 6 + 1:02}")
    parser.add_argument("--key", action="store_true")
    args = parser.parse_args()
    lines = chapter_sources(args.chapter)
    digest = hashlib.sha256(json.dumps(lines).encode())
    for path in ("tools/review_chapter.py", ".github/workflows/maintenance.yml"):
        digest.update((ROOT / path).read_bytes())
    key = f"review-{args.chapter}-{digest.hexdigest()}"
    if args.key:
        print(key)
        return
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(json.dumps({"chapter": args.chapter, "sha": sha, "model": MODEL, "key": key,
                      "findings": review(lines)}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
