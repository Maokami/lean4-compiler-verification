"""Check one learner submission from pilot/ using the pinned Lean toolchain."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def exercise_ids(chapter):
    return sorted(path.stem for path in (ROOT / "checks" / chapter).glob("*.lean"))


def lean_messages(output):
    for line in output.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            yield {"data": line}
            continue
        yield message if isinstance(message, dict) and "data" in message else {"data": line}


def print_messages(messages, filename, offset):
    for message in messages:
        position = message.get("pos")
        if position:
            print(f"{filename}:{position['line'] - offset}:{position['column']}: "
                  f"{message['severity']}: {message['data']}")
        else:
            print(message["data"])


def check(check_path, submission):
    exercise = check_path.stem
    source = submission.read_text(encoding="utf-8-sig").rstrip("\n")
    checks = check_path.read_text(encoding="utf-8")
    # Load the trusted workshop module even when a submission omits its own import.
    header = ""
    if checks.startswith("import "):
        header, _, checks = checks.partition("\n")
        header += "\n"
    offset = header.count("\n")
    checks_start = source.count("\n") + 3
    audits = {}
    for line, command in enumerate(checks.splitlines(), start=checks_start + offset):
        match = re.fullmatch(r"#print axioms (\w+)", command)
        if match:
            audits[line] = match[1]
    with tempfile.TemporaryDirectory() as work:
        combined = Path(work) / "Submission.lean"
        combined.write_text(header + source + "\n\n" + checks, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", "--json", "-E", "hasSorry", str(combined)],
            cwd=ROOT, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    messages = list(lean_messages(result.stdout))
    if result.returncode:
        print(f"{exercise} FAIL ({submission}; line {checks_start} onwards belongs to the checks)")
        print_messages(messages, submission.name, offset)
        return 1

    for line, name in audits.items():
        # Only use messages at the fixed check command, even if the reader prints the same report.
        reports = [m["data"] for m in messages
                   if m.get("severity") == "information"
                   and (m.get("pos") or {}).get("line") == line
                   and m.get("fileName") == str(combined)]
        if reports == [f"'{name}' does not depend on any axioms"]:
            continue
        match = re.fullmatch(rf"'{name}' depends on axioms: \[(.*)\]", reports[0]) if len(reports) == 1 else None
        if not match or not set(match[1].split(", ")) <= ALLOWED_AXIOMS:
            print(f"{exercise} FAIL (unapproved or missing axiom report for {name})")
            print_messages(messages, submission.name, offset)
            return 1

    print(f"{exercise} PASS")
    return 0


def main(chapter=None):
    paths = (ROOT / "checks").glob(f"{chapter or '*'}/C*.lean")
    exercises = {path.stem: path for path in sorted(paths)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exercise", choices=exercises)
    parser.add_argument("submission", type=Path)
    args = parser.parse_args()
    try:
        raise SystemExit(check(exercises[args.exercise], args.submission))
    except OSError as error:
        parser.exit(1, f"{args.exercise} FAIL ({error})\n")


if __name__ == "__main__":
    main()
