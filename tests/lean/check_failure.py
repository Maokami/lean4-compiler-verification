"""Rebuild the pages and verify that failed candidates cannot replace them."""
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_chapter01_release import check_chapter01_submissions
from check_chapter02_release import check_chapter02_submissions
from check_chapter03_release import check_chapter03_submissions
from check_chapter04_release import check_chapter04_submissions
from check_chapter05_release import check_chapter05_submissions
from check_chapter06_release import check_chapter06_submissions

from workspace import copy_workspace


def contents(directory):
    return {p.name: p.read_bytes() for p in directory.iterdir()}


def check_mutation(path, mutated, reason, *, proof=True, chapter=None):
    original = path.read_text()
    assert mutated != original
    path.write_text(mutated)
    try:
        commands = [["lake", "build"]] if proof else []
        builder = build if chapter is None else [*build[:-1], "--chapter", chapter, "--out"]
        commands.extend([*builder, target] for target in [candidate, fresh])
        for command in commands:
            run = subprocess.run(command, cwd=copy, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode == 0 or not all(msg in run.stdout for msg in reason):
                raise RuntimeError(f"unexpected result for {command}\n{run.stdout}")
        assert before == contents(candidate)
        assert not fresh.exists()
        print(f"Blocked {path.relative_to(copy.parent)}: {', '.join(reason)}; candidate preserved.")
    finally:
        path.write_text(original)


with TemporaryDirectory() as tmp:
    copy = copy_workspace(Path(tmp))
    candidate = Path(tmp) / "candidate"
    fresh = Path(tmp) / "fresh"
    build = [sys.executable, "../tools/build_book.py", "--out"]
    (copy / "MyExercise.lean").write_text("axiom readerDraft : False\n")
    check_chapter01_submissions(copy)
    check_chapter02_submissions(copy)
    check_chapter03_submissions(copy)
    check_chapter04_submissions(copy)
    check_chapter05_submissions(copy)
    check_chapter06_submissions(copy)
    subprocess.run([*build, candidate], cwd=copy, check=True)
    before = contents(candidate)
    subprocess.run([*build, fresh], cwd=copy, check=True)
    assert before == contents(fresh)
    shutil.rmtree(fresh)
    repeat = subprocess.run([*build, candidate], cwd=copy, text=True, capture_output=True)
    assert repeat.returncode != 0 and "choose a fresh output directory" in repeat.stderr
    assert contents(candidate) == before and not fresh.exists()

    calc = copy.parent / "book/answers/01/C01-CALC.lean"
    check_mutation(calc, calc.read_text().replace("[[2, 1, 0]]", "[[0, 1, 2]]"),
                   ["The prediction in closedResult is incorrect."], proof=False)
    first_run = copy / "Chapter01/Start.lean"
    check_mutation(first_run, first_run.read_text().replace("#eval view sample", "#eval view column"),
                   ["unexpected counterexample output from Chapter01/Start.lean"], proof=False)

    trace = copy.parent / "book/answers/02/C02-TRACE.lean"
    check_mutation(trace, trace.read_text().replace("(.var \"x\") (.var \"y\")",
                                                   "(.var \"y\") (.var \"x\")"),
                   ["practiceTree: check"], proof=False)
    check_mutation(trace, trace.read_text().replace("[[-4, 2]", "[[-2, 2]"),
                   ["traceA: check"], proof=False)
    run = copy / "Chapter02/Start.lean"
    check_mutation(run, run.read_text().replace("#eval results changedX", "#eval results firstEnv"),
                   ["unexpected counterexample output from Chapter02/Start.lean"], proof=False)
    tensor = copy / "Chapter02/Core.lean"
    check_mutation(tensor, tensor.read_text().replace(
        "    else .error (.shapeMismatch (shape left) (shape right))",
        "    else .ok left"),
        ["C02-PROBE FAIL", "colPrediction: check"], proof=False)
    check_mutation(tensor, tensor.read_text().replace(
        "right.entry (Fin.cast hr i) (Fin.cast hc j)", "left.entry i j"),
        ["unexpected counterexample output from Chapter02/Start.lean"], proof=False)

    page = copy.parent / "book/chapters/02/en.html"
    check_mutation(page, page.read_text().replace("{{eval}}", ""),
                   ["incomplete or inconsistent chapter references"], proof=False)

    wrap = copy.parent / "book/answers/03/C03-WRAP.lean"
    check_mutation(wrap, wrap.read_text().replace("rw [ihLeft, ihRight]", "rw [ihRight]"),
                   ["C03-WRAP FAIL", "unsolved goals"], proof=False)
    probe = copy.parent / "book/answers/03/C03-PROBE.lean"
    check_mutation(probe, probe.read_text().replace(".shapeMismatch (3, 2) (2, 2)",
                                                  ".shapeMismatch (2, 2) (3, 2)"),
                   ["C03-PROBE FAIL", "badShapePrediction: check"], proof=False)
    rebuild = copy / "Chapter03/Core.lean"
    check_mutation(rebuild, rebuild.read_text().replace(".add l r => .add (rebuild l) (rebuild r)",
                                                      ".add l _ => .add (rebuild l) (rebuild l)"),
                   ["Chapter03/Start.lean", "ihRight"], proof=False)
    start = copy / "Chapter03/Start.lean"
    check_mutation(start, start.read_text().replace("#eval compareCandidates column",
                                                   "#eval compareCandidates (transpose sample)"),
                   ["unexpected counterexample output from Chapter03/Start.lean"], proof=False)
    page = copy.parent / "book/chapters/03/en.html"
    check_mutation(page, page.read_text().replace("{{eval_rebuild}}", ""),
                   ["incomplete or inconsistent chapter references"], proof=False)

    complete = copy / "Chapter04/Complete.lean"
    source = complete.read_text()
    identity = source.replace("| .trans inner => inner", "| .trans inner => .trans (.trans inner)")
    proof_start = identity.index("  | trans inner =>")
    proof_end = identity.index("\n\ntheorem walk_value", proof_start)
    identity = identity[:proof_start] + "  | trans inner => rfl" + identity[proof_end:]
    laws = identity.split("theorem single_shape", 1)[0] + "end Chapter04\n"
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=copy, input=laws,
                   text=True, check=True)
    check_mutation(complete, identity, ["walk cancelPair probe.trans =", "walk cancelPair nested ="])
    check_mutation(complete, source.replace("| child => .trans child", "| child => child"),
                   ["Chapter04/Complete.lean", "Tactic `rfl` failed"])
    literal = copy.parent / "book/answers/04/C04-LITERAL.lean"
    check_mutation(literal, literal.read_text().replace("  | .lit m => .lit (transpose m)\n", ""),
                   ["C04-LITERAL FAIL", "produce a literal node"], proof=False)
    start = copy / "Chapter04/Start.lean"
    check_mutation(start, start.read_text().replace("#eval trial sample",
                   "#eval trial symmetric"), ["unexpected counterexample output from Chapter04/Start.lean"],
                   proof=False)
    vm = copy / "Chapter05/Core.lean"
    check_mutation(vm, vm.read_text().replace("addMatrices left right", "addMatrices right left"),
                   ["unexpected counterexample output from Chapter05/Start.lean"], proof=False, chapter="05")
    check_mutation(vm, vm.read_text().replace("right :: left :: rest", "right :: left :: _")
                   .replace("return sum :: rest", "return [sum]"),
                   ["unexpected counterexample output from Chapter05/Start.lean"], proof=False, chapter="05")
    transfer = copy.parent / "book/answers/05/C05-TRANSFER.lean"
    check_mutation(transfer, transfer.read_text().replace(", .transpose", ""),
                   ["C05-TRANSFER FAIL", "prepare: check"], proof=False)
    page = copy.parent / "book/chapters/05/en.html"
    check_mutation(page, page.read_text().replace("{{run_append}}", ""),
                   ["incomplete or inconsistent chapter references"], proof=False)
    check_mutation(page, page.read_text().replace('href="hints05-en.html#hint-C05-TRANSFER"', 'href="#missing"'),
                   ["broken internal link in chapter 05 (en)"], proof=False)
    for name, declaration in [("Chapter04.lean", "example : False := by sorry"),
                              ("Chapter06.lean", "axiom undetected : False")]:
        exercise = copy / name
        check_mutation(exercise, exercise.read_text() + declaration + "\n",
                       [f"unfinished proof or axiom in {name}"], proof=False)
    duplicate = "\nnamespace Chapter04.Start\n\ndef walk_value := 0\n\nend Chapter04.Start\n"
    check_mutation(start, start.read_text() + duplicate,
                   ["ambiguous declaration 04.walk_value"], proof=False)
    compiler = copy / "Chapter06/Core.lean"
    check_mutation(compiler, compiler.read_text().replace("compile l ++ compile r", "compile r ++ compile l"),
                   ["Chapter06/Core.lean", "failed"], chapter="06")
    page = copy.parent / "book/chapters/06/en.html"
    check_mutation(page, page.read_text().replace("{{optimized_correct}}", ""),
                   ["incomplete or inconsistent chapter references"], proof=False, chapter="06")
