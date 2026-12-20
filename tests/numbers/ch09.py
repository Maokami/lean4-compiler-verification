"""Recompute the stacks and error observations in Chapter 9."""

from calc import Mat, fmt_shape, require
from ch06 import execute


def numbers(source):
    a = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    b = Mat(2, 3, lambda i, j: 1)
    d = Mat(3, 1, lambda i, j: 2 - i)
    code = [("load", None), ("push", b), ("add", None)]
    printed_code = ["load x", "push B", "add"]
    successful_trace, (status, stack) = execute(code, a, [d])
    assert status == "ok" and len(stack) == 2 and stack[1] is d
    total = stack[0]
    names = {id(m): name for m, name in ((a, "A"), (b, "B"), (d, "D"), (total, "S"))}

    claims = [(f"$A$와 $B$는 {fmt_shape(a.shape())}이고 $D$는 {fmt_shape(d.shape())}",
               "the input shapes of the hand trace")]
    for count, intermediate in enumerate(successful_trace):
        remaining = "[" + ", ".join(printed_code[count:]) + "]"
        contents = "[" + ", ".join(names[id(m)] for m in intermediate) + "]"
        claims.append((f"{count} | {remaining} | {contents}", "a row of the successful trace"))

    failure_trace, (status, pair) = execute(code, d, [])
    assert status == "mismatch" and failure_trace == [[], [d], [b, d]]
    left, right = pair
    claims.extend([
        ("Load 뒤에는 $[D]$, Push 뒤에는 $[B,D]$", "the two stacks before failure"),
        (f"왼쪽 {fmt_shape(left)}과 오른쪽 {fmt_shape(right)}", "the first and second error shapes"),
        ("Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch "
         f"{left} {right}))", "the printed error payload"),
    ])

    rows = [list(row) for row in total.data]
    assert len(rows) == 2
    claims.append((f"모양은 {fmt_shape(total.shape())}이고 두 행은 "
                   f"${str(rows[0]).replace(' ', '')}$과 ${str(rows[1]).replace(' ', '')}$",
                   "the sum entries named in the prose"))
    observations = [(m.shape(), [list(row) for row in m.data]) for m in stack]
    claims.append((f"Observation.ok {observations}", "the two printed matrices"))

    for instruction, arity in (("transpose", 1), ("add", 2)):
        assert execute([(instruction, None)], a, [])[1] == ("underflow", arity)
        claims.append((f"stackUnderflow}}({arity})", f"the {instruction} underflow rule"))
    return require(source, claims)
