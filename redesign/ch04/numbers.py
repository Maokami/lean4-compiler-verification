"""Recompute the hand traces and error payloads in chapter 4."""

from redesign_calc import Mat, add, fmt_shape, require


def execute(code, x, initial):
    """Run the manuscript's concrete instructions, storing the top at the end."""
    stack = list(reversed(initial))
    trace = [initial]
    for op, literal in code:
        needed = {"load": 0, "push": 0, "transpose": 1, "add": 2}[op]
        if len(stack) < needed:
            return trace, ("underflow", needed)
        match op:
            case "load":
                stack.append(x)
            case "push":
                stack.append(literal)
            case "transpose":
                stack.append(stack.pop().t())
            case "add":
                right = stack.pop()
                status, value = add(stack.pop(), right)
                if status == "error":
                    return trace, ("mismatch", value)
                stack.append(value)
        trace.append(list(reversed(stack)))
    return trace, ("ok", trace[-1])


def numbers(source):
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    load, push = ("load", None), ("push", B)
    plus, trans = ("add", None), ("transpose", None)
    folded = [load, push, plus]
    original = [*folded, trans, trans]
    short = [load, plus]
    swapped = [push, load, plus]

    trace, (status, result) = execute(original, A, [D])
    assert status == "ok" and len(result) == 2 and result[1] is D
    S, TS = trace[3][0], trace[4][0]
    assert result[0].data == S.data and result[0].shape() == S.shape()
    _, (status, extra) = execute([*folded, plus], A, [B])
    assert status == "ok" and len(extra) == 1

    claims = [(matrix.rows_text(), label) for matrix, label in
              ((A, "A"), (B, "B"), (D, "D"), (S, "S"), (TS, "transposed S"), (extra[0], "B + S"))]
    labels = {id(m): label for m, label in ((A, "A"), (B, "B"), (D, "D"), (S, "S"), (TS, "τ(S)"))}
    for stack in trace[1:-1]:
        printed = "[" + ",".join(labels[id(matrix)] for matrix in stack) + "]"
        claims.append((printed, "intermediate stack in the original execution"))

    trace_d, (status, mismatch) = execute(original, D, [])
    assert status == "mismatch" and trace_d == [[], [D], [B, D]]
    assert execute(folded, D, [A])[1] == ("mismatch", mismatch)
    assert execute([*folded, plus], D, [])[1] == ("mismatch", mismatch)
    assert execute([*folded, plus], A, [D])[1] == ("mismatch", mismatch)
    assert execute(swapped, A, [])[1][1][0].data == S.data
    status, reverse_mismatch = execute(swapped, D, [])[1]
    assert status == "mismatch" and reverse_mismatch == mismatch[::-1]
    assert execute([plus], A, [D, B, A])[1] == ("mismatch", reverse_mismatch)
    status, cols_mismatch = execute([plus], A, [TS, D])[1]
    assert status == "mismatch" and cols_mismatch[0][0] == cols_mismatch[1][0]
    for left, right in (mismatch, reverse_mismatch, cols_mismatch):
        error = f"mismatch}}({fmt_shape(left)},\\,{fmt_shape(right)})"
        claims.append((error, "ordered shapes in a shape mismatch"))

    for code in (short, [plus, push], [*folded, plus]):
        assert execute(code, A, [])[1] == ("underflow", 2)
    assert execute(short, A, [B])[1][1][0].data == S.data
    assert execute([], A, [D, A])[1] == ("ok", [D, A])
    assert execute([trans], A, [])[1] == ("underflow", 1)
    claims.extend((f"stackUnderflow}}({arity})", "operand count in an underflow") for arity in (1, 2))
    return require(source, claims)
