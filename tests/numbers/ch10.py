"""Recompute the simulation traces and printed observations in Chapter 10."""

from calc import Mat, fmt_shape, require
from ch06 import execute


def numbers(source):
    a = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    b = Mat(2, 3, lambda i, j: 1)
    d = Mat(3, 1, lambda i, j: 2 - i)

    unopt_code = [
        ("load", None), ("push", b), ("add", None),
        ("transpose", None), ("transpose", None),
    ]
    cont = [("transpose", None)]
    printed_code = ["load x", "push B", "add", "transpose", "transpose", "transpose"]

    trace_a, (status_a, stack_a) = execute(unopt_code + cont, a, [d])
    assert status_a == "ok" and len(stack_a) == 2 and stack_a[1] is d
    s_mat = trace_a[3][0]
    ts_mat = trace_a[4][0]
    tts_mat = trace_a[5][0]
    assert tts_mat.shape() == s_mat.shape() and tts_mat.data == s_mat.data

    names = {
        id(a): "A", id(b): "B", id(d): "D",
        id(s_mat): "S", id(ts_mat): "τ(S)", id(tts_mat): "S",
    }
    claims = [
        (f"$A$와 $B$는 {fmt_shape(a.shape())}, $D$는 {fmt_shape(d.shape())}",
         "the input shapes of the simulation trace"),
        (f"$S=A+B$는 {fmt_shape(s_mat.shape())}이며 두 행은 "
         f"${str([list(r) for r in s_mat.data][0]).replace(' ', '')}$과 "
         f"${str([list(r) for r in s_mat.data][1]).replace(' ', '')}$",
         "the shape and rows of S"),
    ]
    for step in range(6):
        remaining = "[" + ", ".join(printed_code[step:]) + "]"
        contents = "[" + ", ".join(names[id(m)] for m in trace_a[step]) + "]"
        claims.append((f"{step} | {remaining} | {contents}",
                       f"row {step} of the simulation trace"))

    opt_code = [("load", None), ("push", b), ("add", None)]
    _, (status_opt, stack_opt) = execute(opt_code + cont, a, [d])
    assert status_opt == "ok" and len(stack_opt) == 2 and stack_opt[1] is d
    obs_ok = [(m.shape(), [list(r) for r in m.data]) for m in stack_opt]
    claims.append((f"Observation.ok {obs_ok}",
                   "the printed stack after optimized bigE plus transpose under ρA"))

    trace_d, (status_d, pair_d) = execute(unopt_code + cont, d, [d])
    assert status_d == "mismatch" and trace_d == [[d], [d, d], [b, d, d]]
    left, right = pair_d
    claims.extend([
        (f"1걸음이 $D$를 읽어 $[D,D]$를, 2걸음이 $B$를 넣어 $[B,D,D]$를",
         "the failure trace stacks under ρD"),
        (f"$D$({fmt_shape(left)})와 $B$({fmt_shape(right)})",
         "the mismatched operand shapes under ρD"),
        ("Observation.error (Chapter06.VMError.eval (Chapter02.EvalError.shapeMismatch "
         f"{left} {right}))",
         "the printed error payload under ρD"),
    ])

    ta = a.t()
    assert a.rows == 2 and ta.rows == 3
    claims.append((f"$A$는 {a.rows}행이고 $τ(A)$는 {ta.rows}행",
                   "the row count contrast in the FlipStep counterexample"))

    return require(source, claims)
