"""Recompute the code, stack traces and error payloads that chapter 5 states.

The translation G, the right-to-left variant, the machine and a right-first evaluator are modelled here
in plain Python, independently of the Lean modules, and each value the manuscript prints is required
literally. The last checks run a selected family of small expressions over several stacks to test Theorem 5.2, its
corollary (no stack underflow from generated code) and the claim that rightFirst agrees on successes.
"""
import itertools

from redesign_calc import Mat, add, compact, ev, fmt_shape, require, walk, cancel

A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
B = Mat(2, 3, lambda i, j: 1)
D = Mat(3, 1, lambda i, j: 2 - i)
RHO_A = {"x": A, "y": D}
RHO_D = {"x": D, "y": D}


def compile_(e):
    tag = e[0]
    if tag == "lit":
        return [("push", e[1])]
    if tag == "var":
        return [("load", e[1])]
    if tag == "T":
        return compile_(e[1]) + [("transpose", None)]
    return compile_(e[1]) + compile_(e[2]) + [("add", None)]


def right_first(e):
    tag = e[0]
    if tag == "T":
        return right_first(e[1]) + [("transpose", None)]
    if tag == "+":
        return right_first(e[2]) + right_first(e[1]) + [("add", None)]
    return compile_(e)


def run(rho, code, stack):
    """Execute with the stack written top first; return (trace, result)."""
    stack = list(stack)
    trace = [list(stack)]
    for op, arg in code:
        if op == "load":
            stack.insert(0, rho[arg])
        elif op == "push":
            stack.insert(0, arg)
        elif op == "transpose":
            if not stack:
                return trace, ("underflow", 1)
            stack[0] = stack[0].t()
        else:
            if len(stack) < 2:
                return trace, ("underflow", 2)
            right, left = stack[0], stack[1]
            status, value = add(left, right)
            if status == "error":
                return trace, ("eval", value)
            stack = [value] + stack[2:]
        trace.append(list(stack))
    return trace, ("ok", stack)


def ev_right(rho, e):
    """2장 evalRight: the right operand is evaluated first; the mismatch still lists the left shape first."""
    tag = e[0]
    if tag in ("lit", "var"):
        return ev(rho, e)
    if tag == "T":
        r = ev_right(rho, e[1])
        return ("ok", r[1].t()) if r[0] == "ok" else r
    right = ev_right(rho, e[2])
    if right[0] == "error":
        return right
    left = ev_right(rho, e[1])
    return left if left[0] == "error" else add(left[1], right[1])


def same(m, n):
    return m.shape() == n.shape() and m.data == n.data


def same_stack(s, t):
    return len(s) == len(t) and all(same(m, n) for m, n in zip(s, t))


def promise(rho, e, stack):
    """Right-hand side of Theorem 5.2."""
    status, value = ev(rho, e)
    return ("ok", [value] + list(stack)) if status == "ok" else ("eval", value)


def agrees(result, expected):
    if result[0] != expected[0]:
        return False
    return same_stack(result[1], expected[1]) if result[0] == "ok" else result == expected


def mm(pair):
    return f"mismatch}}({fmt_shape(pair[0])},\\,{fmt_shape(pair[1])})"


def show_code(code):
    names = {id(B): "B"}
    parts = []
    for op, arg in code:
        if op == "load":
            parts.append(f"\\mathrm{{load}}\\ {arg}")
        elif op == "push":
            parts.append(f"\\mathrm{{push}}\\ {names[id(arg)]}")
        else:
            parts.append(f"\\mathrm{{{op}}}")
    return "[" + ",\\ ".join(parts) + "]"


def numbers(source):
    claims = []

    def need(text, why):
        claims.append((text, why))

    x, y, lit_b = ("var", "x"), ("var", "y"), ("lit", B)
    total = ("+", x, lit_b)
    big_e = ("T", ("T", total))
    folded = walk(cancel, big_e)
    assert folded == total
    code_e, code_opt = compile_(big_e), compile_(folded)
    assert len(code_e) == 5 and len(code_opt) == 3
    need(show_code(code_e), "G(E), five instructions")
    need(show_code(code_opt), "G(opt E), three instructions")

    S = ev(RHO_A, total)[1]
    TS, TA = S.t(), A.t()
    for matrix, label in ((A, "A"), (B, "B"), (D, "D"), (S, "S"), (TS, "τ(S)")):
        need(matrix.rows_text(), label)
    need(compact(TS), "τ(S) in the hand run")
    need(compact(TA), "τ(A) in rightFirst")
    labels = {id(A): "A", id(B): "B", id(D): "D"}

    def name(m):
        if id(m) in labels:
            return labels[id(m)]
        for known, label in ((S, "S"), (TS, "τ(S)"), (TA, "τ(A)")):
            if same(m, known):
                return label
        raise AssertionError(m.data)

    def printed(stack):
        return "[" + ",".join(name(m) for m in stack) + "]"

    # §5.1 hand run: x = A, start [D], k = [transpose]
    trace, result = run(RHO_A, code_opt + [("transpose", None)], [D])
    assert result[0] == "ok" and [printed(s) for s in trace] == ["[D]", "[A,D]", "[B,A,D]", "[S,D]", "[τ(S),D]"]
    trace_e, result_e = run(RHO_A, code_e + [("transpose", None)], [D])
    assert [printed(s) for s in trace_e] == ["[D]", "[A,D]", "[B,A,D]", "[S,D]", "[τ(S),D]", "[S,D]", "[τ(S),D]"]
    assert same_stack(result[1], result_e[1])
    for stack in trace[1:]:
        need(printed(stack), "stack in the §5.1 hand run")
    # x = D: fails at add with the source's first error
    trace_d, result_d = run(RHO_D, code_opt + [("transpose", None)], [D])
    first_error = ev(RHO_D, big_e)[1]
    assert result_d == ("eval", first_error) == ("eval", ((3, 1), (2, 3)))
    assert [printed(s) for s in trace_d] == ["[D]", "[D,D]", "[B,D,D]"]
    need("[D,D]", "x = D after load")
    need("[B,D,D]", "x = D after push")
    need(mm(first_error), "first error of E on ρ_D")

    # §5.2 nested = B + (x + B)
    nested = ("+", lit_b, total)
    trace_n, result_n = run(RHO_A, compile_(nested), [])
    assert [printed(s) for s in trace_n[1:-1]] == ["[B]", "[A,B]", "[B,A,B]", "[S,B]"]
    for stack in trace_n[1:-1]:
        need(printed(stack), "stack in the nested run")
    status, sum_bs = add(B, S)
    assert status == "ok" and same_stack(result_n[1], [sum_bs])
    need(compact(sum_bs), "B + S")
    assert run(RHO_D, compile_(nested), [])[1] == ("eval", ((3, 1), (2, 3))) == ("eval", ev(RHO_D, nested)[1])

    # §5.4 three calls
    calls = [(RHO_A, [D], [("transpose", None)]), (RHO_A, [], [("add", None)]), (RHO_D, [], [("add", None)])]
    outcomes = []
    for rho, stack, k in calls:
        _, out = run(rho, code_opt + k, stack)
        _, out_e = run(rho, code_e + k, stack)
        assert agrees(out, out_e)
        outcomes.append(out)
    assert outcomes[0][0] == "ok" and [printed(outcomes[0][1])] == ["[τ(S),D]"]
    assert outcomes[1] == ("underflow", 2)
    assert outcomes[2] == ("eval", ((3, 1), (2, 3)))
    need("stackUnderflow}(2)", "second call")
    need("\\mathrm{eval}(\\mathrm{mismatch}(3×1,\\,2×3))", "third call")

    # §5.5 competing = (x+y) + (T(x)+y) on ρ_A
    competing = ("+", ("+", x, y), ("+", ("T", x), y))
    source_error = ev(RHO_A, competing)
    assert source_error == ("error", ((2, 3), (3, 1)))
    trace_c, out_c = run(RHO_A, compile_(competing), [])
    assert out_c == ("eval", source_error[1]) and [printed(s) for s in trace_c] == ["[]", "[A]", "[D,A]"]
    need("[D,A]", "compile competing before the first add")
    trace_r, out_r = run(RHO_A, right_first(competing), [])
    assert out_r == ("eval", ((3, 1), (3, 2)))
    assert [printed(s) for s in trace_r] == ["[]", "[D]", "[A,D]", "[τ(A),D]"]
    for stack in trace_r[1:]:
        need(printed(stack), "rightFirst stack")
    right_eval = ev_right(RHO_A, competing)
    assert right_eval == ("error", ((3, 2), (3, 1)))
    cells = {
        "left sum, source order": add(A, D)[1],
        "left sum, reversed": add(D, A)[1],
        "right sum, source order": add(TA, D)[1],
        "right sum, reversed": add(D, TA)[1],
    }
    assert cells["left sum, source order"] == source_error[1]
    assert cells["right sum, source order"] == right_eval[1]
    assert cells["right sum, reversed"] == out_r[1]
    for why, pair in cells.items():
        need(mm(pair), f"§5.5 table: {why}")
    # one addition: x + B on ρ_D shows only the operand order
    assert run(RHO_D, compile_(total), [])[1] == ("eval", ((3, 1), (2, 3)))
    assert run(RHO_D, right_first(total), [])[1] == ("eval", ((2, 3), (3, 1)))
    need(mm(((2, 3), (3, 1))), "rightFirst on x + B")
    need(show_code(right_first(total)),
         "rightFirst code of x + B")

    # §5.6 boundary statements
    assert run(RHO_D, [("transpose", None)] + code_opt + [("add", None)], [])[1] == ("underflow", 1)
    _, prepared = run(RHO_D, [("push", B)] + code_opt + [("add", None)], [])
    assert prepared == ("eval", ((3, 1), (2, 3)))
    _, prepared_a = run(RHO_A, [("push", B)] + code_opt + [("add", None)], [])
    assert prepared_a[0] == "ok" and same_stack(prepared_a[1], [sum_bs])
    need("stackUnderflow}(1)", "preparation code fails first")

    # Theorem 5.2, its corollary and rightFirst on successes, on a selected family: five leaves, their
    # transposes, every sum of two of those ten, and the transpose of each sum (210 expressions), in five
    # environments and three stacks (3,150 runs). This is a test, not a proof; generality is the Lean theorem.
    zero = Mat(0, 3, lambda i, j: 0)
    leaves = [x, y, lit_b, ("lit", D), ("lit", zero)]
    level1 = leaves + [("T", leaf) for leaf in leaves]
    exprs = level1 + [("+", l, r) for l, r in itertools.product(level1, repeat=2)]
    exprs += [("T", e) for e in exprs[len(level1):]]
    stacks = [[], [D], [A, B]]
    envs = [RHO_A, RHO_D, {"x": B, "y": A}, {"x": TA, "y": D}, {"x": zero, "y": zero}]
    checked = 0
    for e, rho, stack in itertools.product(exprs, envs, stacks):
        _, out = run(rho, compile_(e), stack)
        assert agrees(out, promise(rho, e, stack)), (e, out)
        assert out[0] != "underflow"
        if ev(rho, e)[0] == "ok":
            _, rf = run(rho, right_first(e), stack)
            assert agrees(rf, out)
        _, folded_out = run(rho, compile_(walk(cancel, e)) + [("add", None)], stack)
        _, plain_out = run(rho, compile_(e) + [("add", None)], stack)
        assert agrees(folded_out, plain_out)
        checked += 1
    assert checked == len(exprs) * len(envs) * len(stacks)
    return require(source, claims)
