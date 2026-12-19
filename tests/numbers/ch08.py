"""Recompute the shapes, judgments and error payloads that chapter 8 states.

Shape inference, the two shape environments and a left-first error-reporting checker are modelled
here in plain Python, independently of the Lean modules, and each value the manuscript prints is
required literally. The last checks run a selected family of small expressions over environments
that fit their shape environments to test Theorems 8.6 and 8.7 (safety and completeness) and
Theorem 8.9 (opt keeps shapes). This is a test, not a proof; generality is the Lean theorems.
"""
import itertools

from calc import Mat, add, cancel, ev, fmt_shape, require, walk

A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
B = Mat(2, 3, lambda i, j: 1)
D = Mat(3, 1, lambda i, j: 2 - i)
RHO_A = {"x": A, "y": D}
RHO_D = {"x": D, "y": D}
GAMMA_A = {"x": (2, 3), "y": (3, 1)}
GAMMA_D = {"x": (3, 1), "y": (3, 1)}


def shape_of(gamma, e):
    """Definition 8.1: a shape, or None when an addition meets two different shapes."""
    tag = e[0]
    if tag == "lit":
        return e[1].shape()
    if tag == "var":
        return gamma[e[1]]
    if tag == "T":
        s = shape_of(gamma, e[1])
        return None if s is None else (s[1], s[0])
    p, q = shape_of(gamma, e[1]), shape_of(gamma, e[2])
    return p if p is not None and p == q else None


def check_first(gamma, e, left_first=True):
    """§8.7.1: the checker that reports the mismatch pair, children in the given order."""
    tag = e[0]
    if tag in ("lit", "var"):
        return ("ok", shape_of(gamma, e))
    if tag == "T":
        r = check_first(gamma, e[1], left_first)
        return ("ok", (r[1][1], r[1][0])) if r[0] == "ok" else r
    first, second = (e[1], e[2]) if left_first else (e[2], e[1])
    a = check_first(gamma, first, left_first)
    if a[0] == "error":
        return a
    b = check_first(gamma, second, left_first)
    if b[0] == "error":
        return b
    p, q = (a[1], b[1]) if left_first else (b[1], a[1])
    return ("ok", p) if p == q else ("error", (p, q))


def mm(pair):
    return f"mismatch}}({fmt_shape(pair[0])},\\,{fmt_shape(pair[1])})"


def opt(e):
    return walk(cancel, e)


def numbers(source):
    claims = []

    def need(text, why):
        claims.append((text, why))

    x, y, lit_b = ("var", "x"), ("var", "y"), ("lit", B)
    total = ("+", x, lit_b)
    big = ("T", ("T", total))
    rows = [("x", x), ("⟨B⟩", lit_b), ("x+⟨B⟩", total), ("T(x+⟨B⟩)", ("T", total)), ("E", big)]

    # §8.1: the environments and the table of every subexpression of E
    assert {n: m.shape() for n, m in RHO_A.items()} == GAMMA_A
    assert {n: m.shape() for n, m in RHO_D.items()} == GAMMA_D
    need("$Γ_A$는 $x$에 2×3을, 다른 모든 이름에 3×1을 준다", "Γ_A")
    need("$Γ_D$는 모든 이름에 3×1을 준다", "Γ_D")
    need(f"$A$와 $B$는 {fmt_shape(A.shape())}, $D$는 {fmt_shape(D.shape())}", "shapes of A, B, D")
    assert shape_of(GAMMA_D, total) is None
    for label, e in rows:
        sa, sd = shape_of(GAMMA_A, e), shape_of(GAMMA_D, e)
        if sd is None and e == total:
            cell_d = f"없음, {fmt_shape(GAMMA_D['x'])} ≠ {fmt_shape(B.shape())}이므로"
        else:
            cell_d = "없음" if sd is None else fmt_shape(sd)
        need(f"${label}$ | {fmt_shape(sa)} | {cell_d}", f"§8.1 table row {label}")
    # both columns agree with chapter 2's runs
    status, value = ev(RHO_A, big)
    assert status == "ok" and value.shape() == shape_of(GAMMA_A, big)
    need(f"$ρ_A$에서 $E$는 {fmt_shape(value.shape())} 행렬 $S=A+B$로 평가된다", "eval ρ_A E")
    status_d, pair_d = ev(RHO_D, big)
    assert status_d == "error"
    need(f"$ρ_D$에서는 같은 덧셈에서 $\\mathrm{{{mm(pair_d)}$으로 실패한다", "eval ρ_D E")

    # the #eval line: T(sum), T(x) under Γ_D, sum under Γ_D
    shown = [shape_of(GAMMA_A, ("T", total)), shape_of(GAMMA_D, ("T", x)), shape_of(GAMMA_D, total)]
    need("[" + ", ".join("none" if s is None else f"some ({s[0]}, {s[1]})" for s in shown) + "]",
         "#eval of three inferences")
    need(f"$Γ_D$에서 식 $T(x)$의 모양은 {fmt_shape(shown[1])}이다", "T(x) under Γ_D")

    # §8.2: the derivation tree and the inversion on Γ_D
    need(f"Γ_A⊢x+⟨B⟩:{fmt_shape(shape_of(GAMMA_A, total))}}}", "derivation: Add")
    need(f"Γ_A⊢T(x+⟨B⟩):{fmt_shape(shape_of(GAMMA_A, ('T', total)))}}}", "derivation: T")
    need(f"$Γ_A⊢E:{fmt_shape(shape_of(GAMMA_A, big))}$", "derivation: E")
    need(f"첫 전제는 Var만 유도하므로 $s$는 {fmt_shape(GAMMA_D['x'])}이어야 한다", "inversion: Var")
    need(f"둘째 전제는 Lit만 유도하므로 $s$는 {fmt_shape(B.shape())}이어야 한다", "inversion: Lit")
    need(f"Lean은 두 쌍 {fmt_shape(GAMMA_D['x'])}과 {fmt_shape(B.shape())}을 계산하고", "cases hr")

    # Definition 8.3 examples: which environments fit which shape environments
    def fits(gamma, rho):
        return all(rho[n].shape() == gamma[n] for n in gamma)

    assert fits(GAMMA_A, RHO_A) and fits(GAMMA_D, RHO_D) and not fits(GAMMA_A, RHO_D)
    need(f"$ρ_D(x)=D$는 {fmt_shape(D.shape())}이므로 $ρ_D$는 $Γ_A$에 맞지 않는다", "ρ_D does not fit Γ_A")
    need(f"$ρ_D$의 $x$는 {fmt_shape(GAMMA_A['x'])}이 아니라 {fmt_shape(D.shape())}이므로", "§8.5 boundary")

    # §8.6: Corollary 8.10 on chapter 7's start stack [D]
    assert shape_of(GAMMA_A, opt(big)) == (2, 3)
    need("이 따름정리는 $D$ 위에 2×3 행렬을 약속한다", "compiled_safe on [D]")

    # §8.7.1: competing under Γ_A, and the two orders
    competing = ("+", ("+", x, y), ("+", ("T", x), y))
    left_pair = ("+", x, y)
    right_pair = ("+", ("T", x), y)
    lp = (shape_of(GAMMA_A, left_pair[1]), shape_of(GAMMA_A, left_pair[2]))
    rp = (shape_of(GAMMA_A, right_pair[1]), shape_of(GAMMA_A, right_pair[2]))
    assert ev(RHO_A, competing) == ("error", lp)
    assert check_first(GAMMA_A, competing) == ("error", lp)
    assert check_first(GAMMA_A, competing, left_first=False) == ("error", rp)
    need(f"왼쪽 덧셈은 $\\mathrm{{{mm(lp)}$로, 오른쪽 덧셈은 $\\mathrm{{{mm(rp)}$로 실패한다", "competing pairs")
    assert check_first(GAMMA_D, big) == ("error", pair_d)
    need(f"$ρ_D$에서의 실행은 $\\mathrm{{{mm(pair_d)}$을 보고한다", "first error under Γ_D")

    # Theorems 8.6, 8.7 and 8.9 and the left-first checker on a selected family: five leaves, their
    # transposes, every sum of two of those ten, and the transpose of each sum (210 expressions), in
    # environments that fit their shape environments.
    zero = Mat(0, 3, lambda i, j: 0)
    leaves = [x, y, lit_b, ("lit", D), ("lit", zero)]
    level1 = leaves + [("T", leaf) for leaf in leaves]
    exprs = level1 + [("+", l, r) for l, r in itertools.product(level1, repeat=2)]
    exprs += [("T", e) for e in exprs[len(level1):]]
    envs = [RHO_A, RHO_D, {"x": B, "y": A}, {"x": A.t(), "y": D}, {"x": zero, "y": zero}]
    checked = 0
    for e, rho in itertools.product(exprs, envs):
        gamma = {n: m.shape() for n, m in rho.items()}
        s = shape_of(gamma, e)
        result = ev(rho, e)
        if s is not None:
            assert result[0] == "ok" and result[1].shape() == s, e      # 8.6
            assert shape_of(gamma, opt(e)) == s, e                       # 8.9
        if result[0] == "ok":
            assert s == result[1].shape(), e                             # 8.7
        else:
            assert s is None, e                                          # 8.8
        first = check_first(gamma, e)
        assert first == (result if result[0] == "error" else ("ok", s)), e
        checked += 1
    assert checked == len(exprs) * len(envs)
    return require(source, claims)
