"""Chapter 3: recompute every number the prose states (run by tools/redesign.py verify)."""
from redesign_calc import Mat, add, cancel, compact, ev, fmt_shape, require, show, walk


def numbers(source):
    """Recompute every number the prose states and require the literal text in the manuscript."""
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    rho_a = {"x": A, "y": D}
    rho_d = {"x": D, "y": D}
    x, y, lit_b = ("var", "x"), ("var", "y"), ("lit", B)
    total = ("+", x, lit_b)
    big_e = ("T", ("T", total))
    claims = []

    def need(text, why):
        claims.append((text, why))

    S = ev(rho_a, total)[1]
    need(A.rows_text(), "A")
    need(B.rows_text(), "B")
    need(", ".join(f"[{v}]" for v in [2, 1, 0]), "D")
    need(S.rows_text(), "S = A + B")
    need(S.t().rows_text(), "τ(S)")
    assert ev(rho_a, big_e)[1].rows_text() == S.rows_text(), "E must return S on ρ_A"
    assert ev(rho_a, ("T", total))[1].shape() == (3, 2)
    status, err = ev(rho_d, total)
    assert status == "error" and err == ((3, 1), (2, 3)), err
    for r in (("T", total), big_e):
        assert ev(rho_d, r) == ("error", err)
    need(f"mismatch}}({fmt_shape(err[0])},\\,{fmt_shape(err[1])})", "first error of E on ρ_D")
    swap = ("+", lit_b, x)
    assert ev(rho_a, swap)[1].rows_text() == S.rows_text()
    swapped = ev(rho_d, swap)
    assert swapped == ("error", ((2, 3), (3, 1)))
    need(f"mismatch}}({fmt_shape(swapped[1][0])},\\,{fmt_shape(swapped[1][1])})", "swapped operands")
    # opt table
    expected = {("T", x): "T(x)", ("T", ("T", x)): "x", ("T", ("T", ("T", x))): "T(x)", big_e: "x+⟨B⟩"}
    for expr, text in expected.items():
        assert show(walk(cancel, expr)) == text, (show(expr), show(walk(cancel, expr)))
        # opt must preserve meaning on both environments
        for rho in (rho_a, rho_d):
            before, after = ev(rho, expr), ev(rho, walk(cancel, expr))
            assert before[0] == after[0]
            assert (before[1].rows_text() == after[1].rows_text()) if before[0] == "ok" else before == after
    # section 3.7
    zero03, zero00 = Mat(0, 3, lambda i, j: 0), Mat(0, 0, lambda i, j: 0)
    always = ev(rho_a, ("+", lit_b, ("lit", D)))
    assert always == ("error", ((2, 3), (3, 1)))
    dist_left = ("+", ("T", x), ("T", y))
    dist_right = ("T", ("+", x, y))
    left, right = ev(rho_a, dist_left), ev(rho_a, dist_right)
    assert left == ("error", ((3, 2), (1, 3))) and right == ("error", ((2, 3), (3, 1)))
    need("mismatch}(3×2,\\,1×3)", "§3.7 (3) left")
    need("mismatch}(2×3,\\,3×1)", "§3.7 (3) right")
    ok_rho = {"x": A, "y": B}
    lv, rv = ev(ok_rho, dist_left), ev(ok_rho, dist_right)
    assert lv[0] == rv[0] == "ok" and lv[1].rows_text() == rv[1].rows_text()
    need(compact(lv[1]), "§3.7 (3) sum of the transposes")
    need(compact(A.t()), "τ(A)")
    assert add(zero03, zero03)[0] == "ok" and add(zero03, zero00) == ("error", ((0, 3), (0, 0)))
    need("mismatch}(0×3,\\,0×0)", "§3.7 (4)")
    # Section 3.7 (3) for every pair of shapes with each axis in 0..3: 256 pairs
    def swap(p):
        return (p[1], p[0])
    outcomes = {"success": 0, "same error": 0, "different error": 0}
    shapes = [(r, c) for r in range(4) for c in range(4)]
    for p in shapes:
        for q in shapes:
            X, Y = Mat(*p, lambda i, j: i + 2 * j + 1), Mat(*q, lambda i, j: 3 * i - j)
            rho = {"x": X, "y": Y}
            lft, rgt = ev(rho, dist_left), ev(rho, dist_right)
            if lft[0] == rgt[0] == "ok":
                assert p == q and lft[1].shape() == rgt[1].shape() and lft[1].data == rgt[1].data
                outcomes["success"] += 1
            else:
                assert lft[0] == rgt[0] == "error" and p != q
                assert lft[1] == (swap(p), swap(q)) and rgt[1] == (p, q)
                outcomes["same error" if lft == rgt else "different error"] += 1
                assert (lft == rgt) == (p[0] == p[1] and q[0] == q[1])
    assert outcomes == {"success": 16, "same error": 12, "different error": 228}, outcomes
    need("mismatch}(2×2,\\,3×3)", "§3.7 (3) squares")
    # badDrop trial
    sym = Mat(2, 2, lambda i, j: i + j)
    asym = Mat(2, 2, lambda i, j: 2 * i + j)
    assert sym.t().data == sym.data and asym.t().data != asym.data
    need(compact(sym), "symmetric matrix")
    need(compact(asym), "asymmetric matrix")
    need(compact(asym.t()), "τ(asymmetric)")
    return require(source, claims)
