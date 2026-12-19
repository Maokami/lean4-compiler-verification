"""Chapter 5: recompute every number the prose states (run by tests/chapter_numbers.py)."""
from calc import Mat, cancel, compact, ev, require, show, walk


def numbers(source):
    """Recompute every number the prose states and require the literal text in the manuscript."""
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    rho_a = {"x": A, "y": D}
    rho_d = {"x": D, "y": D}
    x, lit_b = ("var", "x"), ("lit", B)
    total = ("+", x, lit_b)
    big_e = ("T", ("T", total))
    claims = []

    def need(text, why):
        claims.append((text, why))

    # opt table
    expected = {("T", x): "T(x)", ("T", ("T", x)): "x", ("T", ("T", ("T", x))): "T(x)", big_e: "x+⟨B⟩"}
    for expr, text in expected.items():
        assert show(walk(cancel, expr)) == text, (show(expr), show(walk(cancel, expr)))
        # opt must preserve meaning on both environments
        for rho in (rho_a, rho_d):
            before, after = ev(rho, expr), ev(rho, walk(cancel, expr))
            assert before[0] == after[0]
            assert (before[1].rows_text() == after[1].rows_text()) if before[0] == "ok" else before == after
    # §5.3: one concrete output in normal form
    deep = ("+", lit_b, ("T", ("T", ("T", x))))
    need(f"\\mathrm{{opt}}({show(deep)})={show(walk(cancel, deep))}", "opt on the §5.3 example")

    # badDrop trial
    sym = Mat(2, 2, lambda i, j: i + j)
    asym = Mat(2, 2, lambda i, j: 2 * i + j)
    assert sym.t().data == sym.data and asym.t().data != asym.data
    need(compact(sym), "symmetric matrix")
    need(compact(asym), "asymmetric matrix")
    need(compact(asym.t()), "τ(asymmetric)")
    return require(source, claims)
