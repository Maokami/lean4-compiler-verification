"""Chapter 3: recompute every number the prose states (run by tests/chapter_numbers.py)."""
from calc import Mat, ev, fmt_shape, require


def numbers(source):
    """Recompute the first error that both derivations of E in ρ_D conclude."""
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    rho_d = {"x": D, "y": D}
    total = ("+", ("var", "x"), ("lit", B))
    big_e = ("T", ("T", total))
    assert ev({"x": A, "y": D}, big_e)[0] == "ok"
    status, err = ev(rho_d, big_e)
    assert status == "error", err
    return require(source, [(f"mismatch}}({fmt_shape(err[0])},{fmt_shape(err[1])})",
                             "first error of E on ρ_D in the failing derivation")])
