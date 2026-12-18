"""Chapter 3: recompute every number the prose states (run by tests/chapter_numbers.py)."""
from calc import Mat, ev, fmt_shape, require


def mismatch(err):
    return f"mismatch}}({fmt_shape(err[0])},{fmt_shape(err[1])})"


def numbers(source):
    """Recompute the first error of E on ρ_D and the two errors that the loose rules allow."""
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    rho_a = {"x": A, "y": D}
    rho_d = {"x": D, "y": D}
    total = ("+", ("var", "x"), ("lit", B))
    big_e = ("T", ("T", total))
    assert ev(rho_a, big_e)[0] == "ok"
    status, err = ev(rho_d, big_e)
    assert status == "error", err
    # competing = (x+y)+(T(x)+y): left-first evaluation reports the left error; the loose rule
    # of §3.7.1 can also pass on the error of the right addition, evaluated on its own.
    left = ("+", ("var", "x"), ("var", "y"))
    right = ("+", ("T", ("var", "x")), ("var", "y"))
    status_l, err_l = ev(rho_a, left)
    status_r, err_r = ev(rho_a, right)
    assert status_l == status_r == "error" and err_l != err_r
    assert ev(rho_a, ("+", left, right)) == ("error", err_l)
    return require(source, [
        (mismatch(err), "first error of E on ρ_D in the failing derivation"),
        (mismatch(err_l), "error of the left addition of competing, passed on by L-err"),
        (mismatch(err_r), "error of the right addition of competing, passed on by the loose rule"),
    ])
