"""Recompute the chapter's concrete source results using the independent matrix model."""

from redesign_calc import Mat, add, compact, ev, fmt_shape, require


def error_pair(result):
    tag, shapes = result
    assert tag == "error", result
    return ",".join(fmt_shape(shape) for shape in shapes)


def successful_value(result):
    tag, value = result
    assert tag == "ok", result
    return value


def numbers(source):
    a = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    b = Mat(2, 3, lambda i, j: 1)
    d = Mat(3, 1, lambda i, j: 2 - i)
    rho_a = {"x": a, "y": d}
    rho_d = {"x": d, "y": d}

    x, y, lit_b = ("var", "x"), ("var", "y"), ("lit", b)
    addition = ("+", x, lit_b)
    transposed = ("T", addition)
    big_e = ("T", transposed)
    swap = ("+", lit_b, x)
    left, right = ("+", x, y), ("+", ("T", x), y)
    competing = ("+", left, right)
    success = successful_value(ev(rho_a, addition))
    transposed_value = successful_value(ev(rho_a, transposed))

    claims = [
        (f"$S={compact(success)}$", "S from evaluating the sum"),
        (f"<td>${fmt_shape(transposed_value.shape())}$</td><td>${compact(transposed_value)}$</td>",
         "shape and entries after one transpose"),
        (f"<td>${fmt_shape(successful_value(ev(rho_a, big_e)).shape())}$</td>"
         f"<td>${compact(successful_value(ev(rho_a, big_e)))}$</td>",
         "shape and entries of successful E"),
        (rf"$\mathrm{{error}}(\mathrm{{mismatch}}({error_pair(ev(rho_d, big_e))}))$",
         "failed E under two transposes"),
        (f"후자는 $({error_pair(ev(rho_d, swap))})$이다", "swapped operands under rho_D"),
        (rf"$\mathrm{{error}}(\mathrm{{mismatch}}({error_pair(ev(rho_a, competing))}))$",
         "competing: left-first error"),
        (rf"$\mathrm{{error}}(\mathrm{{mismatch}}({error_pair(ev(rho_a, right))}))$",
         "right subtree evaluated independently"),
        (f"오른쪽 우선으로 하면 $({error_pair(ev(rho_a, right))})$이",
         "competing: right-first error with stable operands"),
        (f"이 후보의 오류는 $({error_pair(add(d, a.t()))})$다",
         "chapter 5: reversed operands in the first reached addition"),
        (f"<code>evalRight</code>의 오류 쌍은 $({error_pair(ev(rho_d, big_e))})$이다",
         "failed E: both leaves succeed before the same ordered shape check"),
        (f"<code>rightFirst</code>의 오류 쌍은 $({error_pair(add(b, d))})$이다",
         "failed E: the machine's add reads the two pushed matrices in reverse"),
    ]
    return require(source, claims)
