"""Recompute the chapter's concrete source results using the independent matrix model."""

from calc import Mat, add, compact, ev, fmt_shape, require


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
    left, right = ("+", x, y), ("+", ("T", x), y)
    competing = ("+", left, right)
    two_errors = ("+", ("T", ("+", y, x)), right)
    late_error = ("+", ("+", x, x), right)
    success = successful_value(ev(rho_a, addition))
    transposed_value = successful_value(ev(rho_a, transposed))

    def mismatch(result):
        return rf"$\mathrm{{mismatch}}({error_pair(result)})$"

    claims = [
        (f"$S={compact(success)}$", "S from evaluating the sum"),
        (f"${fmt_shape(transposed_value.shape())}$ | ${compact(transposed_value)}$",
         "shape and entries after one transpose"),
        (f"${fmt_shape(successful_value(ev(rho_a, big_e)).shape())}$ | "
         f"${compact(successful_value(ev(rho_a, big_e)))}$",
         "shape and entries of successful E"),
        (rf"$\mathrm{{error}}(\mathrm{{mismatch}}({error_pair(ev(rho_d, big_e))}))$로 적는다",
         "failed E under two transposes"),
        (f"$D+B$의 오류는 {mismatch(add(d, b))}이고 $B+D$의 오류는 {mismatch(add(b, d))}이다",
         "the ordered pair of D+B and B+D"),
        (f"왼쪽 덧셈만 따로 보면 {mismatch(ev(rho_a, left))}로 실패한다", "left subtree on its own"),
        (f"{mismatch(ev(rho_a, right))}로 실패한다", "right subtree evaluated independently"),
        (rf"왼쪽 덧셈의 오류 $\mathrm{{error}}(\mathrm{{mismatch}}({error_pair(ev(rho_a, competing))}))$다",
         "competing: left-first error"),
        # Right first, the right addition fails before the left one is evaluated.
        (f"오른쪽 우선 평가는 {mismatch(ev(rho_a, right))}을 보고한다",
         "competing: right-first error with stable operands"),
        (f"두 순서 모두 {mismatch(ev(rho_d, big_e))}을 낸다",
         "failed E: both leaves succeed before the same ordered shape check"),
        (f"비교해 {mismatch(ev(rho_a, two_errors))}을 만든다. 그 위의 전치는",
         "C02-LEFT: the left addition inside the transpose fails first"),
        (f"비교해 {mismatch(ev(rho_a, late_error))}을 만든다. 바깥 덧셈은",
         "C02-LEFT: the left side succeeds, the right addition fails"),
    ]
    return require(source, claims)
