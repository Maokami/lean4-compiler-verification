"""Independent recomputation helpers for the redesign chapters.

Each chapter keeps its own checks in redesign/chNN/numbers.py, a module with one function
`numbers(source) -> int` that recomputes the values its prose states and raises RedesignError when
the manuscript does not contain them. The helpers below model matrices, the source language with
first-error evaluation, and the chapter 3 optimizer in plain Python, independently of the Lean code.
"""


class RedesignError(Exception):
    pass


def require(source, claims):
    """Fail unless every (text, why) claim appears literally in the manuscript; return the count."""
    missing = [f"{why}: {text!r}" for text, why in claims if text not in source]
    if missing:
        raise RedesignError("manuscript does not state recomputed values:\n  " + "\n  ".join(missing))
    return len(claims)


class Mat:
    def __init__(self, rows, cols, entry):
        self.rows, self.cols = rows, cols
        self.data = [[entry(i, j) for j in range(cols)] for i in range(rows)]

    def t(self):
        return Mat(self.cols, self.rows, lambda i, j: self.data[j][i])

    def shape(self):
        return (self.rows, self.cols)

    def rows_text(self):
        return ", ".join("[" + ", ".join(str(v).replace("-", "−") for v in row) + "]" for row in self.data)


def compact(m):
    return "[" + ",".join("[" + ",".join(str(v).replace("-", "−") for v in row) + "]" for row in m.data) + "]"


def add(a, b):
    if a.rows != b.rows or a.cols != b.cols:
        return ("error", (a.shape(), b.shape()))
    return ("ok", Mat(a.rows, a.cols, lambda i, j: a.data[i][j] + b.data[i][j]))


def ev(rho, e):
    tag = e[0]
    if tag == "lit":
        return ("ok", e[1])
    if tag == "var":
        return ("ok", rho[e[1]])
    if tag == "T":
        r = ev(rho, e[1])
        return ("ok", r[1].t()) if r[0] == "ok" else r
    left = ev(rho, e[1])
    if left[0] == "error":
        return left
    right = ev(rho, e[2])
    return right if right[0] == "error" else add(left[1], right[1])


def walk(f, e):
    if e[0] in ("lit", "var"):
        return e
    if e[0] == "T":
        return f(walk(f, e[1]))
    return ("+", walk(f, e[1]), walk(f, e[2]))


def cancel(c):
    return c[1] if c[0] == "T" else ("T", c)


def show(e):
    return {"lit": lambda: "⟨B⟩", "var": lambda: e[1], "T": lambda: f"T({show(e[1])})",
            "+": lambda: f"{show(e[1])}+{show(e[2])}"}[e[0]]()


def fmt_shape(p):
    return f"{p[0]}×{p[1]}"
