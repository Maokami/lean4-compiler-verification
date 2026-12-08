"""Chapter 1: recompute every number the prose states (run by tools/redesign.py verify)."""
import re
import shutil
import subprocess
from pathlib import Path

from redesign_calc import Mat, RedesignError, compact, ev, fmt_shape, require

ROOT = Path(__file__).resolve().parents[1]


def lean_view(m):
    """The text `#eval view m` prints: ((rows, cols), [[…], …])."""
    rows = "[" + ", ".join("[" + ", ".join(str(v) for v in row) + "]" for row in m.data) + "]"
    return f"(({m.rows}, {m.cols}), {rows})"


def lean_messages():
    """Info messages of Redesign01/Examples.lean as the Lean checker prints them."""
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    result = subprocess.run([lake, "env", "lean", "Redesign01/Examples.lean"], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RedesignError("Redesign01/Examples.lean does not compile:\n" + result.stdout)
    return [re.sub(r"^\S+?:\d+:\d+: ", "", line) for line in result.stdout.splitlines() if line.strip()]


def output_blocks(source):
    return [block.strip().split("\n") for block in re.findall(r'<pre class="out"><code>(.*?)</code></pre>', source, re.S)]


def numbers(source):
    A = Mat(2, 3, lambda i, j: 3 * i + j - 2)
    B = Mat(2, 3, lambda i, j: 1)
    D = Mat(3, 1, lambda i, j: 2 - i)
    P = Mat(2, 2, lambda i, j: i + j)
    Q = Mat(2, 2, lambda i, j: 2 * i + j)
    rho_a = {"x": A, "y": D}
    rho_d = {"x": D, "y": D}
    x, lit_d = ("var", "x"), ("lit", D)
    twice_x = ("T", ("T", x))
    claims = []

    def need(text, why):
        claims.append((text, why))

    # 1.1 the two matrices and their entry rules
    need(A.rows_text(), "A")
    need(D.rows_text().replace("], [", "], ["), "D")
    assert [A.data[0][0], A.data[1][2]] == [-2, 3]
    need("$A[0,0]=3·0+0−2=−2$", "A[0,0]")
    need("$A[1,2]=3·1+2−2=3$", "A[1,2]")
    assert [D.data[i][0] for i in range(3)] == [2, 1, 0]
    # 1.2 τ(A) coordinate by coordinate, τ(τ(A)) = A, the moving 1, τ(D)
    tA = A.t()
    need(tA.rows_text(), "τ(A)")
    reads = [(i, j, j, i) for i in range(3) for j in range(2)]
    for i, j, si, sj in reads:
        assert tA.data[i][j] == A.data[si][sj]
    table = {(0, 0): -2, (0, 1): 1, (1, 0): -1, (1, 1): 2, (2, 0): 0, (2, 1): 3}
    assert all(tA.data[i][j] == v for (i, j), v in table.items())
    for (i, j), v in table.items():
        need(f"<tr><td>({i},{j})</td><td>$A[{j},{i}]$</td><td>{str(v).replace('-', '−')}</td></tr>", f"τ(A)[{i},{j}]")
    assert tA.t().data == A.data
    assert A.data[1][0] == 1 and tA.data[0][1] == 1 and tA.t().data[1][0] == 1
    assert tA.data[1][0] == -1 and tA.t().data[0][1] == tA.data[1][0] and tA.t().data[1][0] == tA.data[0][1]
    need("$τ(τ(A))[0,1]$은 $τ(A)[1,0]=−1$이고 $τ(τ(A))[1,0]$은 $τ(A)[0,1]=1$이다", "two coordinates of τ(τ(A))")
    need("$(1,0)→(0,1)→(1,0)$", "the coordinate of the 1")
    tD = D.t()
    assert tD.shape() == (1, 3) and tD.data == [[2, 1, 0]] and tD.t().data == D.data
    need("행은 [2, 1, 0]이다", "τ(D)")
    # the false optimisation T(T(x)) ~> T(x): P is undetected, A by shape, Q by an entry
    need(P.rows_text(), "P")
    need(Q.rows_text(), "Q")
    assert P.t().data == P.data
    assert A.shape() != tA.shape() == (3, 2)
    assert Q.shape() == Q.t().shape() and Q.t().data != Q.data
    differing = [(i, j) for i in range(2) for j in range(2) if Q.data[i][j] != Q.t().data[i][j]]
    assert differing == [(0, 1), (1, 0)] and (Q.data[0][1], Q.t().data[0][1]) == (1, 2)
    need(Q.t().rows_text(), "τ(Q)")
    need("좌표 $(0,1)$의 원소가 1과 2로 다르다", "Q at (0,1)")
    need("$Q[0,1]=1$과 $τ(Q)[0,1]=Q[1,0]=2$", "Q at (0,1) in 1.5")
    # 1.4 values of T(T(x)) and the shapes table
    assert ev(rho_a, twice_x)[1].data == A.data and ev(rho_d, twice_x)[1].data == D.data
    assert ev(rho_a, ("T", x))[1].data == tA.data and ev(rho_d, ("T", x))[1].data == tD.data
    assert rho_a["y"].data == D.data
    need(f"$τ(A)$, 3×2, {tA.rows_text()}", "T(x) on ρ_A")
    need(f"$τ(D)$, 1×3, {tD.rows_text()}", "T(x) on ρ_D")
    shapes = {"x": (2, 3), "⟨D⟩": (3, 1), "T(x)": (3, 2), "T(T(x))": (2, 3), "T(⟨D⟩)": (1, 3)}
    assert ev(rho_a, x)[1].shape() == shapes["x"]
    assert ev(rho_a, lit_d)[1].shape() == shapes["⟨D⟩"]
    assert ev(rho_a, ("T", x))[1].shape() == shapes["T(x)"]
    assert ev(rho_a, twice_x)[1].shape() == shapes["T(T(x))"]
    assert ev(rho_a, ("T", lit_d))[1].shape() == shapes["T(⟨D⟩)"]
    for name, shape in shapes.items():
        need(f"<tr><th scope=\"row\">${name}$</th>", f"row {name}")
        need(fmt_shape(shape), f"shape of {name}")
    # 1.5 four boundary statements
    Z03, Z30, Z00 = Mat(0, 3, lambda i, j: 0), Mat(3, 0, lambda i, j: 0), Mat(0, 0, lambda i, j: 0)
    assert Z03.t().shape() == Z30.shape() and Z30.t().shape() == Z03.shape()
    assert Z03.data == [] and Z30.data == [[], [], []] and Z00.data == []
    assert Z03.data == Z00.data and Z03.shape() != Z00.shape()
    # τ(m) = m only for symmetric squares; τ(τ(m)) = m for every shape up to 4×4, including empty ones
    for r in range(5):
        for c in range(5):
            m = Mat(r, c, lambda i, j: 7 * i - 3 * j + 1)
            assert m.t().t().data == m.data and m.t().t().shape() == m.shape()
            assert (m.t().shape() == m.shape()) == (r == c)
    need("$τ(Z_{0×3})=Z_{3×0}$이고 $τ(Z_{3×0})=Z_{0×3}$이다", "empty round trip")
    # 1.7 the sum and the mismatch the chapter only previews
    S = Mat(2, 3, lambda i, j: A.data[i][j] + B.data[i][j])
    need(S.rows_text(), "S = A + B")
    assert D.rows != B.rows and D.cols != B.cols and (D.rows, B.rows) == (3, 2) and (D.cols, B.cols) == (1, 3)
    need("행의 수 3과 2, 열의 수 1과 3이 모두 다르다", "D and B")
    # the Lean outputs the manuscript prints
    shown = output_blocks(source)
    printed = lean_messages()
    blocks = {
        "evalDoubleT": [lean_view(A), lean_view(D)],
        "natSub": ["((2, 3), [[0, 0, 0], [1, 2, 3]])"],
        "empty": [lean_view(Z03), lean_view(Z30), lean_view(Z00), lean_view(Z30)],
        "trial": [f"[{lean_view(P)}, {lean_view(P)}]", f"[{lean_view(A)}, {lean_view(tA)}]", f"[{lean_view(Q)}, {lean_view(Q.t())}]"],
    }
    for name, lines in blocks.items():
        assert lines in shown, f"{name}: the manuscript prints {shown} not {lines}"
        for line in lines:
            assert line in printed, f"{name}: Lean does not print {line!r}"
    for block in shown:
        for line in block:
            if line not in printed:
                raise RedesignError(f"printed output {line!r} is not an output of Examples.lean")
    return require(source, claims) + len(blocks)
