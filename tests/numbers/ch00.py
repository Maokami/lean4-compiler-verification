"""Chapter 0: recompute every number the prose states (run by tests/chapter_numbers.py)."""
from calc import require


def swap(s):
    return (s[1], s[0])


def entries(s):
    return s[0] * s[1]


def orientation(s):
    return "wide" if s[0] < s[1] else "tall" if s[1] < s[0] else "square"


def pair(s):
    return f"({s[0]}, {s[1]})"


def numbers(source):
    claims = []

    def need(text, why):
        claims.append((text, why))

    # 0.1 and 0.2: the first outputs
    need(f'<pre class="out"><code>{2 * 3 + 1}</code></pre>', "#eval 2 * 3 + 1")
    shape_a = (2, 3)
    need(f"$({shape_a[0]}, {shape_a[1]})$", "shape of A, two rows and three columns")
    need(f"<code>{pair(swap(shape_a))}\n{entries(shape_a)}\n", "swapShape and entries of (2, 3)")

    # 0.3: orientation, entry counts and the total
    assert orientation(shape_a) == "wide" and orientation(swap(shape_a)) == "tall"
    need("Chapter00.Orientation.wide\nChapter00.Orientation.tall", "orientations of (2, 3) and its swap")
    shapes = [(2, 3), (3, 1)]
    counts = [entries(s) for s in shapes]
    need(f"[{', '.join(map(str, counts))}]", "entryCounts [(2, 3), (3, 1)]")
    need(f'<pre class="out"><code>{sum(counts)}</code></pre>', "totalEntries [(2, 3), (3, 1)]")
    need(f"totalEntries [(2, 3), (3, 1)] = {sum(counts)}", "the decide example")

    # 0.6 and 0.7: (2, 3) is not square; omega adds the bounds
    assert not shape_a[0] == shape_a[1]
    need(f"{shape_a[0]} = {shape_a[1]}", "IsSquare (2, 3) says 2 = 3")
    assert 2 + 3 == 5
    need("s.1 + s.2 ≤ 5", "omega from s.1 ≤ 2 and s.2 ≤ 3")

    # Solutions: C00-EVAL, C00-LOGIC
    first = swap((entries(shape_a), 4))
    need(f"$2·3={entries(shape_a)}$", "entries (2, 3) in the solution")
    need(f"{pair((entries(shape_a), 4))}를 맞바꾼 {pair(first)}", "swapShape (entries (2, 3), 4)")
    second = [shape_a, swap(shape_a), (1, 1)]
    total = sum(entries(s) for s in second)
    need(f"${'+'.join(str(entries(s)) for s in second)}={total}$", "totalEntries of the second list")
    third = [entries(s) for s in [(3, 1), (0, 5)]]
    need(f"(3, 1)을 {third[0]}으로, (0, 5)를 {third[1]}으로", "entryCounts [(3, 1), (0, 5)]")
    witness = (3, 3)
    assert entries(witness) == 9 and witness[0] == witness[1]
    need(f"증인은 {pair(witness)}이다", "a square shape with nine entries")
    return require(source, claims)
