"""Finite audit for Reflecting crossing tables in pallet loading.

Run python3 -B audit_reflected_crossings.py with reflected_crossings.py
and reflected_profile.py beside it. Only the standard library is needed.
The audit expands small tables, performs independent geometric sweeps,
and samples larger inputs through the indexed algorithm. It also checks
the illustrations and signed data when reflected-crossings.tex is present.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate
from math import comb, gcd
from pathlib import Path
from random import Random

import reflected_profile
from reflected_crossings import (
    Packing,
    ReflectedTable,
    decide,
    floor_moments,
    increment_test,
    weighted_base,
)


@dataclass
class Table:
    q: int
    sign: str
    rows: list
    cols: list
    values: list

    def verify(self):
        q = self.q
        N = len(self.rows)
        M = len(self.cols)
        assert self.rows == sorted(self.rows, reverse=True)
        assert self.cols == sorted(self.cols)
        assert len(self.values) == N and all(len(a) == M for a in self.values)
        assert all(min(a) >= 0 and sum(a) == M for a in self.values)
        assert all(sum(col) == N for col in zip(*self.values))
        X = [0] * M
        previous = [0] * (M + 1)
        for i, row in enumerate(self.values):
            U = 0
            left = 0
            oldX = X[:]
            for j, c in enumerate(row):
                s = self.cols[j] - self.rows[i] + (1 if self.sign == "-" else q)
                if not 1 <= s <= q:
                    assert c == 0
                U += c
                X[j] += c
                if self.sign == "-":
                    h = U + oldX[j]
                    ell = max(0, min(s, q + 1))
                    f = ell * N - h
                    z = q * N - M
                    assert 0 <= f <= z and left <= f
                    if i and self.rows[i] == self.rows[i - 1]:
                        assert previous[j] <= f
                    if j and self.cols[j] == self.cols[j - 1]:
                        assert X[j] <= oldX[j - 1]
                    previous[j] = left = f
                else:
                    if i and self.rows[i] == self.rows[i - 1]:
                        assert previous[j] <= U - c
                    if j and self.cols[j] == self.cols[j - 1]:
                        assert X[j - 1] <= oldX[j]
                    previous[j] = U
            assert U == M
        return self


def small(X, Y, q, sign):
    # X and Y denote number of rows and columns.
    if sign == "-":
        rows = [i * Y // X for i in range(X - 1, -1, -1)]
        cols = list(range(Y))
    else:
        rows = list(reversed(range(X)))
        cols = [j * X // Y for j in range(Y)]
    values = [
        [
            max(0, min((X - i) * Y, (j + 1) * X) - max((X - i - 1) * Y, j * X))
            for j in range(Y)
        ]
        for i in range(X)
    ]
    return Table(q, sign, rows, cols, values).verify()


def negative(P):
    q = P.q
    R = len(P.rows)
    z = len(P.cols)
    assert R > z > 0 and P.sign == "+"
    values = [[] for _ in P.rows]
    cols = []
    for k in range(min(P.rows), max(P.rows) + q):
        active = [i for i, r in enumerate(P.rows) if 1 <= 1 + k - r <= q]
        old = [j for j, h in enumerate(P.cols) if h == k - q + 1]
        m = len(old)
        N = len(active)
        b = N - m
        assert b >= 0
        cols.extend([k] * b)
        for i in range(len(P.rows)):
            if i not in active:
                values[i].extend([0] * b)
        X = [[0] + list(accumulate(P.values[i][j] for i in active)) for j in old]

        def at(i, t, m=m, X=X):
            return 0 if t <= 0 else R if t > m else X[t - 1][i]

        for i, a in enumerate(active, 1):
            for j in range(1, b + 1):
                t = j - i + m
                values[a].append(at(i - 1, t + 1) - at(i, t))
    assert len(cols) == q * R - z
    return Table(q, "-", P.rows, cols, values).verify()


def positive(H):
    q = H.q
    x, z = len(H.rows), len(H.cols)
    assert z > x > 0 and H.sign == "-"
    values = []
    rows = []
    for r in range(max(H.cols) + q - 1, min(H.cols) - 1, -1):
        active = [j for j, h in enumerate(H.cols) if 1 <= q + h - r <= q]
        old = [i for i, t in enumerate(H.rows) if t == r - q + 1]
        m = len(old)
        N = len(active)
        b = N - m
        assert b >= 0
        rows.extend([r] * b)
        A = [[0] + list(accumulate(H.values[i][j] for j in active)) for i in old]

        def at(p, j, m=m, A=A):
            return z if p <= 0 else 0 if p > m else A[p - 1][j]

        for i in range(1, b + 1):
            row = [0] * z
            for j, k in enumerate(active, 1):
                p = i + j - b
                row[k] = at(p - 1, j - 1) - at(p, j)
            values.append(row)
    assert len(rows) == q * z - x
    return Table(q, "+", rows, H.cols, values).verify()


def make(X, Y, q, sign="-"):
    # N(X,Y) when Y>X or P(X,Y) when X>Y
    high = max(X, Y)
    low = min(X, Y)
    assert high**2 + low**2 - q * high * low <= 1 and gcd(X, Y) == 1
    if high <= (q - 1) * low + 1:
        return small(X, Y, q, sign)
    if sign == "-":
        return negative(make(X, q * X - Y, q, "+"))
    return positive(make(q * Y - X, Y, q, "-"))


def compare(R, T, symbolic=False):
    obj = ReflectedTable(R, T, dense_limit=0 if symbolic else None)
    raw = make(R, T, obj.q)
    Q = [0] * T
    for i, row in enumerate(raw.values, 1):
        P = 0
        for j, t in enumerate(row, 1):
            got = obj.prefixes(i, j)
            expected = (P + t, Q[j - 1])
            assert got == expected, (R, T, obj.q, i, j, got, expected, obj.sizes)
            P += t
            Q[j - 1] += t
    return R * T


def example(R, T, d=1, m0=1, n0=1):
    q = (T + R - 1) // R
    z = q * R - T
    e = d * (R + z) + 1
    J = 2 * (R + T) * (m0 + n0 - 1) + 1
    if min(m0, n0) < 1 or gcd(m0, n0) != 1:
        raise ValueError("this fixture needs positive coprime multiplicities")
    if m0 > 1:
        J += (-pow(n0, -1, m0) - J) % m0
    K = (1 + n0 * J) // m0
    a, b = e * K + n0, e * J + m0
    Z = J * a
    W = (q + 1) * a * b - (R + T) * d * Z - d * R
    H = R * a * m0 + T * b * n0
    n, rem = divmod(W * H - d * e * R * T, a * b)
    assert rem == 0 and min(W, H) >= max(a, b)
    return W, H, a, b, n


def all_grids(board):
    for i in range(1, board.R + 1):
        for j in range(board.T + 1):
            yield "M", i, j
    for j in range(1, board.T + 1):
        for i in range(board.R + 1):
            yield "C", i, j


def verify(raw, rng, exhaustive=False):
    W, H, a, b, n = raw
    board = decide(*raw)
    assert isinstance(board, Packing), raw
    assert board.n == n and (board.W, board.H) == (W, H)
    grids = gaps = tiles = nranks = loss = 0
    events = defaultdict(list)

    def rect(x, y, w, h):
        assert w > 0 and h > 0 and 0 <= x <= W - w and 0 <= y <= H - h
        events[x].append((1, y, y + h))
        events[x + w].append((-1, y, y + h))

    ranks = (
        set(range(1, n + 1))
        if exhaustive
        else {1, n, board.R * board.mcount, board.R * board.mcount + 1}
    )
    if not exhaustive:
        ranks.update(rng.randrange(1, n + 1) for _ in range(7))
    ranks = sorted(r for r in ranks if 1 <= r <= n)
    seen = defaultdict(int)
    for kind, i, j in all_grids(board):
        x, y, nx, ny, w, h = board.grid(kind, i, j)
        assert sorted((w, h)) == sorted((a, b)) and nx >= 0 and ny > 0
        if nx:
            rect(x, y, nx * w, ny * h)
            grids += 1
            # Check both ends of every nonempty run including empty neighbors.
            fixed, slot = (i, j) if kind == "M" else (j, i)
            old = seen[kind, fixed]
            length = nx * w
            for point in (old, old + length - 1):
                assert board._first_crossing(kind, fixed, point) == slot + 1
            seen[kind, fixed] += length
        while nranks < len(ranks) and ranks[nranks] <= tiles + nx * ny:
            k = ranks[nranks]
            t = k - tiles - 1
            assert board.tile(k) == (x + w * (t % nx), y + h * (t // nx), w, h)
            nranks += 1
        tiles += nx * ny
    for i in range(1, board.R + 1):
        for j in range(1, board.T + 1):
            x, y, _, _ = board.crossing(i, j)
            assert y >= x
            if y > x:
                rect(x, (board.R - i) * board.M + j * board.C, y - x, board.e)
                loss += (y - x) * board.e
                gaps += 1
    assert loss == W * H - n * a * b and n == tiles and nranks == len(ranks)
    active = set()
    assert min(events) == 0 and max(events) == W
    for x in sorted(events):
        for d, l, r in sorted(events[x]):
            if d == -1:
                active.remove((l, r))
            else:
                assert (l, r) not in active
                active.add((l, r))
        y = 0
        for l, r in sorted(active):
            assert l == y
            y = r
        assert y == (H if x < W else 0)
    return grids, gaps, nranks, loss


def pair(q, d, small=1, large=None):
    if large is None:
        large = q
    for _ in range(d - 1):
        small, large = large, q * large - small
    return small, large


def run(q, d, rng, small=1, large=None, draws=2, tiles=True):
    R, T = pair(q, d, small, large)
    board = decide(*example(R, T))
    assert isinstance(board, Packing)
    table = board.table
    assert (R, T, q, d) == (table.R, table.T, table.q, table.depth)
    G = table.grade
    visits = []
    positives = 0
    for f in range(draws):
        if f == 0:
            i, j = (R + 1) // 2, (T + 1) // 2
        else:
            i = rng.randrange(1, R + 1)
            r, _ = G.locate(d - 1, i, True)
            h = r + rng.randrange(q)
            a, b = G.through(d, h - 1), G.through(d, h)
            assert b > a
            j = rng.randrange(a + 1, b + 1)
        A, Q = table.prefixes(i, j)
        visits.append(table.nodes)
        P = table.prefixes(i, j - 1)[0] if j > 1 else 0
        Y = table.prefixes(i + 1, j)[1] if i < R else R
        assert 0 <= A - P == Y - Q <= R
        positives += int(A > P)
        h = A + Q
        s = (h + R - 1) // R
        assert 0 <= s <= q + 1 and 0 <= s * R - h <= table.z
        for kind in ("M", "C"):
            x, y, nx, ny, w, t = board.grid(kind, i, j)
            assert 0 <= x <= x + nx * w <= board.W
            assert 0 <= y <= y + ny * t <= board.H
    if tiles:
        for rank in (1, board.n // 2, board.n):
            x, y, w, t = board.tile(rank)
            assert 0 <= x <= board.W - w and 0 <= y <= board.H - t
            assert {w, t} == {board.a, board.b}
    return (board.W.bit_length(), board.n.bit_length(), max(visits))


def stress():
    rng = Random(778899)
    sizes = []
    for d in (8, 16, 32, 64, 128, 256, 512):
        sizes.append(run(3, d, rng))
    for bits in (17, 63, 160, 500):
        q = 2**bits + 1
        sizes.append(run(q, 4, rng))
        sizes.append(run(2, 1, rng, 2**bits, 2**bits + 1))
        sizes.append(run(3, 4, rng, 2**bits, 2 ** (bits + 1) - 1))
    assert max(x[0] for x in sizes) == 7003
    print(
        "Large cases, sampled tile ranks, maximum width and count bits",
        len(sizes),
        3 * len(sizes),
        max(a for a, b, c in sizes),
        max(b for a, b, c in sizes),
    )


def farey():
    tested = extra = 0
    for b in range(4, 74):
        for a in range(3, 82):
            if gcd(a, b) > 1:
                continue
            for R in range(2, 8):
                for m in range(1, (b - 1) // R + 1):
                    n = a * m // b
                    e = a * m - b * n
                    if not n or e * R >= b:
                        continue
                    ok = increment_test(R, m, n, e, b)
                    expected = all(
                        a * t // b == n * t // m for t in range(1, R * m + 1)
                    )
                    assert ok == expected
                    if 2 * R * m * e < b:
                        assert ok
                    tested += 1
                    extra += int(ok and 2 * R * m * e >= b)
    assert decide(206713, 38205, 483, 317, 51580) is False
    assert decide(159181, 23685, 603, 196, 31900) is False
    assert decide(1804161851, 376070098, 23410, 23257, 1246204147) is None
    print("Arithmetic checks, including additional positive sign tests", tested, extra)


def physical_examples():
    """Reconstruct the manuscript inputs from the indicated arithmetic data."""
    cases = [
        # Input, (R,T,m0,n0,Z/a), (q,z,c,Q,e*tau,b*g), decision.
        ((780, 212, 29, 25, 228), (3, 5, 1, 1, 6), (2, 1, -1, 4, 12, 25), False),
        ((822, 772, 33, 19, 1012), (3, 5, 3, 5, 4), (2, 1, -1, 4, 28, 19), False),
        (
            (10821320, 719990, 3443, 2282, 991640),
            (29, 76, 2, 3, 57),
            (3, 11, 4, 5, 2280, 2282),
            False,
        ),
        (
            (133989, 39565, 500, 197, 53820),
            (11, 29, 2, 5, 13),
            (3, 4, 1, 5, 315, 197),
            False,
        ),
        (
            (31739913120, 11994807704, 93331, 93026, 43849915136),
            (29, 76, 1224, 1228, 305),
            (3, 11, 4, 5, 43161920, 372104),
            None,
        ),
    ]
    tested = 0
    for (W, H, a, b, n), (R, T, m0, n0, J), data, answer in cases:
        assert gcd(R, T) == gcd(a, b) == 1 and 2 <= R < T
        q = (T + R - 1) // R
        z, p, Z = q * R - T, a * b, J * a
        e = a * m0 - b * n0
        assert R * m0 < b and T * n0 < a and H == R * m0 * a + T * n0 * b
        assert 0 < e and R + e * T <= a and T + e * R <= b
        assert (Z + 1) % b == 0 and R * (Z + 1) < p and (R + z) * Z <= p
        assert W == (q + 1) * p - (R + T) * Z - R and W * H - n * p == e * R * T
        g = gcd(m0, n0)
        tau = next(t for t in range(R * m0, 0, -1) if (n0 * t + g) % m0 == 0)
        assert (q, z, q * z - R, R * R - T * z, e * tau, b * g) == data
        assert increment_test(R, m0, n0, e, b) == (e * tau < b * g)
        for A, B in ((W, H), (H, W)):
            for s, t in ((a, b), (b, a)):
                assert decide(A, B, s, t, n) is answer
                assert decide(7 * A + 2, 7 * B + 3, 7 * s, 7 * t, n) is answer
                tested += 2

    # Relaxing integral labels admits the all-ones table, but its first cut
    # has length 200/3. A true packing cannot use that run of width-25 tiles.
    assert Fraction(725 - 3 * 174, 174) == Fraction(7, 6)
    levels = [[Fraction(i + j + 1, 3) for j in range(5)] for i in range(3)]
    for line in [*levels, *zip(*levels)]:
        assert [0, *line, 3] == sorted([0, *line, 3])
    cut = levels[0][0] * 725 - 174 - 1
    assert cut == Fraction(200, 3) and cut % 25 != 0
    print("Arithmetic examples and scaled or exchanged inputs", tested)


def figures():
    path = Path(__file__).with_name("reflected-crossings.tex")
    if not path.exists():
        return
    source = path.read_text()

    def tuples(head):
        raw = source.split(head + " in {", 1)[1].split("}", 1)[0]
        return [tuple(map(int, value.split("/"))) for value in raw.split(",")]

    table = make(21, 55, 3).values
    before = make(21, 8, 3, "+").values
    assert tuples(r"\foreach \xx/\yy") == [
        (j, i) for i, r in enumerate(table, 1) for j, x in enumerate(r, 1) if x
    ]
    assert tuples(r"\foreach \j/\i/\v") == [
        (j, i, x)
        for i, r in enumerate(before[8:13], 1)
        for j, x in enumerate(r[1:7], 1)
        if x
    ]
    assert tuples(r"\foreach \i/\j/\v") == [
        (i, j, x)
        for i, r in enumerate(table[4:17], 1)
        for j, x in enumerate(r[22:33], 1)
        if x
    ]
    columns = list(zip(*before))
    assert tuples(r"\foreach \i/\j/\k") == list(
        zip(range(1, 14), accumulate(columns[3][4:17]), accumulate(columns[4][4:17]))
    )
    assert ReflectedTable(21, 55).cell(11, 28) == (1, 27, 10, 2, 4)
    print("Three illustrated tables and the traced cell passed")

    # Read the small arrays from the paper. The signed example is checked
    # independently of this transcription comparison by reflected_profile.
    section = source.split(r"\label{sec:profile}", 1)[1]

    def printed_rows(layout):
        start = r"\begin{array}{" + layout + "}"
        text = section.split(start, 1)[1].split(r"\end{array}", 1)[0]
        rows = [line.split(r"\\")[0] for line in text.splitlines() if "&" in line]
        return [row.split("&") for row in rows[1:]]

    middle = printed_rows("c|rrrrrrrrrrr")
    middle_rows = [[int(value) for value in row[1:]] for row in middle]
    assert len(middle_rows) == 8 and all(len(row) == 11 for row in middle_rows)
    printed = []
    for index, (name, scale, first, last) in enumerate(printed_rows("c|c|c|c")):
        assert name.strip() == "AB"[index]
        u, v = (
            list(map(int, vector.split("(")[1].split(")")[0].split(",")))
            for vector in (first, last)
        )
        block = middle_rows[4 * index : 4 * index + 4]
        printed.append(reflected_profile.lift(u, block, v, int(scale)))
    assert tuple(printed) == reflected_profile.pair()
    print("Both signed arrays agree with the printed data")


def expanded():
    total = 0
    for q in range(2, 8):
        for R in range(2, 32):
            for z in range(1, R):
                T = q * R - z
                if gcd(R, T) == 1 and R * R - T * z <= 1:
                    make(R, T, q)
                    total += 1
    assert total == 1220
    print("Expanded negative tables", total)
    both = 0
    for q in range(2, 8):
        for x in range(2, 28):
            for y in range(1, x):
                if x * x + y * y - q * x * y <= 1 and gcd(x, y) == 1:
                    make(y, x, q, "-")
                    make(x, y, q, "+")
                    both += 1
    print("Dimension triples checked in both orders", both)


def indexed():
    rng = Random(987654321)

    for _ in range(60):
        a, b, m, n = [rng.randrange(1, 60) for _ in range(4)]
        M = floor_moments(n, a, b, m, 5)
        assert all(
            M[r, t] == sum(comb(i, r) * comb((a * i + b) // m, t) for i in range(n))
            for r, t in M
        )
        g = rng.randrange(150)
        assert weighted_base(g, 5, n, n + a) == sum(
            comb(g + 5 - i * (n + a) // n, 5) for i in range(n) if i * (n + a) // n <= g
        )
    print("Sixty floor-moment comparisons passed")
    larger = 0
    for R, T in [
        (21, 55),
        (55, 144),
        (34, 89),
        (18, 47),
        (27, 70),
        (26, 97),
        (15, 56),
        (4, 15),
        (32, 33),
    ]:
        count = compare(R, T, True)
        larger += count
    print("Nine additional comparisons, cell count", larger)
    count = num = 0
    for q in range(2, 8):
        for R in range(2, 17):
            for z in range(1, R):
                T = q * R - z
                if gcd(R, T) == 1 and R * R - T * z <= 1:
                    count += compare(R, T, bool(num % 2))
                    num += 1
    assert (num, count) == (326, 184064)
    print("Small indexed comparisons, cell count", num, count)


def signed_identities():
    """Check the two cutoff identities for both signs with signed data."""
    rng = Random(90807060)
    checked = negative = compared = 0
    for q in range(2, 7):
        for Y in range(2, 11):
            for z in range(1, Y):
                X = q * Y - z
                for sign in (-1, 1):
                    slots = [[0] * X for _ in range(q * Y)]
                    for p in range(Y):
                        missing = {(p + h) % Y for h in range(z)}
                        i = 0
                        for t in range(q * Y):
                            if t not in missing:
                                slots[t][i] += 1
                                i += 1
                    if z >= 2:
                        for i in range(X - 1):
                            change = rng.randrange(-4, 5)
                            slots[i + 1][i] += change
                            slots[i + 2][i + 1] += change
                            slots[i + 1][i + 1] -= change
                            slots[i + 2][i] -= change
                    negative += int(any(v < 0 for vec in slots for v in vec))
                    P = [0] * X
                    G = []
                    E = [0] * z
                    for t, vals in enumerate(slots):
                        before = [Y] + P
                        P = [v + w for v, w in zip(P, vals)]
                        after = P + [0]
                        row = []
                        for k in range(z):
                            i = t - k
                            row.append(before[i] - after[i] if 0 <= i <= X else 0)
                        prev = [Y] + E
                        E = [a + b for a, b in zip(E, row)]
                        shifted = E + [0]
                        for k in range(z + 1):
                            i = t - k
                            assert prev[k] - shifted[k] == (
                                vals[i] if 0 <= i < X else 0
                            )
                        G.append(row)
                    assert E == [Y] * z
                    for h in range(Y):
                        assert sum(sum(row) for row in G[h::Y]) == z
                    for layer in range(q):
                        for j in range(1, Y):
                            t = layer * Y + (j if sign == 1 else Y - 1 - j)
                            previous = t - sign
                            b = sum(
                                sum(G[a]) - sum(G[a - sign]) for a in range(t % Y, t, Y)
                            )
                            for cutoff in range(z):
                                k = cutoff + int(sign == 1)
                                i = t - k
                                if sign < 0:
                                    actual = sum(
                                        v
                                        for u, v in enumerate(slots[previous])
                                        if u > i
                                    ) - sum(v for u, v in enumerate(slots[t]) if u >= i)
                                    expected = sum(G[t][:k]) - sum(G[previous][: k + 1])
                                else:
                                    actual = sum(
                                        v
                                        for u, v in enumerate(slots[previous])
                                        if u < i
                                    ) - sum(v for u, v in enumerate(slots[t]) if u <= i)
                                    expected = sum(G[t][k:]) - sum(G[previous][k - 1 :])
                                prior = sum(
                                    sum(slots[a - sign]) - sum(slots[a])
                                    for a in range(t % Y, t, Y)
                                )
                                assert prior + actual == b + expected
                                compared += 1
                    checked += 1
    print(
        "Complement arrays, signed cases, interior cutoff checks",
        checked,
        negative,
        compared,
    )


def schedules():
    """Check the independent level choices and actual vacancy sets."""
    count = 0
    for R in range(2, 9):
        q = 2 * R
        T = q * R - 1
        W, H, a, b, _ = example(R, T)
        Z = (2 * (R + T) + 1) * a
        eta = a - b
        distinct = set()
        for mask in range(1 << R):
            levels = [2 * i + 1 + (mask >> i & 1) for i in range(R)]
            cols = []
            for k in range(1, q + 1):
                cols.extend({i: R} for i, u in enumerate(levels) if u > k)
            for i in range(R - 1):
                cols.append({i: R - i - 1, i + 1: i + 1})
            for k in range(1, q + 1):
                cols.extend({i: R} for i, u in enumerate(levels) if u < k)
            assert len(cols) == T
            U = [0] * R
            last = [(0, 0)] * R
            vac = []
            for j, col in enumerate(cols, 1):
                prior = (0, 0)
                X = 0
                for i in range(R):
                    val = col.get(i, 0)
                    h = U[i] + X + val
                    level = (h + R - 1) // R
                    offset = level * R - h
                    assert 0 <= offset <= 1
                    assert prior <= (level, offset) <= (q + 1, 1)
                    assert last[i][0] <= level and last[i][1] <= offset
                    if val:
                        right = level * a * b - h * Z - X
                        y = (R - i - 1) * a + j * b
                        assert 0 <= right - val < right <= W and y + eta <= H
                        vac.append((y, right - val, right))
                    last[i] = prior = (level, offset)
                    X += val
                    U[i] += val
                assert X == R
            assert U == [T] * R
            vac.sort()
            assert all(vac[i + 1][0] - vac[i][0] >= eta for i in range(len(vac) - 1))
            distinct.add(tuple(vac))
        assert len(distinct) == 1 << R
        count += len(distinct)
    print("Different schedules with different geometric vacancy sets", count)


def sweeps():

    rng = Random(20261228)
    for R, T in ((21, 55), (55, 144), (5, 13), (8, 21), (3, 8)):
        raw = example(R, T)
        print("sample", R, T, raw, verify(raw, rng), flush=True)
    print("original", verify((1152, 738, 35, 22, 1104), rng, True), flush=True)
    count = no = ng = nh = nr = 0
    for q in range(2, 6):
        for R in range(2, 14):
            for z in range(1, R):
                T = q * R - z
                if gcd(R, z) != 1:
                    continue
                m0, n0 = ((1, 1), (2, 3), (3, 2), (3, 7))[(R + z) % 4]
                d = (q + R + z) % 5 + 1
                raw = example(R, T, d, m0, n0)
                if R * R - T * z > 1:
                    assert decide(*raw) is False
                    no += 1
                    continue
                grids, gaps, nranks, _ = verify(raw, rng)
                count += 1
                ng += grids
                nh += gaps
                nr += nranks
                W, H, a, b, n = raw
                board = decide(3 * H + 1, 3 * W + 2, 3 * b, 3 * a, n)
                assert isinstance(board, Packing)
                for rank in (1, n // 2, n):
                    x, y, w, h = board.tile(rank)
                    assert {w, h} == {3 * a, 3 * b}
                    assert (
                        x >= 0 and y >= 0 and x + w <= 3 * H + 1 and y + h <= 3 * W + 2
                    )
                    assert (x % 3, y % 3) == (0, 0)
    assert (count, no, ng, nh, nr) == (141, 87, 24246, 5321, 1551)
    print(
        "Sweeps, rejections, grids, gaps, sampled ranks",
        count,
        no,
        ng,
        nh,
        nr,
        flush=True,
    )
    print("Additional tied example", verify((870, 650, 19, 32, 930), rng, True))
    print("Scaled transposed ranks checked", 3 * count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep audit assertions active.")
    for m, n in ((2, 2), (4, 6)):
        try:
            example(29, 76, m0=m, n0=n)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a noncoprime fixture request")
    figures()
    signed_identities()
    schedules()
    expanded()
    indexed()
    farey()
    physical_examples()
    reflected_profile.verify()
    sweeps()
    stress()
    print("All reflected crossing checks passed.")
