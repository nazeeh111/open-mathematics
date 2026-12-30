"""Read the displayed numbers and diagrams and compare physical addresses."""

import re
from fractions import Fraction as F
from pathlib import Path

import consecutive_width as C
from near_width import Edge

source = Path(__file__).with_name("consecutive-width.tex").read_text()


def opening():
    body = source.split(r"\label{tab:opening}")[1].split(r"\end{tabular}")[0]
    seen = {}
    for line in body.splitlines():
        numbers = list(map(int, re.findall(r"\d+", line.replace(r"\,", ""))))
        if len(numbers) < 3:
            continue
        lo, hi = numbers[-2:]
        for W in range(numbers[0], numbers[-3] + 1):
            assert W not in seen
            seen[W] = lo, hi
            data = W, 2847, 121, 129
            assert C.bounds(*data) == (lo, hi)
            assert C.decide(*data, lo) == (True, "1")
            assert C.decide(*data, hi + 1) == (False, None)
            if lo < hi:
                assert C.decide(*data, hi) is None
    assert list(seen) == list(range(25149, 25164))
    assert seen[25150] == (4586, 4587)
    W, H, a, b = 25149, 2847, 121, 129
    assert W * H - 4587 * a * b == 720
    k, ell = 2925, 1662
    m, r = divmod(H, a)
    assert (m, r) == (23, 64)
    short, long = ((rows * W - k * b) // a for rows in (m, m + 1))
    assert (short, long) == (1662, 1869)
    available = long * r + short * (a - r)
    assert available == 214350 and b * ell == 214398
    assert b * ell - available == 48
    for value in ("1869", "1662", "214350", "214398", "48"):
        assert value in source.replace(r"\,", "").split(r"\label{fig:sample}")[0]
    print("Opening widths", len(seen), "integrated shortfall", b * ell - available)


def plot():
    printed = re.findall(r"(\d+)/(\d+)/(\d+)/(\d+)", source)
    assert len(printed) == 10
    p = Edge(64, 2).plan
    assert (p.a, p.b, p.height, p.base, p.count) == (
        8129,
        8193,
        1556735,
        130063875,
        3040125,
    )
    first, last = 43, 1100
    counts = {}
    exact = 0
    for x in range(first, last + 1):
        key = p.base - x, p.height, p.a, p.b
        lo, hi = C.bounds(*key)
        d = p.count - hi
        assert 0 <= hi - lo <= 1
        counts.setdefault(d, []).append((x, lo == hi))
        exact += int(lo == hi)
        if (x - first) % 97 == 0:
            for i in (0, lo - 1):
                u, v, w, h = C.lookup(*key, lo, "1", i)
                assert 0 <= u < u + w <= key[0] and 0 <= v < v + h <= key[1]
    assert exact == 809 and len(counts) == 25
    for d, lft, end, right in (map(int, row) for row in printed):
        assert counts[d] == [(i, i <= end) for i in range(lft, right + 1)]
    print("Plotted intervals", len(printed), "widths", last - first + 1, "exact", exact)


def narrow():
    spec = re.findall(r"\\(long|short)item\{([\d.]+)\}\{([^}]+)\}\{(\d+)\}", source)
    assert len(spec) == 8
    P = Edge(8, 2).plan
    a, b, q = P.a, P.b, P.q
    Y = {
        "0": 0,
        r"\hA": 8 * b,
        "9": 9 * a,
        r"\hB": 9 * a + 8 * b,
        "15": 15 * a,
        r"\hC": 15 * a + 3 * b,
    }
    raw = P.base - 6, P.height, a, b, P.count - 3, "1"
    pos = 3 * 22
    for lane, (typ, s, y, r) in zip((0, 0, 1, 1, 1, 2, 2, 2), spec, strict=True):
        step = (F(s) - F("1.02") - F("2.25") * lane) / F(".75")
        assert step in (0, 1)
        x = 3 * a + (q - 1) * b * lane + int(step) * 9
        w, h, cols = (a, b, q) if typ == "long" else (b, a, q - 1)
        for j in range(int(r) * cols):
            row, column = divmod(j, cols)
            assert C.lookup(*raw, pos) == (x + column * w, Y[y] + row * h, w, h)
            pos += 1
    assert pos == 3 * (q + 1) * 22
    print("Narrow runs", len(spec), "literal addresses", pos - 66)


def steps():
    edge = Edge(17, 1)
    p = edge.plan
    s, q = edge.s, p.q
    a, b, P = p.a, p.b, s + 1
    R, h, n = edge.groups
    assert R == P and h == 4 and n == 8
    U = q * b
    Z = 2 * U - s + 1
    j = (s + 16) // 4
    Y1, Y2 = q * a + 3 * b, (2 * s + 2 - j) * a + j * b
    assert P * a + s * b < Y1 < Y2 < p.height
    data = p.base - edge.L, p.height, a, b, p.count - 2, "0"
    start = 2 * (q + 1) * (s + q - 1)
    pos = start
    X0 = Z + R * U + 2
    for left, right, low, high, lanes, short, long in (
        (Z, X0, 0, Y1, R, q, 3),
        (Z - P, X0 - 2, Y1, p.height, R, 0, s - 3),
        (X0, X0 + h * U + 1, 0, Y2, h, 2 * s + 2 - j, j),
        (X0 - 2, X0 + h * U + 1, Y2, p.height, h, j - 3, s - j),
        (X0 + h * U + 1, data[0], 0, p.height, n, q, s),
    ):
        for _ in range(lanes * (short + long)):
            x, y, w, z = C.lookup(*data, pos)
            cols = q + int(w == a)
            assert C.lookup(*data, pos + cols - 1) == (x + (cols - 1) * w, y, w, z)
            assert low <= y < y + z <= high and left <= x < x + cols * w <= right
            pos += cols
    assert pos == data[4]
    print("Shifted parts", 5, "represented tiles", pos - start)


def terminal():
    positions = 0
    for s, e, d in (
        (64, 2, 4),
        (64, 1, 5),
        (64, 1, 6),
        (65, 2, 27),
        (71, 1, 28),
        (80, 1, 32),
    ):
        p = Edge(s, e).plan
        group = C.Series(s, e, d)
        key = p.base - group.L, p.height, p.a, p.b, p.count - d, str(e - 1)
        P, q, a, b = s + 1, p.q, p.a, p.b
        pos = d * (s + q - 1)
        for i in range(d):
            if i == 0:
                runs = ((s, True, 0), (q, False, 0))
            elif i == 1:
                runs = ((P, False, 1), (s, True, 0), (q - P, False, 0))
            else:
                k, kind = divmod(i - 2, 3)
                k += 1
                u = 4 * k
                if kind == 0:
                    runs = ((u - 1, True, k), (q, False, k), (P - u, True, k - 1))
                else:
                    v = u + (kind - 1) * P
                    runs = ((v, False, k + 1), (s, True, k), (q - v, False, k))
            y = 0
            for count, upright, offset in runs:
                w, h, cols = (a, b, q) if upright else (b, a, q - 1)
                X = d * a + i * (q - 1) * b + offset * P
                for index in (0, count * cols - 1):
                    r, c = divmod(index, cols)
                    assert C.lookup(*key, pos + index) == (X + c * w, y + r * h, w, h)
                    positions += 1
                pos += cols * count
                y += count * h
            assert y == p.height
    print("Explicit terminal run positions", positions)


if __name__ == "__main__":
    opening()
    plot()
    narrow()
    steps()
    terminal()
