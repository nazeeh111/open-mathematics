"""Direct supplement to staggered-rows.tex, with two exceptional tracks.

Use PYTHONPATH as in staging.md. Defaults include the final table row
with 24,123 rectangles, along with a test of the symbolic family.
"""

from bisect import bisect_right
from functools import lru_cache
from itertools import pairwise

from cyclic import Grid, verify_grids

from general_lanes import Schedule, _bridge, _square, thresholds


@lru_cache(maxsize=12)
def half(h, J):
    """Build the 21 left lanes and all token crossing times in O(1) records."""
    if not J >= 1 or not 2 * J <= h <= 5 * J - 2:
        raise ValueError("expected J>=1, 2J<=h<=5J-2")
    s = 3 * h + J
    L = s + 1
    f = 2 * L - h
    # All endpoints order by (round, earlier B count).
    a, b = L, L + 1
    H = f * a + s * b
    P = L - h
    R = P - J
    S = 2 * L - h - 2 * J
    lanes = [
        (0, "a"),
        (L, "a"),
        (0, "b"),
        (0, "c"),
        (L, "ba", h, f),
        (L, "c"),
        (0, "db", 2 * h, P),
        (0, "e"),
        (0, "f"),
        (f, "b"),
        (L, "ec", h, f),
        (L, "f"),
        (R, "de", 2 * h, P),
        (0, "gd", 2 * h + J, R - J),
        (0, "h"),
        (f, "e"),
        (S, "df", h, f),
        (L, "hd", 2 * h + J, S - h - J),
        (P, "g"),
        (f, "g"),
        (f, "h"),
    ]
    runs = []
    positions = {c: [] for c in "abcdefgh"}
    crossings = [[] for _ in lanes]
    for k, (start, key, *rest) in enumerate(lanes):
        row = (
            [(start, 0, s)]
            if not rest
            else [(start, 0, rest[0]), (rest[1], rest[0], s)]
        )
        assert 0 <= start <= row[-1][0] <= f
        for c, (p, x, y) in zip(key, row):
            assert 0 <= x < y <= s
            positions[c].append((k, p * a + x * b, p * a + y * b))
        runs.append(row)
    # For a transfer with this source token and source lane, cross
    # through the stated lane at release; remaining lanes at arrival.
    pivot = {
        "a": {1: 3},
        "b": {2: 3, 4: 5, 6: 8},
        "c": {3: 3, 5: 8},
        "d": {6: 8, 13: 14, 17: 18},
        "e": {7: 8, 10: 11, 12: 14},
        "f": {8: 8, 11: 14},
        "g": {13: 14},
        "h": {14: 14, 17: 17},
    }

    def boundary(i, t):
        for p, x, y in runs[i]:
            if t <= p * a + x * b:
                return (t - x * b) % a == 0
            if t <= p * a + y * b:
                return (t - p * a) % b == 0
        return (t - s * b) % a == 0

    c = s // 2
    for name, seq in positions.items():
        assert seq[0][1] == 0
        for i in range(seq[0][0]):
            crossings[i].append(0)
        for i, v, _ in seq:
            crossings[i].append(v)
        if name == "d":
            # The central cut may be c or s-c. Earlier c is conservative.
            seq.append((21, f * a + c * b, H))
        for (i, _, end), (j, start, _) in pairwise(seq):
            assert i < j and end <= start, (name, i, j, end, start)
            last = end
            for k in range(i + 1, j):
                x = end if k <= pivot[name][i] else start
                if name == "h" and k == 18:
                    x = P * a + s * b
                assert last <= x <= start and boundary(k, x), (
                    name,
                    i,
                    k,
                    j,
                    last,
                    x,
                    start,
                )
                crossings[k].append(x)
                last = x
        assert seq[-1][2] == H
        for i in range(seq[-1][0] + 1, 21):
            crossings[i].append(H)
    for row in crossings:
        assert len(row) == 8
        row.sort()
    return runs, crossings


def block(h, J, lane, job):
    s = 3 * h + J
    L = s + 1
    f = 2 * L - h
    if not (0 <= lane < 43 and 0 <= job < f + s):
        raise IndexError("block address out of range")
    if lane == 21:
        c = s // 2
        return (
            job < c or job >= f + c,
            min(job, c) + max(0, job - f - c),
            8 - int(job >= f + c),
        )
    if lane > 21:
        B, prior, e = block(h, J, 42 - lane, f + s - 1 - job)
        return B, s - prior - int(B), 16 - e - int(B)
    rows, times = half(h, J)
    row = rows[lane]
    prior = sum(min(y - x, max(0, job - p - x)) for p, x, y in row)
    B = any(p + x <= job < p + y for p, x, y in row)
    time = job * L + prior
    off = 8 - bisect_right(times[lane], time)
    return B, prior, off


def address(h, J, t, lane, job):
    """Budget ceil(16t/43). No expansion with t,h or J."""
    s = 3 * h + J
    if not 0 <= lane < t or not 0 <= job < 3 * s + 2 - h:
        raise IndexError("address out of range")
    whole, rem = divmod(t, 43)
    group, i = divmod(lane, 43)
    if group < whole:
        B, p, e = block(h, J, i, job)
    else:
        amount = (16 * rem + 42) // 43
        k, v = divmod(i, 8)
        if k < amount // 3:
            B, p, off = _square(2, s, h, v, job)
        else:
            B, p, off = _bridge(2, s, h, amount % 3, 1, v, job)
        e = 3 * k + off
    return B, p, e + 16 * group


def replay():
    from test_general_lanes import check

    count = 0
    for J in range(1, 16):
        for h in range(2 * J, 5 * J - 1):
            s = 3 * h + J
            f = 2 * (s + 1) - h
            assert Schedule(f, s, 43).lower == 16
            half(h, J)
            count += 1
            if J <= 3 or (J == 15 and h in (2 * J, 5 * J - 2)):
                check(f, s, 43, 16, lambda i, j, h=h, J=J: block(h, J, i, j))
    print("Symbolic routing cases", count, flush=True)
    for t in range(1, 88):
        d = (16 * t + 42) // 43
        check(19, 10, t, d, lambda i, j, t=t: address(3, 1, t, i, j))
    print("Layouts with residual blocks", 87, flush=True)
    n, a, b, W, H = 24123, 305, 321, 262273, 9005
    plan = thresholds(W, H, a, b, n)[0]
    assert plan.delta == 1 and plan.lower == W and plan.upper == W + 1
    grids = []
    for i in range(43):
        for j in range(29):
            B, prior, e = block(3, 1, i, j)
            x = i * 19 * b + e
            y = j * a + (b - a) * prior
            grids.append(Grid(x, y, a if B else b, b if B else a, 20 if B else 19, 1))
    assert verify_grids(W, H, a, b, n, grids)
    print(
        "Verified", len(grids), "grids", sum(z.columns for z in grids), "tiles in", W, H
    )
    J = 2**600
    h = 5 * J - 2
    s = 3 * h + J
    f = 2 * (s + 1) - h
    t = 129 * J - 52
    d = (16 * t + 42) // 43
    assert Schedule(f, s, t).lower == d
    for lane in [0, 20, 21, 42, t // 2, t - 1]:
        for i in [0, f // 2, f, f + s - 1]:
            B, j, e = address(h, J, t, lane, i)
            assert 0 <= j <= s - int(B) and 0 <= e <= d - int(B)
    print("Large queries passed at", t.bit_length(), "bits")


if __name__ == "__main__":
    replay()
