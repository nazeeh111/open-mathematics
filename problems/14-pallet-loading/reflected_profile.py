"""Verify the exact signed prefix example in Reflecting crossing tables.

No optimization or floating-point computations are needed. The example
specifies integer column totals and orders only. No packing is asserted.
"""

from itertools import chain
from math import gcd

from reflected_crossings import decide


def lift(side1, middle, side3, scale):
    """Use the three small layers as data, then expand twice."""
    old = [[[0] * 4 for _ in range(11)] for _ in range(3)]
    for i in range(11):
        for j in range(4):
            if i + j < 4:
                old[0][i][j] = side1[i + j]
                old[2][10 - i][3 - j] = side3[i + j]
            old[1][i][j] = middle[j][i]
    for sign in (1, -1):
        Y = len(old[0])
        Z = len(old[0][0])
        X = 3 * Y - Z
        new = [[[0] * Y for _ in range(X)] for _ in range(3)]
        E = [0] * Z
        for t in range(3 * Y):
            layer, p = divmod(t, Y)
            j = p if sign > 0 else Y - 1 - p
            before = [scale * Y] + E
            E = [x + y for x, y in zip(E, old[layer][Y - 1 - j])]
            after = E + [0]
            for k in range(Z + 1):
                if 0 <= t - k < X:
                    new[layer][t - k][j] = before[k] - after[k]
        old = new
    return old


def pair():
    high = lift(
        [3, 4, 8, 15],
        [
            [0, 1, 1, 1, 2, 2, 17, 10, 5, 2, 0],
            [0, 0, 0, 1, 4, 14, 11, 4, 1, 1, 0],
            [0, 1, 2, 4, 11, 13, 3, 1, 1, 0, 0],
            [2, 3, 6, 11, 15, 3, 1, 0, 0, 0, 0],
        ],
        [3, 4, 8, 17],
        8,
    )
    low = lift(
        [2, 2, 1, 2],
        [
            [0, 2, 2, 2, 3, 3, 5, 5, 5, 3, 4],
            [2, 1, 3, 3, 5, 5, 5, 4, 3, 3, 0],
            [1, 4, 3, 4, 6, 4, 4, 3, 2, 1, 1],
            [6, 4, 5, 5, 2, 4, 2, 1, 1, 1, 1],
        ],
        [2, 3, 2, 3],
        4,
    )
    return high, low


def orders(table, scale):
    """Check both strict-position inequalities at every cutoff."""
    checks = 0
    boundaries = 0
    for axis in (0, 1):
        stages, partners = (76, 29) if axis == 0 else (29, 76)
        capacity = scale * partners
        prefixes = [0] * stages
        minimum = capacity
        for layer in table:
            for p in range(partners - 1, -1, -1):
                before = [capacity] + prefixes
                values = [row[p] for row in layer] if axis == 0 else layer[p]
                prefixes = [u + v for u, v in zip(prefixes, values)]
                minimum = min(minimum, min(a - b for a, b in zip(before, prefixes + [0])))
                checks += stages + 1
            # At layer boundaries the comparison uses the same cutoff in both stages.
            assert all(a >= b for a, b in zip(prefixes, prefixes[1:]))
            boundaries += stages - 1
        assert minimum == 0 and prefixes == [capacity] * stages
    return checks, boundaries


def verify():
    R, T = 29, 76
    q, z = 3, 11
    a, b, Z = 93331, 93026, 305 * 93331
    m, n = 1224, 1228
    e = a * m - b * n
    p = a * b
    W = (q + 1) * p - (R + T) * Z - R
    H = R * m * a + T * n * b
    target, rem = divmod(W * H - e * R * T, p)
    assert gcd(a, b) == gcd(R, T) == 1 and e == 1216 and rem == 0
    assert q * R - T == z and R * R - T * z == 5
    assert (W, H, target) == (31739913120, 11994807704, 43849915136)
    assert 305 * (p - R * Z) == (305 * 276 + 1) * Z
    assert q * z - R == 4 and q * 4 >= z
    assert (Z + 1) % b == Z % a == 0 and R * (Z + 1) < p and (R + z) * Z <= p
    assert R * m < b and T * n < a and R + e * T <= a and T + e * R <= b
    assert decide(W, H, a, b, target) is None
    high, low = pair()
    for table, extrema in ((high, (-4, 144)), (low, (-6, 72))):
        entries = list(chain.from_iterable(chain.from_iterable(table)))
        assert len(entries) == 6612 and (min(entries), max(entries)) == extrema
    counts = (orders(high, 8), orders(low, 4))
    comparisons, boundaries = map(sum, zip(*counts))
    assert (comparisons, boundaries) == (27078, 618)
    events = {}
    row = [0] * T
    col = [0] * R
    slacks = []
    for k in range(q):
        for i in range(T):
            for j in range(R):
                first, second = high[k][i][j], low[k][i][j]
                gap = first - second
                slacks.append(12 * gap - abs(first))
                assert 0 <= slacks[-1] <= 720
                D = first + 304 * second
                E = first + 305 * second
                w = a * D - b * E
                assert w == 306 * gap - first and w >= 294 * gap
                assert 0 <= w <= e * R
                assert R * m - D >= 0 and T * n + E >= 0
                if w == 0:
                    assert D == E == 0
                    continue
                assert D * E > 0
                h = i + j + 1
                x = (k + 1) * p - h * Z - j - 1
                assert 0 <= (k + 1) * R - h <= z
                assert p - R * (Z + 1) <= x <= W - (p - R * (Z + 1)) - 1
                assert 0 <= x < W and x not in events
                assert x % b == i and (-x - 1) % a == j
                events[x] = (i, j, D, E, w)
                row[i] += w
                col[j] += w
    assert (min(slacks), max(slacks)) == (0, 720)
    assert row == [e * R] * T and col == [e * T] * R
    negative = sum(D < 0 for i, j, D, E, w in events.values())
    assert (len(events), negative) == (477, 35)
    # Check physical prefix orders directly at the two kinds of cuts.
    physical = 0
    for axis, partners, positions, shift in (
        (0, R, T, lambda x, i, j: x - i),
        (1, T, R, lambda x, i, j: x + j + 1),
    ):
        bins = {}
        for x, (i, j, D, E, w) in events.items():
            bins.setdefault(shift(x, i, j), []).append((i, j, D, E))
        for field, scale in ((2, m), (3, n)):
            P = [0] * positions
            capacity = partners * scale
            for cut in sorted(bins):
                for event in bins[cut]:
                    P[event[axis]] += event[field]
                assert capacity >= P[0] and P[-1] >= 0
                assert all(P[t] >= P[t + 1] for t in range(positions - 1))
                physical += positions + 1
            assert P == [capacity] * positions
    print("Signed example input", W, H, a, b, target)
    print(
        "Ordered comparisons, positive vacancy columns, negative deviations",
        comparisons,
        len(events),
        negative,
    )
    print("Layer-boundary and physical cutoff comparisons", boundaries, physical)
    print("Signed prefix checks passed. Geometric feasibility is undetermined.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions active.")
    verify()
