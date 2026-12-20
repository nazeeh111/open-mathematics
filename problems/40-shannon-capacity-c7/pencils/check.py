"""Small exact tests for the pencil and determinant proofs. No external packages."""

from fractions import Fraction as F
from itertools import permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def inertia(a):
    """Return the counts of negative, zero and positive eigenvalues by congruence."""
    a = [[F(x) for x in r] for r in a]
    assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(i))
    pos = neg = 0
    while a:
        n = len(a)
        pivot = next((i for i in range(n) if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if a[i][j]), None)
            if pair is None:
                break
            # Replace basis vector i by e_i + e_j.
            i, j = pair
            for t in range(n):
                a[i][t] += a[j][t]
            for r in a:
                r[i] += r[j]
            pivot = i
        v = a[pivot][pivot]
        assert v
        pos += v > 0
        neg += v < 0
        ix = [i for i in range(n) if i != pivot]
        a = [[a[i][j] - a[i][pivot] * a[pivot][j] / v for j in ix] for i in ix]
    return neg, len(a), pos


def extend(h, b, a):
    n, m = len(h), len(b)
    return [
        [
            h[i][j] * b[u][v] + (a[u][v] if i == j else 0)
            for j in range(n)
            for v in range(m)
        ]
        for i in range(n)
        for u in range(m)
    ]


def matrix_tests():
    total = 0
    for scale, entries in [
        (F(3, 2), [2, -3, 1, 0]),
        (F(-2, 3), [0, 1, 0, -2, 0]),
        (F(-3, 2), [1, 0, 3, -1]),
        (F(1), [2, 6, 0]),
    ]:
        h = [[0]]
        b = [[scale, 2 * scale], [2 * scale, scale]]
        for t in entries:
            h = extend(h, b, [[0, t], [t, 0]])
        neg, zero, pos = inertia(h)
        assert neg + pos + zero == 2 ** len(entries)
        total += 1
        sign = 1 if scale > 0 else -1
        # Compare against separately sign-normalized spectra, including zeros.
        for eps in (-1, 1):
            data = [F(0)]
            for j, t in enumerate(entries, 1):
                z = eps * sign ** (len(entries) - j) * t / abs(scale) ** j
                data = [x for y in data for x in (3 * y + z, -y - z)]
            assert sum(x == 0 for x in data) == zero
            assert sum(x > 0 for x in data) == (pos if eps == 1 else neg)
    # An extremal single-letter matrix for C7 has three pairs and a singleton.
    b = [[int(i // 2 == j // 2) for i in range(7)] for j in range(7)]
    a = [[b[i][j] - int(i == j) for i in range(7)] for j in range(7)]
    assert inertia(a) == (3, 1, 3)
    assert inertia(extend(a, b, a)) == (33, 1, 15)
    print("full symmetric matrices", total + 2, "signs and multiplicities verified")


def branches():
    # C=I+2X, X the exchange matrix, r=4/3. The multipliers are 9/4 and -3/4.
    def children(y, t):
        return (F(9, 4) * y + t, -F(3, 4) * y - t)

    v = [F(0)]
    for t in (-1, -1):
        v = [z for y in v for z in children(y, t)]
    seeds = sorted(y for y in v if y > 0)
    assert seeds == [F(1, 4), F(5, 4), F(7, 4)]
    assert [sum(z > 0 for z in children(y, F(-3, 10))) for y in seeds] == [2, 1, 1]
    # Counts vary with the initial value. Check the uniform bound separately.
    tested = 0
    for y in [*seeds, F(36), F(37)]:
        for terms in product([-1, 0, 1], repeat=5):
            data = [y]
            for h in range(6):
                bound = F(1, 6) * F(3, 2) ** h * min(1, y / 82)
                assert sum(x > 0 for x in data) >= bound
                tested += 1
                if h < 5:
                    data = [z for x in data for z in children(x, terms[h])]
    blocks = 0
    for labels in set(permutations([0, 0, 1, 1])):
        for ts in product([-1, 0, 1], repeat=4):
            y = F(36)
            for i, t in zip(labels, ts, strict=True):
                y = children(y, t)[i]
                assert y != 0
            assert y > 36
            blocks += 1
    assert blocks == 486
    print("expanding paths", blocks, "positive count tests", tested)


def determinant(matrix, scale):
    """Bareiss elimination on I + scale * X X^T, which is positive definite."""
    a = [
        [
            int(i == j) + scale * sum(r * s for r, s in zip(x, y, strict=True))
            for j, y in enumerate(matrix)
        ]
        for i, x in enumerate(matrix)
    ]
    den = 1
    for k in range(len(a) - 1):
        p = a[k][k]
        assert p > 0
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = p * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(num, den)
                assert rem == 0
        den = p
    assert a[-1][-1] > 0
    return a[-1][-1]


def blocks():
    rng = Random(20261220)
    cases = 0
    for n, t, trial in product([5, 7, 9], [1, 4, 23], range(4)):
        rows = [i for i in range(n) for _ in range(rng.randint(1, 3))]
        cols = [i for i in range(n) for _ in range(rng.randint(1, 3))]
        x = [
            [rng.randint(-3, 3) if (i - j) % n in (0, 1, n - 1) else 0 for j in cols]
            for i in rows
        ]

        def part(rs, cs, rows=rows, cols=cols, x=x, t=t):
            return determinant(
                [
                    [z for z, j in zip(row, cols, strict=True) if j in cs]
                    for i, row in zip(rows, x, strict=True)
                    if i in rs
                ],
                t,
            )

        allv = set(range(n))
        res = 1
        for i in allv:
            d = part({i}, {i})
            far = allv - {i, (i + 1) % n, (i - 1) % n}
            assert part(allv, far | {i}) >= d * part(allv, far)
            res *= d
        assert part(allv, allv) ** 2 >= res
        u = {0, 1, *range(3, n, 2)}
        v = {1, 2, *range(4, n, 2)}
        assert part(allv, u) * part(allv, v) >= part(allv, u | v) * part(allv, u & v)
        cases += 1
    # A chord making a triangle can break the cycle inequality.
    assert determinant([[1, 1, 1]] * 3, 100) ** 2 < determinant([[1]], 100) ** 3
    print(
        "rectangular determinant tests", cases, "and forbidden chord control verified"
    )


def varying():
    """Normalize changing signs and compare directly with the full matrix."""
    trials = [
        [(2, 3, 1), (-3, 0, 0), (1, 600, -1200), (-2, -2, 5)],
        [(-2, 3, -2), (5, -9000, 37), (-1, 1, -3), (-2, 0, 0)],
        [(1, -1, 3), (-2, 876, 8), (-1, -733, 27), (2, 2, 1)],
    ]
    for trial in trials:
        h = [[0]]
        for b, u, t in trial:
            h = extend(h, [[b, b * u], [b * u, b]], [[0, t], [t, 0]])
        neg, zero, pos = inertia(h)
        for target, want in ((-1, neg), (1, pos)):
            sign = target
            shifts = []
            for b, _, t in reversed(trial):
                shifts.append(sign * t)
                if b < 0:
                    sign = -sign
            scale = 1
            paths = [F(0)]
            for (b, u, _), t in zip(trial, reversed(shifts), strict=True):
                scale *= abs(b)
                shift = F(t, scale)
                paths = [y + z for y in paths for z in (u * y + shift, -u * y - shift)]
            assert sum(x > 0 for x in paths) == want
            assert sum(x == 0 for x in paths) == zero
    print("varying pencils", len(trials), "both terminal signs verified")


def orders():
    """Two interleaved spectra, with the large step normalized using P = I."""
    from itertools import combinations

    def next_pair(x, large, j):
        # E is hollow and nonconstant at the bounded steps.
        base = F(3, 4) * x
        if large:
            a = 512 * (base + F(j + 1, 8))
        else:
            a = 2 * base + F((-1) ** (j // 2), 1)
        return sorted((base + a, base - a), reverse=True)

    total = 0
    for big in combinations(range(8), 4):
        small = [i for i in range(8) if i not in big]
        addresses = set()
        for bneg, sneg in product(combinations(big, 2), combinations(small, 2)):
            y = F(32768)
            steps = []
            for j in range(8):
                assert abs(y) > 10
                i = int(j in bneg + sneg)
                pos = i if y > 0 else 1 - i
                steps.append(pos)
                z = next_pair(y, j in big, j)[pos]
                assert (y * z < 0) == (i == 1)
                y = z
            assert y > 32768
            addresses.add(tuple(steps))
        assert len(addresses) == 36
        total += len(addresses)
    assert total == 2520
    print("interleaved signed paths", total)


def large_edges():
    """Test compression and a noncommuting bounded remainder by congruence."""
    rng = Random(2512)
    tested = 0
    for m in (5, 7, 9, 11, 13):
        for ix in range(4):
            c = [[F(1 + i % 3 if i == j else 0) for j in range(m)] for i in range(m)]
            p = [row[:] for row in c]
            p[1][2] = p[2][1] = F(1, 3)
            for i in range(m):
                j = (i + 1) % m
                edge = (
                    F(rng.randrange(-30, 31), 7)
                    if i
                    else F((-1) ** ix * 10 ** (ix + 5))
                )
                c[i][j] = c[j][i] = edge
            assert inertia(p) == (0, 0, m)
            assert c[0][1] * p[1][2] != 0
            sq = [
                [
                    sum(c[i][k] * c[k][j] for k in range(m)) - int(i == j)
                    for j in range(m)
                ]
                for i in range(m)
            ]
            # At least (m+1)/2 singular values are at least one.
            assert m - inertia(sq)[0] >= (m + 1) // 2
            for x in [F(-5), F(-1, 4), F(0), F(3, 7), F(8)]:
                # u=1. Test the lower bound on the largest child at
                # the peak and the uniform lower bound away from it.
                z = max(-3 * m, m * x if x > 0 else 1 if x >= -F(1, 4) else -3 * m)
                h = [
                    [(x + 1) * c[i][j] - p[i][j] - z * int(i == j) for j in range(m)]
                    for i in range(m)
                ]
                assert inertia(h)[0] < m
                tested += 1
    print("large-edge comparisons", tested)


def cancellation():
    """A negative subtree stays fixed. Multiplicity at the frozen value matters."""
    from collections import Counter

    # Q swaps three disjoint pairs and vanishes on the remaining vertex.
    # The pencil is x I + T (x+h) Q.  Check the full count recurrence,
    # including both signed rescalings of an array of nine steps.
    counts = Counter({0: 1})
    for j in range(1, 10):
        t = 10 ** (j + 2)
        h = 1 if j == 1 else 1000
        nxt = Counter()
        for x, weight in counts.items():
            nxt[x] += weight
            nxt[x + t * (x + h)] += 3 * weight
            nxt[x - t * (x + h)] += 3 * weight
        counts = nxt
        factor = 7 ** (j - 1)
        yes = sum(n for x, n in counts.items() if x > 0)
        no = sum(n for x, n in counts.items() if x < 0)
        assert (yes, counts[0], no) == (2 * factor + 1, 1, 5 * factor - 2)
        assert counts[-1000] == 3 * factor
    for end in (-1, 1):
        raw = Counter({0: 1})
        sign = end
        signed = []
        for j in range(9, 0, -1):
            signed.append(sign)
            sign *= (-1) ** j
        product_scale = 1
        for j, sign in enumerate(reversed(signed), 1):
            scale = (-10) ** j
            product_scale *= abs(scale)
            t = 10 ** (j + 2)
            h = 1 if j == 1 else 1000
            a = sign * product_scale * h * t
            nxt = Counter()
            for x, weight in raw.items():
                for u, mult in ((-1, 3), (0, 1), (1, 3)):
                    nxt[x * scale * (1 + t * u) + u * a] += mult * weight
            raw = nxt
        assert raw == Counter({end * product_scale * x: n for x, n in counts.items()})
    print(
        "C7 cancellation after nine steps", yes, counts[0], no, "frozen", counts[-1000]
    )


if __name__ == "__main__":
    matrix_tests()
    varying()
    orders()
    large_edges()
    cancellation()
    branches()
    blocks()
