"""Independent reconstruction of all affine alphabets and their column counts.

Take the affine span through the four input points, choose the largest
trit minor of the three differences and test every trit on the three
pivot rows. Solve the exact count problem by eliminating the four
frame counts using the trit equations first.
"""

from itertools import combinations, product, permutations
from collections import Counter
from functools import lru_cache
from math import gcd
from planes import code, mat, dot, cross, D, pair

if not __debug__:
    raise SystemExit("Use assertions")


@lru_cache(None)
def norm(x):
    return mat(x, x)


T = tuple(product((-1, 0, 1), repeat=3))


def getinfo(F, w):
    b = F[0]
    V = [tuple(y - x for x, y in zip(b, f)) for f in F[1:]]
    R = list(zip(*V))
    i, j, k = max(
        combinations(range(12), 3), key=lambda u: abs(dot(R[u[0]], cross(R[u[1]], R[u[2]])))
    )
    a, c, d = R[i], R[j], R[k]
    den = dot(a, cross(c, d))
    assert 0 < abs(den) <= 16
    A, B, C = cross(c, d), cross(d, a), cross(a, c)
    dual = tuple(zip(A, B, C))

    def frame(x, y, z, m):
        v = x - m * b[i], y - m * b[j], z - m * b[k]
        s = tuple(dot(row, v) for row in dual)
        return (m * den - sum(s),) + s

    wt = frame(w[i], w[j], w[k], 37)
    assert all(dot(wt, row) == den * u for row, u in zip(zip(*F), w))
    assert max(map(abs, wt)) <= 37 * abs(den)
    assert sum(wt) == 37 * den
    # Four affinely independent points need not be linearly independent.
    # Check a 4 by 4 minor here too.
    assert any(dot(frame(0, 0, 0, 1), row) for row in zip(*F))
    L = []
    for t in T:
        s = frame(*t, 1)
        if any(abs(u) > abs(den) for u in s):
            continue
        vals = tuple(dot(row, s) for row in zip(*F))
        if any(u % den or abs(u) > abs(den) for u in vals):
            continue
        u = tuple(v // den for v in vals)
        if not all(x in D for x in pair(u)):
            continue
        if u not in F:
            L.append((u, s))
    return den, wt, L


def possible(F, t):
    den, wt, L = getinfo(F, t)
    q = list(zip(*(norm(v) for v in F)))
    res = tuple(den * 167 * int(i == 0) - dot(wt, p) for i, p in enumerate(q))
    extra = []
    for u, s in L:
        s = tuple(s)
        r = tuple(y * den - dot(s, p) for y, p in zip(norm(u), q))
        extra.append((u, s, r))
    # Coefficients equal to zero in the norm equations still participate
    # in all four positivity and divisibility tests.
    extra.sort(key=lambda h: -max(map(abs, h[2])))
    ids = tuple(range(6))
    proj = [j for j in ids if res[j] or any(h[2][j] for h in extra)]
    if den < 0:
        wt = tuple(-x for x in wt)
    e = abs(den)
    rhs = tuple(res[i] for i in proj) + tuple(x - e for x in wt)
    Q = [tuple(r[i] for i in proj) + tuple(v if den > 0 else -v for v in s) for _, s, r in extra]
    Q += [(0,) * len(proj) + tuple(e * (i == j) for i in range(4)) for j in range(4)]
    bounds = []
    for i in range(len(L) + 1):
        cols = list(zip(*Q[i:]))
        bounds.append([(min(v), max(v), gcd(*v)) for v in cols])

    # Require the four original labels to appear at least once.
    def visit(i, z, left):
        for u, (lo, hi, d) in zip(z, bounds[i]):
            if u < lo * left or u > hi * left or (d and u % d):
                return
        if i == len(L):
            assert not any(z[:-4]) and sum(z[-4:]) == left * e
            yield tuple(1 + x // e for x in z[-4:])
            return
        for a in range(left + 1):
            nxt = tuple(x - a * y for x, y in zip(z, Q[i]))
            for w in visit(i + 1, nxt, left - a):
                yield w + (a,)

    return [*F, *[u for u, s, r in extra[::-1]]], visit(0, rhs, 33)


def bil(x, y):
    h = mat(x, y)
    return tuple(a + z for a, z in zip(h, mat(y, x)))


def finish(F, n):
    assert len(F) == len(n)
    assert sorted(n) == [9, 9, 9, 10] and len(F) == 4
    F = tuple(v for v, m in sorted(zip(F, n), key=lambda z: z[1]))
    allowed = (
        ((10, 0, 2), (11, -3, 0), (11, 3, -2), (11, -3, 0), (11, 3, -2), (16, 0, 2)),
        ((10, 0, 2), (13, 4, 1), (9, -4, -3), (9, -4, -3), (13, 4, 1), (16, 0, 2)),
        ((10, 0, 2), (11, -1, 2), (11, 1, -4), (11, -1, 2), (11, 1, -4), (16, 0, 2)),
        ((10, 0, 2), (15, 0, -1), (7, 0, -1), (7, 0, -1), (15, 0, -1), (16, 0, 2)),
    )
    for P in permutations(F[:3]):
        x = [*P, F[3]]
        d = []
        for k, j in ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)):
            v = tuple(a - b for a, b in zip(x[k], x[j]))
            u = norm(v)
            assert u[3] == 0
            d.append((u[0], u[1], u[4]))
        if tuple(d) not in allowed:
            continue
        kind = allowed.index(tuple(d))
        if kind == 3:
            # A-B, C-D, A+B-C-D in column coordinates
            r, s, t = [
                tuple(dot(h, z) for z in zip(*x))
                for h in ((1, -1, 0, 0), (0, 0, 1, -1), (1, 1, -1, -1))
            ]
            assert mat(r, t) == mat(s, t) == (0,) * 6
            assert mat(r, s) != mat(s, r)

            def G(x, y):
                h = bil(x, y)
                return h[0], h[1], h[4]

            assert (
                G(r, r) == (20, 0, 4)
                and G(s, s) == (32, 0, 4)
                and G(t, t) == (36, 0, -16)
                and G(r, s) == (-16, 0, 0)
            )
        return kind
    raise ValueError((d, n))


def audit(sums, rows):
    assert len(sums) == 43134
    seen = set()
    hist = Counter()
    survivors = {}
    for i, g, r, *nums in rows:
        key = i, tuple(sorted(nums))
        assert len(nums) == 4 and key not in seen
        seen.add(key)
        F = tuple(map(code, nums))
        labels, sizes = possible(F, sums[i])
        hist[g, r] += 1
        for n in sizes:
            assert sum(n) == 37 and min(n[:4]) > 0 and min(n) >= 0
            assert tuple(dot(n, p) for p in zip(*labels)) == sums[i]
            assert tuple(dot(n, p) for p in zip(*(norm(q) for q in labels))) == (167, 0, 0, 0, 0, 0)
            assert key not in survivors
            survivors[key] = finish(labels, n)
    return hist, survivors


def distance_check():
    # For the first three distance tables let x,y count the two
    # within-pair edges. For all others let s,t count the two classes.
    for x in range(19):
        for y in range(19):
            assert 16 * x + 19 * y != 167
    # The fourth table gives an irreducible quadratic at 167.
    assert all((29 - 32 * u + 41 * u * u) % 167 for u in range(167))
    assert pow(167, 18, 37) == 36 and pow(167, 12, 37) != 1


def collect(totals, first, second):
    hist = Counter()
    keys = set()
    C = Counter()
    for lines in first:
        tag, *numbers = lines[-1].split()
        assert tag == "counts" and len(numbers) == 6
        C.update(dict(enumerate(map(int, numbers))))
        for line in lines[:-1]:
            tag, *a = line.split()
            i, g, r, k, *v = map(int, a)
            assert tag == "frame" and k == 4 and len(v) == 12
            assert set(v[:4]) == set(v[4::2]) and sorted(v[5::2]) == [9, 9, 9, 10]
            keys.add((i, tuple(sorted(v[:4]))))
    assert [C[i] for i in range(6)] == [353193844, 238295, 72338, 13388, 3551, 8]
    assert len(keys) == 8
    V = Counter()
    rows = []
    for lines in second:
        tag, *numbers = lines[-1].split()
        assert tag == "counts" and len(numbers) == 3
        V.update(dict(enumerate(map(int, numbers))))
        rows.extend([list(map(int, t.split())) for t in lines[:-1]])
    assert [V[i] for i in range(3)] == [353193844, 238295, 13388]
    assert len(rows) == 13388
    hist, survive = audit(totals, rows)
    assert hist == {(0, 3): 2, (1, 1): 4497, (1, 2): 55, (1, 3): 8834}
    assert keys == survive.keys()
    assert Counter(survive.values()) == {0: 2, 1: 2, 2: 2, 3: 2}
    distance_check()
    print("affine frames", C, hist, Counter(survive.values()))


def verify(execute, data):
    totals = [tuple(map(int, l.split())) for l in data.splitlines()]
    first = [execute("affine", (1, 0, 2, 16), data).splitlines()]
    first += [execute("affine", (12, k, 1, 1), data).splitlines() for k in range(12)]
    second = [execute("check_affine", (k, 4), data).splitlines() for k in range(4)]
    collect(totals, first, second)
