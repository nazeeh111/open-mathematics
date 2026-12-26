"""Classify the frames in the two independent enumerations.

All coordinates of a column are integers, two per Eisenstein slot. The
orientation of a displayed direction is just the smaller base-seven code.
"""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import functools
import itertools
import sys

if not __debug__:
    raise SystemExit("run without -O")
HERE = Path(__file__).resolve().parent
p = 167


@functools.cache
def code(n):
    H = [(0, 0), (1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
    return tuple(e for j in range(5, -1, -1) for e in H[(n // (7**j)) % 7])


def normalize(z):
    return tuple(-i for i in z)


def product(a, b):
    return sum(
        (2 * x - y) * r + (2 * y - x) * s for x, y, r, s in zip(a[::2], a[1::2], b[::2], b[1::2])
    )


def gram(xs):
    return tuple(tuple(product(z, v) for z in xs) for v in xs)


def dictionaries():
    get = iter((HERE / "templates.in").read_text().split())
    data = {}
    for i in range(int(next(get))):
        k, n = int(next(get)), int(next(get))
        labels = [code(int(next(get), 7)) for _ in range(n)]
        matrix = tuple(tuple(int(next(get)) for j in range(n)) for _ in range(n))
        assert matrix == gram(labels)
        data[k] = matrix
    assert next(get, None) is None
    return data


presets = dictionaries()


@functools.cache
def belongs(A):
    n = len(A)
    for k, B in presets.items():
        if n > len(B):
            continue

        def rec(old):
            j = len(old)
            if j == n:
                return old
            for l in range(len(B)):
                if B[l][l] != A[j][j] or any(l == m for m, _ in old):
                    continue
                for s in (1, -1) if j else (1,):
                    if any(B[l][p] * u * s != A[j][i] for i, (p, u) in enumerate(old)):
                        continue
                    t = rec(old + [(l, s)])
                    if t:
                        return t

        z = rec([])
        if z:
            return k, z
    return 0, None


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b * f - c * e, c * d - a * f, a * e - b * d


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def pair(x):
    return tuple(zip(x[::2], x[1::2]))


D = {pair(code(i))[-1]: i for i in range(7)}


def number(x):
    return sum(D[u] * 7 ** (5 - i) for i, u in enumerate(pair(x)))


def mat(x, y):
    # The two triples belong to different words. Each triple uses
    # exponents 0,3,1,4,2,5. Negative indices reduce modulo nine.
    v = [0] * 9
    for i in range(12):
        if not x[i]:
            continue
        for j in range(i // 6 * 6, i // 6 * 6 + 6):
            a = i // 2 + 3 * (i % 2)
            b = j // 2 + 3 * (j % 2)
            v[a - b] += x[i] * y[j]
    return tuple(v[i] - v[6 + i % 3] for i in range(6))


def full(B):
    rows = tuple(zip(*B))
    a, b, c = max(combinations(rows, 3), key=lambda t: abs(dot(t[0], cross(*t[1:]))))
    d = dot(a, cross(b, c))
    assert d
    tr = list(zip(cross(b, c), cross(c, a), cross(a, b)))
    Y = []
    for v in itertools.product((-1, 0, 1), repeat=3):
        if v <= (0, 0, 0):
            continue
        w = [dot(row, v) for row in tr]
        r = [dot(row, w) for row in rows]
        if any(abs(u) > abs(d) or u % d for u in r):
            continue
        x = tuple(u // d for u in r)
        if any(h not in D for h in pair(x)):
            continue
        Y.append(min(number(x), number(normalize(x))))
    assert len(Y) == len(set(Y))
    return tuple(sorted(Y))


def add(a, b, s=1):
    return [(x + s * y) % p for x, y in zip(a, b)]


def mul(x, a):
    return [x * v % p for v in a]


def det(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        + a[1] * (b[2] * c[0] - b[0] * c[2])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    ) % p


def rank(X):
    basis = {}
    for a in X:
        t = [x % p for x in a]
        for k, b in basis.items():
            t = add(t, b, -t[k])
        if not any(t):
            continue
        k = next(i for i, z in enumerate(t) if z)
        basis[k] = mul(pow(t[k], -1, p), t)
    return len(basis)


def mtest(H):
    L = [add(H[(j + 1) % 3][(j + 2) % 3], H[(j + 2) % 3][(j + 1) % 3], -1) for j in range(3)]
    assert rank(L) == 1
    c = next(list(a) for a in zip(*L) if any(a))
    K = [[add(a, b) for a, b in zip(h, k)] for h, k in zip(H, zip(*H))]
    forms = [K[i][j] for i in range(3) for j in range(i, 3)]
    r = rank(forms)
    assert r in (2, 3)
    if r == 2:
        return "rank2"
    # Select three coefficient positions giving independent forms.
    u = next(g for g in combinations(range(6), 3) if rank([[r[i] for i in g] for r in forms]) == 3)

    def val(a, b):
        return [sum(K[i][j][k] * a[i] * b[j] for i in range(3) for j in range(3)) % p for k in u]

    h = val(c, c)
    assert any(h)
    i = next(j for j in range(3) if c[j])
    for s in range(4):
        x = [0, 0, 0]
        x[(i + 1) % 3] = 1
        x[(i + 2) % 3] = s
        if det(h, val(c, x), val(x, x)):
            return "cubic"
    return "singular"


def classify(B):
    # Independent of the skew-rank tests in the two C++ programs.
    G = [[mat(u, w) for u in B] for w in B]
    skew = [add(G[i][j], G[j][i], -1) for i, j in combinations(range(3), 2)]
    real = [add(G[i][j], G[j][i]) for i in range(3) for j in range(i + 1)]
    g = rank(skew)
    assert g > 0
    rational = all(not any(t[1:]) for t in real)
    if rational:
        assert all(
            G[i][j][k] + G[j][i][k] == 0 for i in range(3) for j in range(3) for k in range(1, 6)
        )
        return g, "rational"
    assert g == 1
    return g, mtest(G)


def h9filter(F, t):
    # Order-nine action on 37 positions. Split the four moving columns
    # two against two, retaining all orders, repetitions and signs.
    Q = F + list(map(normalize, F)) + [(0,) * 12]
    c = tuple((x + 4) % 9 - 4 for x in t)
    if c not in Q:
        return (0, 0, 0)
    total = tuple((x - y) // 9 for x, y in zip(t, c))
    target = tuple(167 * int(i == 0) - x for i, x in enumerate(mat(c, c)))
    if any(x % 9 for x in target):
        return (1, 0, 0)
    key = total + tuple(x // 9 for x in target)
    G = gram(Q)
    powers = [mat(q, q) for q in Q]
    cols = [4] + [next(i % 4 for i in range(36) if pow(2, i, 37) == j) for j in range(1, 37)]
    diffs = [Counter((cols[i], cols[(i + d) % 37]) for i in range(37)) for d in (1, 2, 4, 8)]
    pairs = defaultdict(list)
    for i, x in enumerate(Q):
        for j, y in enumerate(Q):
            z = tuple(a + b for a, b in zip(x + powers[i], y + powers[j]))
            pairs[z].append((i, j))
    m = n = 0
    for z, a in pairs.items():
        k = tuple(x - y for x, y in zip(key, z))
        for p0, p1 in a:
            for p2, p3 in pairs.get(k, []):
                v = p0, p1, p2, p3, Q.index(c)
                m += 1
                if all(sum(u * G[v[i]][v[j]] for (i, j), u in r.items()) == 0 for r in diffs):
                    n += 1
    return 1, m, n


def partition(directory):
    obs = [
        tuple(map(int, line.split()))
        for line in (directory / "totals.txt").read_text().splitlines()
    ]
    assert len(obs) == len(set(obs)) == 43134
    lines = (directory / "frames.txt").read_text().splitlines()
    assert lines[0] == "input 60 43134 5861"
    rows = [tuple(map(int, line.split())) for line in lines[1:]]
    assert len(rows) == len(set(rows)) == 9551
    assert sorted(rows) == sorted(
        tuple(map(int, l.split()))
        for l in (directory / "check_frames.txt").read_text().splitlines()
    )
    counts = Counter()
    sym = Counter()
    planes = set()
    orbits = set()
    for i, a, b, c, d, *v in rows:
        t = obs[i]
        B = list(map(code, v))
        assert rank(B) == 3 and all(
            x * a + y * b + z * c == val * d for (x, y, z), val in zip(zip(*B), t)
        )
        g, case = classify(B)
        counts[g, case] += 1
        if case == "cubic":
            if all(z in D for z in pair(tuple((x + 4) % 9 - 4 for x in t))):
                orbits.add((t, full(B)))
            continue
        F = full(B)
        if g >= 2:
            assert case == "rational"
            A = gram(list(map(code, F)))
            if all(A[k][k] == 10 for k in range(len(F))):
                assert 167 % 5
                sym["weight"] += 1
            else:
                name, embedding = belongs(A)
                assert embedding and name
                sym[name] += 1
        else:
            planes.add((t, case, F))
    assert counts == {
        (1, "cubic"): 8183,
        (1, "singular"): 221,
        (1, "rank2"): 351,
        (1, "rational"): 12,
        (2, "rational"): 52,
        (3, "rational"): 732,
    }
    assert Counter(c for _, c, _ in planes) == {"singular": 45, "rank2": 35, "rational": 4}
    assert len(orbits) == 204
    print("frames", counts)
    print("symmetric", sym)
    stats = [0] * 3
    for t, F in sorted(orbits):
        res = h9filter(list(map(code, F)), t)
        stats = [x + y for x, y in zip(stats, res)]
    print("order nine", stats)
    assert stats == [204, 144, 0]
    return sorted(planes)


if __name__ == "__main__":
    print("remaining spans", len(partition(Path(sys.argv[1]))))
