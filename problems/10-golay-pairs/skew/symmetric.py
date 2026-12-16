"""Direct finite checks for Stack+ packet 99d86395. Python 3, standard library only.

Run python3 -B replay.py. All lag sums here are ordinary (no wraparound).
No project code or data are loaded. Bounds are finite and do not prove the theorem.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt

T = (-1, 0, 1)
B = (-1, 1)


def energy(x):
    return sum(a*a for a in x)


def lags(x):
    return tuple(sum(a*b for a, b in zip(x, x[k:])) for k in range(1, len(x)))


def opposite(u):
    return tuple(-v for v in u)


def sub(v, u):
    return tuple(b-a for b, a in zip(v, u))


def sites(points, row):
    return [(p, x) for p, x in zip(points, row) if x]


def reflects(s, symmetric=True):
    # The least and greatest occupied sites in lex order determine the centre.
    if not s:
        return True
    t = tuple(a+b for a, b in zip(s[0][0], s[-1][0]))
    table = dict(s)
    for p, x in s:
        q = sub(t, p)
        if q != p and table.get(q) != (x if symmetric else -x):
            return False
    return True


def check_symmetric(f, g):
    """Input lists of (point, sign), sorted by lex order, for complementary rows."""
    assert reflects(f)
    w = len(f)+len(g)
    m = isqrt(w)
    if w <= 2:
        assert len(f) <= 1 and len(g) <= 1
    elif m*m == w:
        t = tuple(a+b for a, b in zip(f[0][0], f[-1][0]))
        assert all(tuple(2*u for u in p) != t for p, _ in f)
        if any(a % 2 for a in t):
            assert m <= 2
    else:
        assert w == 5 and len(f) == 2 and len(g) == 3
        (x, a), (y, b) = f
        (u, c), (v, d), (z, e) = g
        assert a == b and c == -e and abs(d) == 1
        assert sub(y, x) == sub(z, u) and sub(v, u) == sub(z, v)
    return w


def square_factors(f, g, m):
    # f starts/ends at +1. After centring and doubling, its positive extreme
    # exponent is s, so a,b have span s. Fix monic leading coefficients.
    s = len(f)-1
    target = tuple(f[(k+s)//2] if (k+s) % 2 == 0 else 0 for k in range(1, s+1))
    def options(sign):
        # Each endpoint has energy 1 by the extreme lag. At our finite bound
        # m <= 5, so interior energy is at most 3, giving only 0 and +/-1.
        assert 2 <= m <= 5
        for occupied in combinations(range(1, s), m-2):
            for signs in product(B, repeat=m-2):
                row = [sign]+[0]*(s-1)+[1]
                for j, val in zip(occupied, signs):
                    row[j] = val
                if energy(row) == m and lags(row) == tuple(sign*v for v in target):
                    yield row
    monic_g = [g[-1]*g[k//2] if k % 2 == 0 else 0 for k in range(2*s+1)]
    for a, b in product(options(1), options(-1)):
        conv = [0]*(2*s+1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                conv[i+j] += x*y
        if conv == monic_g:
            return True
    return False


def lines(max_span=12):
    # For positive spans the largest lag forces both spans equal. Translate
    # minima to 0 and independently change signs to make left endpoints +1.
    totals = Counter()
    n_g = n_f = 0
    for s in range(1, max_span+1):
        points = [(i,) for i in range(s+1)]
        index = defaultdict(list)
        for free in product(T, repeat=s//2):
            f = (1,) + free
            f += f[::-1] if s % 2 else f[-2::-1]
            assert len(f) == s+1 and f == f[::-1]
            index[opposite(lags(f))].append(f)
            n_f += 1
        for middle in product(T, repeat=s-1):
            for last in B:
                g = (1,) + middle + (last,)
                n_g += 1
                for f in index.get(lags(g), ()):
                    w = check_symmetric(sites(points, f), sites(points, g))
                    totals[w] += 1
                    if isqrt(w)**2 == w:
                        assert square_factors(f, g, isqrt(w))
    print(f"line spans 1..{max_span}, {n_f} symmetric rows, {n_g} partners, matches by weight {dict(sorted(totals.items()))}")


def box(shape):
    # All placements, signs, empty/degenerate cases included. A lag is a
    # vector, represented by its lexicographically positive orientation.
    points = tuple(product(*(range(n) for n in shape)))
    pairs = defaultdict(list)
    for i, j in combinations(range(len(points)), 2):
        pairs[sub(points[j], points[i])].append((i, j))
    def vector(row):
        return tuple(sum(row[i]*row[j] for i, j in group) for group in pairs.values())
    index = defaultdict(list)
    for row in product(T, repeat=len(points)):
        f = sites(points, row)
        if reflects(f):
            index[opposite(vector(row))].append(f)
    totals = Counter()
    for row in product(T, repeat=len(points)):
        for f in index.get(vector(row), ()):
            totals[check_symmetric(f, sites(points, row))] += 1
    print(f"box {shape}, {3**len(points)} rows, matches by weight {dict(sorted(totals.items()))}")


def split(x, y):
    n = len(x)
    assert all(x[i]*y[i] == -x[n-1-i]*y[n-1-i] for i in range(n))
    u = tuple((a-b)//2 for a, b in zip(x, reversed(y)))
    v = tuple((a+b)//2 for a, b in zip(y, reversed(x)))
    assert all(abs(a) == abs(b) for a, b in zip(u, v))
    a = tuple((i+j)//2 for i, j in zip(u, v))
    b = tuple((i-j)//2 for i, j in zip(u, v))
    assert all(i in T and j in T and i*j == 0 for i, j in zip(a, b))
    assert energy(a)+energy(b) == n//2 and lags(a) == opposite(lags(b))
    return a, b


def binary(max_n=16):
    # Ordered pairs, all signs and all reversals. Only the first row of a
    # pair is indexed by its positive lag vector. No parity filter is applied.
    for n in range(2, max_n+1):
        points = tuple((i,) for i in range(n))
        index = defaultdict(list)
        for x in product(B, repeat=n):
            index[lags(x)].append(x)
        count = sym = away = 0
        for vec, xs in index.items():
            for x, y in product(xs, index.get(opposite(vec), ())):
                count += 1
                a, b = split(x, y)
                aa, bb = sites(points, a), sites(points, b)
                for f, g in ((aa, bb), (bb, aa)):
                    if reflects(f):
                        sym += 1
                        assert check_symmetric(f, g) == n//2
                        assert n <= 10 or isqrt(n//2)**2 == n//2
                    if reflects(f, symmetric=False):
                        away += 1
                        assert n <= 10
        if count:
            print(f"binary n={n}, ordered pairs {count}, symmetric split rows {sym}, skew away {away}")
    x = (1,-1,-1,-1,1,-1,1,-1,-1,1)
    y = (1,-1,-1,-1,-1,-1,-1,1,1,-1)
    assert lags(x) == (-3,0,-1,0,1,2,-1,-2,1) == opposite(lags(y))
    a, b = split(x, y)
    assert a == (1,-1,-1,0,0,0,0,0,0,0) and b == (0,0,0,0,1,0,1,0,0,0)
    assert 170//2 == 5*17 and 9**2 < 85 < 10**2
    print("Displayed length-ten example and weight arithmetic at 170 verified.")


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled."
    lines()
    for shape in ((3, 3), (4, 3), (3, 2, 2)):
        box(shape)
    binary()
