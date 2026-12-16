"""Independent check of the printed tables, including both character signs.

Read the mathematical input from the TeX, compare with the JSON and use
a second set of symmetric-matrix coordinates. Compute all maximal minors
of each augmented matrix by subset recursion in the integral cyclic group
ring. Bound the resulting polynomials over the displayed root interval.
"""

import json
import math
import re
from itertools import combinations, permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled. Run python3 -I -B printed.py.")
here = Path(__file__).resolve().parent
lines = (here.parent / "matrix-weights.tex").read_text().splitlines()


def readints(s):
    return [int(x) for x in s.split(",")]


def table(label, n):
    i = lines.index(r"\label{" + label + "}")
    lo = lines.index(r"\midrule", i) + 1
    hi = lines.index(r"\bottomrule", lo)
    for ln in lines[lo:hi]:
        if ln == r"\midrule":
            continue
        assert ln.endswith("\\\\"), ln
        vals = [s.strip().replace("$", "") for s in ln[:-2].split("&")]
        assert len(vals) == n, ln
        if vals[0]:
            p = int(vals[0])
        yield [p] + vals[1:]


data = {
    p: {
        "prime": p,
        "dimension": d,
        "precision": 35,
        "letters": [],
        "bases": [],
        "pivots": [],
        "free": [],
    }
    for p, d in [(19, 3), (23, 3), (29, 3), (31, 2)]
}
for p, a, v, w in table("bases", 4):
    data[p]["letters"].append(int(a))
    data[p]["bases"].append([readints(col[1:-1]) for col in (v, w) if col])
for label in ("piv19", "piv29"):
    for p, b, j, f in table(label, 4):
        assert int(b) == len(data[p]["pivots"]) + 1
        data[p]["pivots"].append(
            [int(x, 24) for x in re.fullmatch(r"\\texttt\{([0-9a-n]+)\}", j).group(1)]
        )
        data[p]["free"].append(readints(f))
bounds = {}
for p, L, lb in table("brackets", 3):
    data[p]["left"] = int(L)
    bounds[p] = int(lb)


def independent(cols):
    k = len(cols)
    for rows in combinations(range(len(cols[0])), k):
        if sum(
            (-1) ** sum(perm[i] > perm[j] for i, j in combinations(range(k), 2))
            * math.prod(cols[i][rows[perm[i]]] for i in range(k))
            for perm in permutations(range(k))
        ):
            return True
    return False


for p, obj in data.items():
    assert obj["dimension"] in (2, 3) and obj["prime"] == p and obj["precision"] == 35
    assert obj == json.loads((here / f"p{p}.json").read_text())
    X = obj["letters"]
    B = obj["bases"]
    d = obj["dimension"]
    assert len(set(X)) == len(X) == len(B) and all(0 <= a < p for a in X)
    assert all(independent(block) for block in B)
    v = [col for block in B for col in block]
    assert any(independent(cols) for cols in combinations(v, d))
    assert len(v) ** 2 < p * d**2
    assert len(obj["pivots"]) == len(obj["free"]) == p // 2
    print(
        f"p={p} all printed data match JSON, full ranks, cost {len(v)}/{d}", flush=True
    )


# Construct univariate polynomials with integer coefficients by direct formulas.
def wave(j, odd=False):
    if j == 0:
        return [0] if odd else [2]
    n = j - int(odd)
    c = [0] * (n + 1)
    for r in range(1 + n // 2):
        t = math.comb(n - r, r)
        if not odd:
            t *= j
            assert t % (j - r) == 0
            t //= j - r
        c[n - 2 * r] = (-1) ** r * t
    return c


def dot(c, polys):
    return [
        sum(x * pol[j] for x, pol in zip(c, polys) if j < len(pol))
        for j in range(max(map(len, polys)))
    ]


def value(f, L, q):
    n = len(f) - 1
    return sum(c * L**i * q ** (n - i) for i, c in enumerate(f))


def enclose(f, L, q):
    n = len(f) - 1
    return tuple(
        sum(
            c * (L + int((c > 0) == upper)) ** i * q ** (n - i) for i, c in enumerate(f)
        )
        for upper in (False, True)
    )


def product(f, g):
    z = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            z[i + j] += x * y
    return z


def difference(f, g):
    assert len(f) == len(g)
    return [x - y for x, y in zip(f, g)]


# Compute all maximal minors simultaneously by recursion on column subsets
# for [pivot columns | negative of the free combination], with row tests
# v^T M v for v=e_i and e_i+e_j rather than individual entries.
# Kronecker substitution in the cyclic ring, base R and modulus R**p-1.
def piv_and_numerators(p, b, T, free, labels, cols):
    n = len(T)
    k = n // 2
    assert n == len(cols[0]) * 2 and sorted(set(T)) == T
    other = [i for i in range(len(cols)) if i not in T]
    assert len(other) == len(free)
    bound = (
        math.factorial(n)
        * max(abs(x) for row in cols for x in row) ** n
        * max(1, sum(map(abs, free)))
    )
    bits = (2 * bound + 1).bit_length()
    assert (1 << bits) - 1 > 2 * bound
    # All entries are coefficient lists, encoded at a base larger than
    # twice the bound for any final determinant coefficient. Reduction
    # modulo base**p - 1 is a ring homomorphism. At the end the centred
    # lift is unambiguous since B*(1+...+base**(p-1)) < (base**p-1)/2.
    N = p * bits
    mask = (1 << N) - 1
    digit = (1 << bits) - 1

    def unpack(x):
        y = x % mask
        if y > (mask // 2):
            y -= mask
        g = []
        for _ in range(p):
            v = y & digit
            v -= int(v >= 1 << (bits - 1)) << bits
            assert abs(v) <= bound
            g.append(v)
            y = (y - v) >> bits
        assert y == 0
        return g

    def shift(i, sgn):
        return (b * labels[i] * sgn % p) * bits

    def column(i, sgn, row):
        return cols[i][row], shift(i, sgn)

    blocks = [
        (
            [column(i, s, j) for i in T],
            [
                (-u * cols[i][j], shift(i, s))
                for i, u in zip(other, free)
                if u and cols[i][j]
            ],
        )
        for s in (1, -1)
        for j in range(k)
    ]
    last = 1 << n
    allmask = last * 2 - 1
    memo = [0] * allmask
    memo[0] = 1
    for A in range(1, allmask):
        r = A.bit_count()
        row, extra = blocks[r - 1]
        total = 0
        subset = A
        sign = 1
        if A & last:
            v = memo[A ^ last]
            for c, e in extra:
                total += c * (((v << e) & mask) + (v >> (N - e)))
            sign = -1
            subset ^= last
        while subset:
            j = subset.bit_length() - 1
            bit = 1 << j
            c, e = row[j]
            if c:
                v = memo[A ^ bit]
                total += sign * c * (((v << e) & mask) + (v >> (N - e)))
            sign = -sign
            subset ^= bit
        memo[A] = total
    denom = unpack(memo[last - 1])
    numer = [None] * len(cols)
    for j, i in enumerate(T):
        numer[i] = unpack((-1) ** (n - j - 1) * memo[allmask ^ (1 << j)])
    for u, i in zip(free, other):
        numer[i] = [u * t for t in denom]
    return denom, numer


for p, obj in data.items():
    q = 10 ** obj["precision"]
    L = obj["left"]
    h = p // 2
    d = obj["dimension"]
    C = [[1]] + [wave(j) for j in range(1, h + 1)]
    root = dot([1] * (h + 1), C)
    assert 0 < L < L + 1 < 2 * q
    assert value(root, L, q) < 0 < value(root, L + 1, q)
    k = d * (d + 1) // 2
    even = k % 2 == 0
    pols = C if even else [wave(j, True) for j in range(h + 1)]

    def project(g, even=even, h=h, pols=pols):
        assert all(g[i] == (1 if even else -1) * g[-i] for i in range(h + 1))
        return dot(g[: h + 1], pols)

    coords = [(i, j) for i in range(d) for j in range(i + 1)]
    # v^T M v at e_i and e_i+e_j determines a symmetric matrix in characteristic zero.
    tests = [(i,) for i in range(d)] + list(combinations(range(d), 2))
    labels = []
    cols = []
    entries = []
    blocks = []
    for a, B in zip(obj["letters"], obj["bases"]):
        blocks.append((a, len(labels), len(B)))
        for i, j in [(i, i) for i in range(len(B))] + list(
            combinations(range(len(B)), 2)
        ):
            v, w = B[i], B[j]
            labels.append(a)
            cols.append(
                [
                    sum(v[t] for t in test) * sum(w[t] for t in test) * (1 + (i != j))
                    for test in tests
                ]
            )
            entries.append([v[x] * w[y] + int(i != j) * v[y] * w[x] for x, y in coords])
    total_rows = total_blocks = total_pivots = 0
    lows = []
    for b, (T, free) in enumerate(zip(obj["pivots"], obj["free"]), 1):
        D, Y = piv_and_numerators(p, b, T, free, labels, cols)
        # Independently check both signs, every coefficient and matrix entry.
        for sign in (1, -1):
            for j in range(k):
                for t in range(p):
                    assert (
                        sum(
                            row[j] * yi[(t - sign * b * a) % p]
                            for row, yi, a in zip(entries, Y, labels)
                        )
                        == 0
                    )
                    total_rows += 1
        den = project(D)
        vals = [project(y) for y in Y]
        den2 = product(den, den)
        dl, du = enclose(den2, L, q)
        assert dl > 0
        total_pivots += 1
        for a, start, size in blocks:
            x = vals[start]
            minors = [product(x, den)]
            if size == 2:
                y, u = vals[start + 1 : start + 3]
                minors.append(difference(product(x, y), product(u, u)))
            for j, minor in enumerate(minors, 1):
                # Certify each lower bound including equality via cancellation.
                poly = [10**6 * x - bounds[p] * t for x, t in zip(minor, den2)]
                lo, hi = enclose(poly, L, q)
                assert bounds[p] * 25 > 10**6 and lo >= 0, (p, b, a, j)
                lows.append((bounds[p] + lo // du, b, a, j))
            total_blocks += 1
        print(f"p={p} b={b} certified", flush=True)
    print(
        f"p={p} exact coefficients both signs {total_rows}, square matrices invertible {total_pivots}, blocks {total_blocks}, leading minors {len(lows)}, weakest (millionths,b,a,size) {min(lows)}",
        flush=True,
    )
