"""Exact optima for five fixed real Paley projective classes.

For p=29,37 run with a scratch directory for the C++17 coverage/checking
programs. Every run rebuilds the programs and repeats both integer screens.
The smaller primes need only the Python standard library.
"""

import argparse
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path

from verify import need, positive

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "design"))
from check_paley import below, charpoly, check_coverage, indices, seidel
from replay_paley import PALEY, contents
from shortlist import screened


def bound(p, c, q, sign):
    """Integer numerator and denominator of a spectral bound for every m-block."""
    m = (p + 1) // 2
    r = 10**50
    s = isqrt(p * r * r)
    a, b = q.numerator, q.denominator
    d = b * r * (p - 1)
    M = [
        [
            a * r * (p - 1)
            + (b - a) * (r * (p * (i == j) - 1) + s * c[i][j] + sign * m * (i == j))
            for j in range(p)
        ]
        for i in range(p)
    ]
    return M, d


def shift(pair, b, t):
    M, d = pair
    return [
        [t.denominator * M[i][j] - t.numerator * d * (i == j) for j in b] for i in b
    ]


def det(a):
    # Determinants by expansion with one entry per subset.
    sums = {0: 1}
    for row in a:
        layer = {}
        for mask, u in sums.items():
            for j, x in enumerate(row):
                if not mask >> j & 1:
                    z = mask | (1 << j)
                    v = -u if (mask >> j).bit_count() % 2 else u
                    layer[z] = layer.get(z, 0) + x * v
        sums = layer
    return sums[(1 << len(a)) - 1]


def probe(p, c, b, q):
    """Certified lower bound and an integer column of the shifted adjugate."""
    pair = bound(p, c, q, -1)
    d = 10**35
    lo, hi = 0, d
    while hi > lo + 1:
        k = (lo + hi) // 2
        if positive(shift(pair, b, Fraction(k, d))):
            lo = k
        else:
            hi = k
    l = Fraction(lo, d)
    z = shift(pair, b, l)
    need(positive([row[:] for row in z]), "failed lower pivot")
    return l, [
        (-1) ** i * det([row[:i] + row[i + 1 :] for row in z[1:]])
        for i in range(len(b))
    ]


def rayleigh(p, c, b, v, q):
    f, d = bound(p, c, q, 1)
    num = sum(
        x * y * f[i][j]
        for i, x in zip(b, v, strict=True)
        for j, y in zip(b, v, strict=True)
    )
    return Fraction(num, d * sum(x * x for x in v))


SMALL = {
    5: (37821431423554, (0, 1, 4), 358570173636),
    13: (8244372267573, (0, 1, 3, 5, 6, 9, 11), 54081001321),
}


def small(p):
    a, b, floor = SMALL[p]
    c = seidel(p)
    mid = Fraction(a, 10**14)
    left, right = mid - Fraction(1, 10**12), mid + Fraction(1, 10**12)
    lo, hi = Fraction(floor, 10**12), Fraction(floor + 1, 10**12)
    need(0 < left < right < 1 and 0 < lo < hi, "small parameters")
    l, v = probe(p, c, b, mid)
    need(l > lo**2, "midpoint lower bound")
    # A fixed probe gives an affine function of q. Test both endpoints.
    for outer, edge in [(0, left), (1, right)]:
        _, u = probe(p, c, b, edge)
        for q in (outer, edge):
            need(rayleigh(p, c, b, u, Fraction(q)) < l, "outside interval")
        need(rayleigh(p, c, b, v, edge) < hi**2, "inside interval")
    orbit = {
        tuple(sorted((i * s * s + t) % p for i in b))
        for s in range(1, p)
        for t in range(p)
    }
    endpoints = [bound(p, c, q, -1) for q in (left, right)]
    count = 0
    for h in combinations(range(p), len(b)):
        if h not in orbit:
            for pair in endpoints:
                need(positive(shift(pair, h, hi**2)), f"unexpected active set {h}")
            count += 1
    need(count + len(orbit) == comb(p, len(b)), "count")
    need((len(orbit), count) == {5: (5, 5), 13: (78, 1638)}[p], "table orbit counts")
    return f"p={p}  w=({a} +/- 100)/10^14  {floor}/10^12 < Omega < {floor + 1}/10^12  active={len(orbit)}  others={count}"


def reflect(coef):
    return [(-1) ** i * x for i, x in enumerate(coef)]


def value(f, x):
    v = 0
    for a in f:
        v = v * x + a
    return v


def shifted_coeffs(f, x):
    n = len(f) - 1
    return [
        value([u * comb(n - j, k) for j, u in enumerate(f[: n - k + 1])], x)
        for k in range(n + 1)
    ]


def lower_interval(f, x, y):
    """Bound below on [x,y] assuming x>0, coefficient by coefficient."""
    n = len(f) - 1
    return sum(a * (x if a >= 0 else y) ** (n - j) for j, a in enumerate(f))


def light(p, c, s, j, lo, hi, d):
    """Isolate the simple top root of det(zI+C_B), check the exterior component."""
    need(0 <= j <= p and not (s >> j) & 1, "bad exterior label")
    P = reflect(charpoly(s, p, c))
    Q = reflect(charpoly(s | 1 << j, p, c))
    n = len(P) - 1
    D = [(n - i) * u for i, u in enumerate(P[:-1])]
    R = 10**65
    a = isqrt(p * ((d * d - hi * hi) * R) ** 2) // (d * d)
    b = isqrt(p * ((d * d - lo * lo) * R) ** 2) // (d * d) + 1
    need(
        0 < a < b and value(P, Fraction(a, R)) < 0 < value(P, Fraction(b, R)),
        "root bracket",
    )
    while b > a + 1:
        mid = (a + b) // 2
        if value(P, Fraction(mid, R)) < 0:
            a = mid
        else:
            b = mid
    x, y = Fraction(a, R), Fraction(b, R)
    need(all(u > 0 for u in shifted_coeffs(P, x)[1:]), "root isolation")
    need(all(u > 0 for u in shifted_coeffs(reflect(P), x)), "opposite root")
    need(
        p * (d * d - hi * hi) ** 2 * R * R
        < a * a * d**4
        < b * b * d**4
        < p * (d * d - lo * lo) ** 2 * R * R,
        "score isolation",
    )
    deriv = lower_interval(D, x, y)
    need(deriv > 0, "simple root")
    ratio = -lower_interval(Q, x, y) / deriv / Fraction(lo, d) ** 2
    need(0 <= ratio < 1, "no light exterior")
    return -((-100000 * ratio.numerator) // ratio.denominator)


def large(p, active, others, r):
    c = seidel(p)
    w, lo, hi, d = (r[k] for k in ("witness", "lo", "hi", "den"))
    need(
        r["p"] == p and all(type(q) is int for q in (w, lo, hi, d)) and 0 < lo < hi < d,
        "bracket",
    )
    need(
        w in active and all(u * d * d > v * hi * hi for _, u, v in others), "screen gap"
    )
    A = charpoly(w, p, c)
    tied = []
    for s in active:
        g = charpoly(s, p, c)
        if g == A or g == reflect(A):
            tied.append(s)
        else:
            need(below(g, hi, d, p), f"other spectrum {s}")
    B = w if p != 37 else w ^ ((1 << (p + 1)) - 1)
    j = {17: 11, 29: 6, 37: 18}[p]
    top = light(p, c, B, j, lo, hi, d)
    # Validate the additional data reported in the article.
    witness, lower, den, ceiling = {
        17: (131807, 135043287, 10**10, 14542),
        29: (537050815, 68443769, 10**12, 7313),
        37: (137459788159, 4473894, 10**12, 85),
    }[p]
    need(tied == [witness] and top <= ceiling, "tie or exterior ceiling")
    need(
        (w, lo, hi, d) == (witness, lower, lower + 1, den), "different table endpoints"
    )
    return f"p={p}  w=1/{p}  {lo}/{d} < Omega < {hi}/{d}  tied={len(tied)}  B={indices(B, p)}  exterior={j}  ratio<={top}/100000"


def check(p, folder, compiler):
    if p in SMALL:
        return small(p)
    if p == 17:
        r = json.loads((PALEY / "p17.json").read_bytes())
        active = r["representatives"]
        check_coverage(p, active)
        return large(p, active, [], r)
    r = json.loads((PALEY / f"screen{p}.json").read_bytes())
    folder.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder, ignore_cleanup_errors=True) as tmp:
        path = Path(tmp)
        masks = path / f"p{p}.txt"
        masks.write_bytes(contents(p))
        for name in ("projective", "cross"):
            subprocess.run(
                [
                    compiler,
                    "-std=c++17",
                    "-O3",
                    str(ROOT / "design" / (name + ".cpp")),
                    "-o",
                    str(path / name),
                ],
                check=True,
            )
        total, active, others = screened(
            p, masks, path / "projective", path / "cross", 32
        )
        need(total == r["orbits"] and len(others) == 1, "replay screen")
        return large(p, active, others, r)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="+", choices=[5, 13, 17, 29, 37])
    parser.add_argument("--dir", type=Path, default=Path(".runs/paley_opt"))
    parser.add_argument("--compiler", default=os.environ.get("CXX", "c++"))
    args = parser.parse_args()
    for prime in args.primes:
        print(check(prime, args.dir, args.compiler), flush=True)
