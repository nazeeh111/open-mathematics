"""Recompute the support upper comparisons by a different exact method.

No code from the proposers or first verifier. Enumerate unquotiented spectra
up to sign using bit sets, then check the covered unit orbits. Cosine bounds
use a Chebyshev sign test. The floats here only suggest initial brackets.
"""

import itertools
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path


def need(condition, why):
    if not condition:
        raise ValueError(why)


def poly(x, d, m):
    a, b = 1, x
    f = d + 2 * x
    for j in range(2, m):
        a, b = b, 2 * x * b - d * d * a
        f = d * f + 2 * b
    return f


def bounds(m):
    n = 2 * m - 1
    d = 10**36 + 1
    spans = [(d, d)]
    for j in range(1, m):
        guess = round(d * math.cos(math.tau * j / n))
        lo, hi = guess - 10**25, guess + 10**25
        s = poly(lo, d, m)
        need(s * poly(hi, d, m) < 0, "no bracket")
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if poly(mid, d, m) * s > 0:
                lo = mid
            else:
                hi = mid
        need(
            -d < lo < hi < spans[-1][0] and poly(lo, d, m) * poly(hi, d, m) < 0,
            "cosine root count",
        )
        spans.append((lo, hi))
    return d, spans + spans[:0:-1]


def score(m):
    d, co = bounds(m)
    n = 2 * m - 1
    sums = [Q(), Q()]
    for side in (0, 1):
        for j in range(m):
            num, den = 1, 1
            for k in range(m):
                if k == j:
                    continue
                a = m - 1 - 2 * k
                num *= (
                    d + (1 - 2 * (a % 2)) * co[(m * a) % n][1 - side if a % 2 else side]
                )
                den *= d - co[(j - k) % n][side]
            sums[side] += Q(num, den)
    need(sums[1] >= sums[0] > 0, "sums")
    z = [math.isqrt(10**26 * v.denominator // v.numerator) for v in sums]
    need(z[0] == z[1], "not decisive")
    return z[0]


def classify(m):
    n = 2 * m - 1
    lam = {
        7: (54081001321, 12),
        8: (29099, 7),
        9: (135043287, 10),
        15: (68443769, 12),
        19: (4473894, 12),
    }
    if m in (16, 17, 18):
        return None, Q(445, 10**8)
    if m == 8:
        W = {1, 2, 3, 5, -1, -2, -3, -5}
    elif m in lam:
        W = {j * j for j in range(n)}
    else:
        W = set(range(1 - m, m, 2))
    if m in lam:
        z, e = lam[m]
        ref = Q(z, 10**e)
    else:
        ref = Q(score(m), 10**13)
    return frozenset(x % n for x in W), ref


def check(path):
    r = json.loads(path.read_bytes())
    m = r["m"]
    need(type(m) == int and 2 <= m <= 19, "dimension")
    n = 2 * m - 1
    d, co = bounds(m)

    def orbit(s):
        return {
            frozenset(x * i % n for x in s) for i in range(1, n) if math.gcd(n, i) == 1
        }

    win, target = classify(m)
    seen = orbit(win) if win else set()
    for f, probes in r["classes"]:
        need(
            type(f) is list
            and all(type(x) == int and 0 <= x < m for x in f)
            and f == sorted(set(f)),
            "mode list",
        )
        S = frozenset((k * i) % n for k in f for i in (-1, 1))
        need(len(S) == m and S not in seen, "duplicate class or winner")
        seen.update(orbit(S))
        rhs = {k: Q(0) for k in f}
        total = 0
        for p, v in probes:
            need(
                type(p) == int
                and p > 0
                and len(v) == n
                and all(type(z) == int for z in v),
                "integers",
            )
            w = {j: x for j, x in enumerate(v) if x}
            need(0 < len(w) <= m, "number of nonzeros")
            den = d * sum(x**2 for x in w.values())
            for k in f:
                z = sum(
                    v1 * v2 * co[k * (i - j) % n][int(v1 * v2 > 0)]
                    for i, v1 in w.items()
                    for j, v2 in w.items()
                )
                rhs[k] += Q(p * z, den)
            total += p
        need(total and max(rhs.values()) < total * target**2, ("upper comparison", f))
    # Cross-check all supports before quotienting or applying the congruence condition.
    divs = [i for i in range(2, n) if n % i == 0]
    count = 0
    for h in itertools.combinations(range(1, m), m // 2):
        s = frozenset(list(h) + [n - i for i in h] + [0] * (m % 2))
        for t in divs:
            v = [0] * t
            for k in s:
                v[k % t] += 1
            if min(v) < m // t or max(v) > (m + t - 1) // t:
                break
        else:
            count += 1
            need(s in seen, "missing eligible set")
    need(len(seen) == count, "unexpected additional set")
    print(m, count, len(r["classes"]), target, flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for p in sys.argv[1:]:
            check(Path(p))
    else:
        for m in range(2, 20):
            f = Path(__file__).with_name("orders") / f"order-{m * 2 - 1:02}.json"
            need(json.loads(f.read_text())["m"] == m, "wrong filename")
            check(f)
