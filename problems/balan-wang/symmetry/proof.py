"""Exact upper certificates for real projective designs with more symmetries than rows.
Standard library only. Targets for the Paley examples are the lower endpoints
of the earlier exact prime Paley computations. These are separate theorems.
"""

import argparse
import json
import sys
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path

from harmonic import supports

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "elliptic"))
from rate import PI, D, q, require, sinecos

# Winning examples where the maximum has the Paley support. The order-five
# case also has a consecutive support, so we use the consecutive formula.
PALEY = {
    7: F(54081001321, 10**12),
    9: F(135043287, 10**10),
    15: F(68443769, 10**12),
    19: F(4473894, 10**12),
}
UPPER = F(445, 10**8)
SCALE = 10**13


def consecutive(m):
    # Recover ||v||_2^(-1) for evaluation at the antipodal point, using the
    # trigonometric Lagrange cardinal products of the m consecutive nodes.
    n = 2 * m - 1
    s = [sinecos(PI * j / n)[0] for j in range(m)]
    c = [sinecos(PI * abs(2 * j - m + 1) / (2 * n))[1] for j in range(m)]
    total = q(0)
    for j in range(m):
        z = q(1)
        for i in range(m):
            if i != j:
                z = z * c[i] / s[abs(i - j)]
        total = total + z * z
    require(total.a > 0, "inverse norm")
    lo = isqrt(D * SCALE * SCALE // total.b)
    hi = isqrt(D * SCALE * SCALE // total.a) + 1
    require(hi - lo == 1, "antipodal bracket")
    return lo, hi


def reference(m):
    if m == 8:
        return "order 15", F(29099, 10**7)
    if m in PALEY:
        return "Paley", PALEY[m]
    if m in (16, 17, 18):
        return "upper bound", UPPER
    return "consecutive", F(consecutive(m)[0], SCALE)


def special(m, modes):
    n = 2 * m - 1
    support = {k % n for j in modes for k in (-j, j)}
    if m in (16, 17, 18):
        return False
    if m == 8:
        S = {j % n for j in (1, -1, 2, -2, 3, -3, 5, -5)}
    elif m in PALEY:
        # Take both scalar orbits into account, since the test is projective.
        S = {x * x % n for x in range(n)}
    else:
        S = {k * pow(2, -1, n) % n for k in range(1 - m, m, 2)}
    return any(support == {t * x % n for x in S} for t in range(1, n) if gcd(t, n) == 1)


def cosine(m):
    n = 2 * m - 1
    a = []
    for j in range(m):
        s = sinecos(PI * j / n)[0]
        r = 1 - 2 * s * s
        a.append((r.a, r.b))
    return a + a[:0:-1]


def dot(cost, k, c, n):
    return sum(int(v) * c[(k * i) % n][int(v > 0)] for i, v in enumerate(cost))


def ceiling(m, modes, tests, c):
    n = 2 * m - 1
    require(type(tests) is list and len(tests) > 0, "no test")
    vals = [F(0) for _ in modes]
    total = 0
    for test in tests:
        require(type(test) is list and len(test) == 2, "test format")
        p, v = test
        require(
            type(p) is int
            and p > 0
            and type(v) is list
            and len(v) == n
            and all(type(x) is int for x in v),
            "integer ray expected",
        )
        idx = [(i, z) for i, z in enumerate(v) if z]
        require(1 <= len(idx) <= m, "ray support")
        cost = [0] * n
        for i, x in idx:
            for j, y in idx:
                cost[(i - j) % n] += x * y
        for a, k in enumerate(modes):
            vals[a] += F(p * dot(cost, k, c, n), cost[0] * D)
        total += p
    return max(vals) / total


def verify(m, record):
    require(type(m) is int and 2 <= m <= 19, "dimension")
    require(
        type(record) is dict
        and set(record) == {"m", "classes"}
        and type(record["m"]) is int
        and record["m"] == m
        and type(record["classes"]) is list,
        "header",
    )
    kind, target = reference(m)
    allsets = list(supports(m))
    which = [f for f in allsets if special(m, f)]
    require(len(which) == int(kind != "upper bound"), "special support count")
    cand = [f for f in allsets if f not in which]
    require(len(cand) == len(record["classes"]), "test count")
    c = cosine(m)
    greatest = F(0)
    for modes, entry in zip(cand, record["classes"], strict=True):
        require(type(entry) is list and len(entry) == 2, "mode entry")
        labels, tests = entry
        require(
            type(labels) is list
            and all(type(k) is int for k in labels)
            and tuple(labels) == modes,
            "missing or unexpected support",
        )
        z = ceiling(m, modes, tests, c)
        require(z < target * target, f"failed m={m}, support {modes}")
        greatest = max(greatest, z)
    return len(cand), kind, target, greatest


# Counts, lower endpoints and rival ceilings in the paper's table.
# All bounds here are in units of 10^(-13), irrespective of table section.
TABLE = {
    2: (0, 7071067800000, 0),
    3: (0, 3585701700000, 0),
    4: (0, 1527023700000, 0),
    5: (0, 592978700000, 0),
    6: (1, 218796400000, 127510000000),
    7: (3, 540810000000, 119630000000),
    8: (2, 29099000000, 27370000000),
    9: (9, 135043200000, 20270000000),
    10: (13, 3207928000, 1441020000),
    11: (4, 1081639400, 397800000),
    12: (41, 361953230, 317420000),
    13: (39, 120367870, 66770000),
    14: (26, 39819270, 23340000),
    15: (245, 684437690, 673090000),
    16: (429, 0, 41240000),
    17: (74, 0, 44310000),
    18: (135, 0, 43420000),
    19: (2703, 44738940, 44330000),
}


def check_table(m, cnt, target, rival):
    count, lower, upper = TABLE[m]
    require(count == cnt and lower <= target * SCALE, "reference or class count")
    require(not count or rival * SCALE**2 < upper**2, "reported rival upper endpoint")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="*")
    a = p.parse_args()
    for path in a.files or [
        Path(__file__).with_name("orders") / f"order-{2 * m - 1:02}.json"
        for m in range(2, 20)
    ]:
        data = json.loads(path.read_text())
        m = data["m"]
        if not a.files:
            require(
                type(m) is int and path.name == f"order-{2 * m - 1:02}.json",
                "expected dimension",
            )
        cnt, kind, target, w = verify(m, data)
        check_table(m, cnt, target, w)
        print(
            m,
            cnt,
            kind,
            target,
            "largest rival upper in units of 10^-13:",
            isqrt((w.numerator * SCALE * SCALE) // w.denominator) + 1 if w else 0,
            flush=True,
        )
