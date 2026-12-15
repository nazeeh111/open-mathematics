"""Exact checks of the biased local product inequality and validation.

The factor bounds and the Taylor remainder are checked separately with
rationals, including cases in which the signed linear part is negative.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod
import json
from pathlib import Path
import sys

from check import require


def avg(values):
    return sum(values, Q()) / len(values)


def lower_root(v):
    """A lower bound, so a passing comparison cannot hide a small violation."""
    return Q(isqrt((v.numerator << 64) // v.denominator), 1 << 32)


def moment(z, h, mu):
    v = avg([u*u for u in h]) - avg(h)**2
    m = avg(h)
    val = avg([a*b for a, b in zip(z, h)])
    c = val-mu*m
    D = avg(list(map(abs, z)))-mu
    require(c*c <= v*(mu+D), "conditional second moment")
    excess = max(0, abs(val)-mu)
    require(excess <= D and excess**2 <= v*D, "centered factor bound")
    pos = avg([max(0, a) for a in z])
    neg = avg([max(0, -a) for a in z])
    require(pos-neg == mu and 2*neg == D, "signed parts")
    if pos:
        mask = [max(-a, 0) - neg/pos * max(a, 0) for a in z]
        require(avg(mask) == 0 and avg([a*a for a in mask]) <= D, "variance")
        require(all(a >= -b for a, b in zip(mask, z)), "minorant")
    if mu and D <= mu:
        r = max(Q(-1), min(Q(1), val/mu))
        require(abs(c-mu*(r-m)) == excess, "clipping")
    else:
        r = m
        require(c*c <= 2*v*D, "unclipped remainder")
    require(mu*(r-m)**2 <= 2*v, "change of means")
    return m, v, D, c, r


def check_product(mu, value, stats):
    m, v, D, c, r = zip(*stats)
    omit = [prod(m[:i]+m[i+1:]) for i in range(len(m))]
    linear = mu*prod(m) + sum(a*b for a, b in zip(omit, c))
    pairs = tuple(combinations(range(len(m)), 2))
    require((value-linear)**2 <= sum(v[i]*v[j] for i, j in pairs),
            "orthogonality of the higher terms")
    first = prod(m) + sum(a*(b-z) for a, b, z in zip(omit, r, m))
    bound = sum(abs((r[i]-m[i])*(r[j]-m[j])) for i, j in pairs)
    require(abs(prod(r)-first) <= bound, "product remainder")
    pair_term = 3*sum(lower_root(v[i]*v[j]) for i, j in pairs)
    for j in range(len(m)):
        rhs = mu + min(D[j], lower_root(v[j]*D[j])) + pair_term
        rhs += sum(lower_root(2*v[i]*D[i])+lower_root(v[i]*D[j])
                   for i in range(len(m)) if i != j)
        require(abs(value) <= rhs, "final biased product inequality")
        if mu <= D[j]:
            require(all(c[i]**2 <= v[i]*(D[i]+D[j])
                        for i in range(len(m))), "dominant excess")
        else:
            require(abs(c[j]-mu*(r[j]-m[j])) <= D[j], "distinguished factor")
    return linear


def binary_cubes():
    # Full three-bit sign cube. Orient the target to nonnegative mean.
    xs = list(product(range(2), repeat=3))
    factors = [tuple(map(Q, v)) for v in ((1, 1), (-1, 1), (1, 0),
               (-1, 0), (Q(1, 2), -1))]
    labels = list(product(range(len(factors)), repeat=3))
    products = [tuple(prod(factors[k][x[j]] for j, k in enumerate(h))
                      for x in xs) for h in labels]
    trials = negative = 0
    for signs in product((-1, 1), repeat=8):
        if sum(signs) < 0:
            continue
        mu = avg(signs)
        records = []
        for j in range(3):
            z = [avg([s for x, s in zip(xs, signs) if x[j] == a]) for a in (0, 1)]
            records.append([moment(z, h, mu) for h in factors])
        for labels_now, pred in zip(labels, products):
            stats = [row[k] for row, k in zip(records, labels_now)]
            value = avg([a*b for a, b in zip(signs, pred)])
            linear = check_product(mu, value, stats)
            trials += 1
            negative += int(linear < -mu)
    return dict(products=trials, distinguished_choices=3*trials,
                linear_below_negative_bias=negative)


def skew():
    # One positive row and column, with remaining diagonal entries positive.
    # Both one-factor excesses vanish, but the product beats the bias.
    xs = list(product(range(4), repeat=2))
    F = [1 if (i == 0 or j == 0 or i == j) else -1 for i, j in xs]
    mu = avg(F)
    h = tuple(map(Q, (-1, 1, 1, 1)))
    z = [avg([v for x, v in zip(xs, F) if x[0] == a]) for a in range(4)]
    stats = moment(z, h, mu)
    value = avg([s*h[i]*h[j] for (i, j), s in zip(xs, F)])
    linear = check_product(mu, value, [stats, stats])
    require(mu == Q(1, 4) and stats[2] == 0 and value == -Q(1, 2), "skew fixture")
    require(linear == -Q(5, 16), "negative linear obstruction")
    return dict(mean=str(mu), D=str(stats[2]), linear=str(linear), product=str(value))


def validation():
    count = 0
    for m in range(1, 65):
        require((1-Q(1, m))**(4*m) <= Q(1, 16), "false pass mass")
        for numerator in range(65):
            e = Q(numerator, 64)
            require((1-e)**(4*m) >= 1-4*m*e, "union estimate")
            count += 1
    hit = Q(2, 3)*Q(15, 16)
    bound = 1 - (1-hit)**2 - Q(2, 16)
    require(bound == Q(47, 64) and bound > Q(2, 3), "two attempts")
    return dict(validation_cases=count, success_lower=str(bound))


def report():
    return dict(local=binary_cubes(), skew=skew(), selection=validation())


if __name__ == "__main__":
    data = report()
    record = json.dumps(data, sort_keys=True, indent=2) + "\n"
    target = Path(__file__).with_name("bias.json")
    if sys.argv[1:] == ["--write"]:
        target.write_text(record)
    require(target.read_text() == record, "different record")
    print(data)
