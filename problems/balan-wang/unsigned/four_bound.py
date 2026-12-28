"""A rational and algebraic check of the best adjacent ratio at seven rows.

The sign enumeration is shared with the earlier four-dimensional score
calculation. Its optimizer and numerical arrays are not used.
"""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "four"))
import patterns


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


# Elements are a+b*f+c*k+d*f*k. Here f^2=f+1, k^2=f*k+(2*f+1).
# Arithmetic on pairs uses the first relation. No minimal polynomial
# assumption is needed. We check every divisor used for inversion.


def twice(x, y):
    a, b = x
    c, d = y
    return a * c + b * d, a * d + b * c + b * d


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def diff(x, y):
    return x[0] - y[0], x[1] - y[1]


def mul(x, y):
    a, b = x[:2], x[2:]
    c, d = y[:2], y[2:]
    t = twice(b, d)
    return add(twice(a, c), twice((1, 2), t)) + add(
        add(twice(a, d), twice(b, c)), twice((0, 1), t)
    )


def plus(x, y):
    return add(x[:2], y[:2]) + add(x[2:], y[2:])


def minus(x, y):
    return diff(x[:2], y[:2]) + diff(x[2:], y[2:])


zero = (0, 0, 0, 0)
one = (1, 0, 0, 0)
phi = (0, 1, 0, 0)
root = (0, 0, 1, 0)


def inv(x):
    if x == one:
        return one
    if x == (-1, 0, 0, 0):
        return x
    y = add(x[:2], twice(x[2:], (0, 1))) + (-x[2], -x[3])
    v = mul(x, y)
    require(v[2:] == (0, 0), "first norm")
    b = mul(y, (v[0] + v[1], -v[1], 0, 0))
    z = mul(b, x)
    require(z[0] != 0 and z[1:] == (0, 0, 0), "second norm")
    return tuple(Q(c, z[0]) for c in b)


# Exact order using both quadratic formulas. Evaluate sign(a+b*sqrt(d))
# in the base field only when cancellation makes the signs inconclusive.
def real_sign(x):
    return (x > 0) - (x < 0)


def signed_sum(sa, sb, delta):
    if not sa:
        return sb
    if not sb or sa == sb:
        return sa
    return sa * delta


def pair_sign(pair):
    a, b = pair
    return signed_sum(
        real_sign(2 * a + b), real_sign(b), real_sign((2 * a + b) ** 2 - 5 * b * b)
    )


def sign(x):
    b = x[2:]
    a = add(add(x[:2], x[:2]), twice((0, 1), b))
    # k=(f+sqrt(5+9*f))/2
    return signed_sum(
        pair_sign(a),
        pair_sign(b),
        pair_sign(diff(twice(a, a), twice((5, 9), twice(b, b)))),
    )


def table():
    # The list is in lexicographic order of triples. All entries are
    # absolute values. Their signs are tested separately.
    k = root
    c = mul(k, minus(phi, one))
    a = plus(one, mul(c, minus(phi, one)))
    b = mul(minus(mul(a, k), one), inv(c))
    d = mul(plus(k, one), minus(phi, one))
    e = minus(plus(k, one), phi)
    p = [
        one,
        a,
        b,
        a,
        one,
        c,
        k,
        k,
        c,
        one,
        d,
        a,
        e,
        d,
        one,
        one,
        d,
        a,
        c,
        e,
        d,
        k,
        one,
        k,
        c,
        phi,
        one,
        phi,
        one,
        one,
        phi,
        phi,
        one,
        one,
        phi,
    ]
    require(
        all(sign(minus(x, one)) >= 0 and sign(minus(k, x)) >= 0 for x in p),
        "winning magnitudes",
    )
    require(
        sign(minus(k, (Q(30204817747156, 10**13), 0, 0, 0))) > 0
        and sign(minus(k, (Q(30204817747157, 10**13), 0, 0, 0))) < 0,
        "root bracket",
    )
    return p


edges = [
    (i, j)
    for i, a in enumerate(patterns.S)
    for j, b in enumerate(patterns.S)
    if len(set(a) - set(b)) == 1
]


def equalities(z):
    for t in patterns.relations():
        signs = [z[i] * z[j] * x * y * f for (i, x), (j, y), f in t]
        require(abs(sum(signs)) == 1, "inconsistent signs")
        yield tuple(
            (i, j)
            for (_, i, j) in sorted(
                (signs[h] * sum(signs), u[0], v[0]) for h, (u, v, _) in enumerate(t)
            )
        )


def solve(columns):
    # Variables are nonnegative dual multipliers. Drop the first log
    # coordinate, which fixes the common scale of all the minors.
    q = len(columns)
    A = [
        list(row) + [one if k == 35 else zero]
        for k, row in enumerate(zip(*columns, strict=True))
        if k > 0
    ]
    require(0 < q <= 35 and len(A) == 35, "shape")
    for k in range(q):
        row = next((i for i in range(k, 35) if sign(A[i][k]) != 0), None)
        require(row is not None, "independent support")
        A[k], A[row] = A[row], A[k]
        s = inv(A[k][k])
        A[k] = [mul(x, s) if x != zero else zero for x in A[k]]
        for i in range(35):
            if i == k or A[i][k] == zero:
                continue
            d = A[i][k]
            for j in range(k, q + 1):
                if A[k][j] != zero:
                    A[i][j] = minus(A[i][j], mul(d, A[k][j]))
    v = [A[i][-1] for i in range(q)]
    require(all(sign(x) > 0 for x in v), "strict dual positivity")
    # Rebuild the full relation including the dropped coordinate.
    check = [zero] * 36
    for u, c in zip(v, columns, strict=True):
        for i, x in enumerate(c):
            if x != zero:
                check[i] = plus(check[i], mul(u, x))
    require(check == [zero] * 35 + [one], "dual identity")
    return v


def check(n, z, idx, p):
    require(
        type(idx) is list
        and all(type(i) is int and 0 <= i < 525 for i in idx)
        and idx == sorted(set(idx)),
        "indices",
    )
    winner = n == 6
    tests = list(equalities(z))
    require(len(tests) == 105 and len(edges) == 420, "constraints")
    cols = []
    for i, (u, v) in enumerate(edges):
        if i not in idx:
            continue
        if winner:
            require(p[u] == mul(p[v], root), "selected edge must be tight")
        c = [zero] * 36
        c[u] = minus(zero, one)
        c[v] = c[35] = one
        cols.append(c)
    for j, t in enumerate(tests):
        if winner:
            x, y, w = [mul(p[a], p[b]) for a, b in t]
            require(x == plus(y, w), "realization")
        else:
            x, y, w = plus(one, one), one, one
        if j + 420 not in idx:
            continue
        c = [zero] * 36
        for (a, b), g in zip(t, [x, minus(zero, y), minus(zero, w)], strict=True):
            c[a] = c[b] = g
        cols.append(c)
    sol = solve(cols)
    if winner:
        require(len(sol) == 35, "uniqueness")
        return "sharp"
    exponent = zero
    for i, v in zip(idx, sol, strict=True):
        if i >= 420:
            exponent = plus(exponent, plus(v, v))
    require(
        exponent[1:] == (0, 0, 0) and exponent[0] >= Q(17, 10), "insufficient exponent"
    )
    return str(exponent[0])


def run(data):
    p = table()
    classes = list(patterns.classes())
    require(type(data) is list and len(data) == len(classes) == 11, "classes")
    require(sum(len(s) for _, s in classes) == 908, "normalized patterns")
    require(3021**10 < 2**17 * 1000**10, "strict gap")
    for i, ((z, orbit), idx) in enumerate(zip(classes, data, strict=True)):
        print(
            i, patterns.code(z), len(orbit), len(idx), check(i, z, idx, p), flush=True
        )
    print("3.0204817747156 < minimum < 3.0204817747157")


if __name__ == "__main__":
    run(json.loads((ROOT / "dual.json").read_bytes()))
