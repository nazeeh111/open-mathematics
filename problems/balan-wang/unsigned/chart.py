"""An independent, division-free check of the displayed seven-row matrix.

Compute in Z[X] modulo X^4-X^3-5X^2-3X-1. Multiply the entire chart and
the normalized minor list separately by X+2 to clear phi=(X^2-1)/(X+2).
"""

from itertools import combinations, permutations
from fractions import Fraction as Q


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def add(*p):
    return tuple(sum(t) for t in zip(*p, strict=True))


def neg(p):
    return tuple(-x for x in p)


def times(p, q):
    r = [0] * 7
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    for i in (6, 5, 4):
        for j, c in enumerate([1, 3, 5, 1]):
            r[i - 4 + j] += c * r[i]
    return tuple(r[:4])


def determinant(rows):
    n = len(rows)
    ans = (0, 0, 0, 0)
    for perm in permutations(range(n)):
        s = (-1) ** sum(a > b for a, b in combinations(perm, 2))
        product = (s, 0, 0, 0)
        for i, j in enumerate(perm):
            product = times(product, rows[i][j])
        ans = add(ans, product)
    return ans


def verify():
    x = (0, 1, 0, 0)
    zero = (0, 0, 0, 0)
    t = (2, 1, 0, 0)
    f = (-1, 0, 1, 0)
    k = times(t, x)
    c = times(x, add(f, neg(t)))
    a = add(t, times(x, add(t, t, neg(f))))
    b = add(f, f, neg(t), times(x, add(f, f, neg(t), neg(t), neg(t))))
    d = add(c, f, neg(t))
    e = add(k, t, neg(f))
    expected = [
        t,
        a,
        b,
        a,
        t,
        c,
        k,
        k,
        c,
        t,
        d,
        a,
        e,
        d,
        t,
        t,
        d,
        a,
        c,
        e,
        d,
        k,
        t,
        k,
        c,
        f,
        t,
        f,
        neg(t),
        t,
        f,
        neg(f),
        neg(t),
        t,
        f,
    ]
    D = [[t, neg(c), a], [d, neg(k), b], [a, neg(k), a], [c, neg(c), t]]
    C = [[t if i == j else zero for j in range(3)] for i in range(3)] + D
    A = [[neg(row[j]) for row in D] for j in range(3)] + [
        [t if i == j else zero for j in range(4)] for i in range(4)
    ]
    triples = list(combinations(range(7), 3))
    for B, p in zip(triples, expected, strict=True):
        m = determinant([C[i] for i in B])
        n = determinant([A[i] for i in range(7) if i not in B])
        check(m == times(t, times(t, p)), "displayed signed table")
        check(n in {times(t, m), neg(times(t, m))}, "complement")
    edges = [
        (a, b)
        for a in range(35)
        for b in range(35)
        if len(set(triples[a]) & set(triples[b])) == 2
    ]
    active = [
        i
        for i, (a, b) in enumerate(edges)
        if expected[a] in {k, neg(k)} and expected[b] in {t, neg(t)}
    ]
    check(
        active
        == [72, 77, 82, 83, 84, 91, 93, 94, 253, 255, 262, 263, 277, 283, 285, 286],
        "extremal edges",
    )
    # Direct enclosure of the values of every distinct polynomial.
    lo, hi = (Q(z, 10**13) for z in (30204817747156, 30204817747157))

    def poly(q):
        return q**4 - q**3 - 5 * q * q - 3 * q - 1

    check(poly(lo) < 0 < poly(hi), "root")
    for p in {a, b, c, d, e, f}:
        pmin = sum(v * (lo if v > 0 else hi) ** j for j, v in enumerate(p))
        pmax = sum(v * (hi if v > 0 else lo) ** j for j, v in enumerate(p))
        check(hi + 2 < pmin and pmax < 3 * (lo + 2), "strictly internal magnitude")
    return active


if __name__ == "__main__":
    print("35 signed triples, 35 complementary minors, tight directed edges", verify())
