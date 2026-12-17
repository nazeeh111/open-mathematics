"""Arithmetic checks for the uniform three-to-one construction.

The positive square roots of the nodes are the positive zeros of
Im(1 + i x)^p / x. Count all roots by the degree in x^2. Isolate them
using integer signs, then bound the symmetric moments and Schur pivots
with outward-rounded integer intervals. No trigonometric library is used.
"""

from math import comb


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


BITS = 384
UNIT = 1 << BITS
ONE = (UNIT, UNIT)
ZERO = (0, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def mul(x, y):
    a, b = x
    c, d = y
    t = (a * c, a * d, b * c, b * d)
    return min(t) // UNIT, -(-max(t) // UNIT)


def inv(x):
    a, b = x
    require(a > 0 or b < 0, "denominator interval includes zero")
    return UNIT**2 // b, -(-(UNIT**2) // a)


def product(xs):
    p = ONE
    for x in xs:
        p = mul(p, x)
    return p


def roots(p):
    """Return disjoint intervals for every positive tangent magnitude."""
    h = p // 2
    coeff = [(-1) ** k * comb(p, 2 * k + 1) for k in range(h + 1)]

    def sign(a, b):
        # Sign at x = a / b, with a nonnegative and b positive.
        n, d = a * a, b * b
        num, den = coeff[-1], 1
        for c in reversed(coeff[:-1]):
            den *= d
            num = num * n + c * den
        require(num != 0, "refine the mesh")
        return num > 0

    n = 8 * p
    xs = [UNIT * j // (n - j) for j in range(n)]
    changes = [x for x in range(1, n) if sign(xs[x - 1], UNIT) != sign(xs[x], UNIT)]
    require(len(changes) == h, (p, "root count"))
    result = []
    for j in changes:
        a, b = xs[j - 1], xs[j]
        left = sign(a, UNIT)
        while b - a > 1:
            m = (a + b) // 2
            if sign(m, UNIT) == left:
                a = m
            else:
                b = m
        require(a > 0 and sign(a, UNIT) != sign(b, UNIT), (p, j))
        require(not result or result[-1][1] < a, "overlapping intervals")
        result.append((a, b))
    return result


def positive_pivots(M):
    """Symmetric elimination without pivoting on the negated real block."""
    for k, row in enumerate(M):
        require(row[k][0] > 0, (k, "positive pivot"))
        recip = inv(row[k])
        for i in range(k + 1, len(M)):
            fac = mul(M[i][k], recip)
            for j in range(k + 1, len(M)):
                M[i][j] = add(M[i][j], neg(mul(fac, row[j])))
    return len(M)


def check(p):
    h, k = p // 2, p // 4
    ell = h - k
    U = roots(p)
    nodes = [mul(u, u) for u in U]
    real = [ZERO] * (2 * ell - 1)
    cross = [ZERO] * (h - 1)
    for i, t in enumerate(nodes):
        # P is monic. The index i starts at zero in this implementation.
        derivative = product(add(t, neg(v)) for j, v in enumerate(nodes) if j != i)
        coeff = inv(derivative)
        positive = (h - i - 1) % 2 == 0
        require(coeff[0] > 0 if positive else coeff[1] < 0, (p, i, "derivative sign"))
        weight = coeff if positive else neg(coeff)
        # At rank i+1 the cotangent is (-1)^(i+1) / sqrt(t).
        mass = mul(weight, inv(U[i]))
        mass = mass if i % 2 else neg(mass)
        for j in range(max(len(cross), len(real))):
            if j < len(real):
                real[j] = add(real[j], mass)
                mass = mul(mass, t)
            if j < len(cross):
                cross[j] = add(cross[j], coeff)
                coeff = mul(coeff, t)
    for lo, hi in cross:
        require(lo <= 0 <= hi and (hi - lo) * 10**45 < UNIT, (p, "cross moments"))
    pivots = 0
    for size in (k, ell):
        pivots += positive_pivots(
            [[neg(real[i + j]) for j in range(size)] for i in range(size)]
        )
    require(pivots == h, (p, "dimension"))
    # Check the signed permutation at each nonzero frequency.
    for b in range(1, p):
        signs, order = [], []
        for i in range(1, h + 1):
            v = i * b % p
            a = min(v, p - v)
            r = min(2 * a, p - 2 * a)
            require((2 * a < h + 1) == (r % 2 == 0), (p, b, a, "cotangent"))
            order.append(r)
            signs.append(1 if v == a else -1)
            require((b * i - signs[-1] * a) % p == 0, (p, b, a, "sine"))
        require(sorted(order) == list(range(1, h + 1)), (p, b, "node ordering"))
    return h, len(cross), pivots, p - 1


def main():
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)
    results = [check(p) for p in primes]
    print("Exact enclosures at", *primes)
    print(
        "Roots, cross moments, positive pivots, signed permutations",
        *(sum(v) for v in zip(*results, strict=True)),
    )


if __name__ == "__main__":
    main()
