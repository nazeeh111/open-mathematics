"""An exact obstruction to changing all layer odds by one factor.

The Bellman and prophet calculations below use the three rewards directly.
For seven draws, 13 evaluations recover an entire polynomial of degree
at most 12. The sign tests are on coefficients, not sampled rewards.
"""
from fractions import Fraction as F
from math import comb


def rewards(x, n, low=None):
    """low(j,b) specifies when both positive rewards qualify. None optimizes."""
    p, q = x / (1 + x), x / (200 + x)
    a, b = 1 / (2*p), 1 / (2*q)
    atoms = [(1-p, F(0)), (p-q, a), (q, a+b)]
    assert 0 < q < p < 1 and sum(w*r for w, r in atoms) == 1
    v = [F(0)] * 3
    for t in range(1, n+1):
        for j in (2, 1):
            if t <= j:
                v[j] = F(t)
            elif low is None:
                v[j] = sum(w*max(v[j], r + v[j-1]) for w, r in atoms)
            else:
                cutoff = a if low(j, t-j) else a+b
                v[j] = sum(w*(r + v[j-1] if r >= cutoff else v[j]) for w, r in atoms)

    def capped(tail):
        return sum(min(i, 2)*comb(n, i)*tail**i*(1-tail)**(n-i) for i in range(n+1))
    return v[2], a*capped(p) + b*capped(q)


def numerator(x, low):
    v, p = rewards(x, 7, low)
    return 2*((1+x)*(200+x))**6*(2500*v - 2287*p)


def coefficients(low, a, b, c, d):
    # Evaluate the homogenized polynomial at z = 1,...,13. Interpolate in
    # the falling factorial basis, keeping coefficients in increasing order.
    def evaluate(z):
        return (c+d*z)**12 * numerator(F(a+b*z, c+d*z), low)

    # Use positive z to avoid a zero offer probability at a left endpoint.
    vals = [evaluate(z) for z in range(1, 14)]
    result, base = [F(0)]*13, [F(1)]
    for i in range(1, 14):
        for j, v in enumerate(base):
            result[j] += v*vals[0]
        base = [(x-i*y)/i for x, y in zip([0]+base, base+[0])]
        vals = [right-left for left, right in zip(vals, vals[1:])]
    assert all(x.denominator == 1 for x in result)
    for z in (14, 19, 101):
        assert sum(x*z**i for i, x in enumerate(result)) == evaluate(z)
    return result


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    v, p = rewards(F(1), 6)
    assert v/p == F(46814590431909, 51177963298492) < F(2287, 2500)
    print("Six draws at unit odds", v/p)
    rules = [lambda j, b: j == 2 or b == 1,
             lambda j, b: j == 2,
             lambda j, b: j == 2 and b <= 2]
    tests = [(0, 0, 1, 2, 2), (0, 2, 3, 4, 4), (0, 3, 4, 4, 4),
             (1, 1, 2, 1, 1), (2, 2, 1, 1, 0)]
    for i, a, b, c, d in tests:
        data = coefficients(rules[i], a, b, c, d)
        assert min(data) > 0
        print("Seven draws", (a, b, c, d), "least coefficient", min(data))
    print("The infimum rises for this family only.")


if __name__ == "__main__":
    main()
