"""Optimize one private table by the ordered compositions of Proposition 7.3.

Use integral coefficients of the eleven labels in the order ABDFHNVWXYZ.
The objective value uses the unrounded weights at the given rational rate.
This is a local optimization. For a whole plan the integer tests are still
needed, including cross separation and all balances.
"""
from fractions import Fraction
from functools import cache
import argparse

LABELS = "ABDFHNVWXYZ"


def best(t, width, prices):
    """Return an optimal expression, its exact value and the number of choices."""
    if not 1 <= width <= 18 or t <= 1 or len(prices) != len(LABELS):
        raise ValueError("rate, width or price vector")
    if any(type(v) is not int or v < 0 for v in prices):
        raise ValueError("expected nonnegative integer prices")
    A, B, D, F, H, N, V, W, X, Y, Z = prices
    # The unit at width n represents t.numerator^(-5*n).
    unit = t.numerator**5
    z = t.denominator**5
    powers = [unit**i for i in range(width + 1)]
    plus = [(367*z)**i for i in range(width + 1)]
    minus = [(277*z)**i for i in range(width + 1)]
    even = [(x+y)//2 for x, y in zip(plus, minus)]
    odd = [(x-y)//2 for x, y in zip(plus, minus)]
    assert all(x % 45 == 0 for x in odd)
    amp = [7*x//45 for x in odd]
    optimum, split = [0, 359*z], [None, None]
    for n in range(2, width + 1):
        score, l = max(
            (optimum[k]*optimum[n-k] + 16*odd[k]*odd[n-k]//45, k)
            for k in range(1, n)
        )
        optimum.append(score)
        split.append(l)

    @cache
    def orient(n, sign):
        if n == 1:
            return "b" if sign > 0 else "a"
        l = split[n]
        return "(" + orient(l, sign) + orient(n-l, -sign) + ")"

    def sign(v):
        return 1 if v >= 0 else -1

    # The orientation sign at a given left width is independent of all
    # subsequent splits. Further left propagation multiplies C and T
    # by the same strictly positive factor.
    def choices(l, b, c, s, f, expr):
        value = (B*b + (N+W+Z+F)*even[l] + (H+V)*(8*odd[l]//45)
                 + A*((odd[l]+c)//2) + D*((odd[l]-c)//2)
                 + X*((s+f)//2) + Y*((s-f)//2))
        yield value * powers[width-l], expr
        direction = sign((X-Y)*(powers[l]-odd[l]) - (A-D)*even[l])
        for r in range(1, width-l+1):
            q = direction * amp[r]
            yield from choices(
                l+r,
                b*optimum[r] + 16*odd[l]*odd[r]//45,
                even[r]*c - even[l]*q,
                even[r]*s + (powers[l]+odd[l])*odd[r],
                even[r]*f + (powers[l]-odd[l])*q,
                "(" + expr + orient(r, direction) + ")",
            )

    first = sign(A-D-X+Y)
    seq = choices(1, optimum[1], first*amp[1], 689*z, -first*amp[1], orient(1, first))
    count = 0
    value, expr = -1, None
    for number, tree in seq:
        count += 1
        if number > value:
            value, expr = number, tree
    assert count == 2**(width-1)
    return expr, Fraction(value, powers[-1]), count


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rate", type=Fraction, default=Fraction("3.258851873685"))
    ap.add_argument("--width", type=int, default=15)
    ap.add_argument("--prices", type=int, nargs=11, default=[1, 30, 2, 1, 32, 1, 2, 4, 6, 3, 1])
    args = ap.parse_args()
    tree, value, tests = best(args.rate, args.width, args.prices)
    print("expressions tested", tests, "optimum", tree, "value", value)
