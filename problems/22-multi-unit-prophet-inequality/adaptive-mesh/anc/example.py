"""A hand-checkable pair of adjacent bounds for two choices."""
from fractions import Fraction as F
from itertools import product
from math import prod


def rewards(law, n):
    """Compute the optimal online reward and enumerate the prophet payoff."""
    total = sum(law.values())
    v = [F(0)]*3
    for _ in range(n):
        v = [F(0)] + [
            sum(m*max(x+v[j-1], v[j]) for x, m in law.items())/total
            for j in (1, 2)
        ]
    offline = F(sum(prod(law[x] for x in xs)*sum(sorted(xs)[-2:])
                    for xs in product(law, repeat=n)), total**n)
    print(n, v[2], offline, v[2]/offline)
    return v[2]/offline


def cover(a, b, c, d):
    """The tangent to the benchmark majorizes it on each interval."""
    w = a*(1-b)+(1-a)*c
    f = 2*(1-a)*(1-c)+w*(1-d)

    def payoff(q):
        return min(q,a)+a*min(q,b)+(1-a)*min(q,c)+w*min(q,d)+q*f

    knots = [F(0), b, d, a, c, F(1)]
    if sorted(knots) != knots:
        raise ValueError("breaks out of order")
    points = [F(0), F(2,9), F(7,18), F(3,5), F(2,3)]
    for l, u, x in zip(knots, knots[1:], points):
        slope = 4-12*x**2+8*x**3
        value = 4*x-4*x**3+2*x**4
        gaps = [payoff(q)-F(9,10)*(value+slope*(q-x)) for q in (l,u)]
        if min(gaps) < 0:
            raise ArithmeticError("tangent test failed")
        print(l, u, x, *gaps)
    return w, f


def check():
    if cover(F(1,2),F(3,20),F(5,8),F(5,16)) != (F(59,80),F(1129,1280)):
        raise ArithmeticError("visit weights")
    upper = rewards({0:8, 5:7, 7:4, 35:1}, 5)
    if upper >= F(9,10):
        raise ArithmeticError("upper bound")
    law = {0:1,1:1,2:1}
    if not rewards(law,4) == F(117,125) < F(16,17) == rewards(law,5):
        raise ArithmeticError("fixed law")


if __name__ == "__main__":
    check()
