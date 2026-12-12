"""A pointwise obstruction. No optimization over laws is claimed."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def ratio(n, weights):
    law = tuple(Q(w, sum(weights)) for w in weights)
    one = two = 0
    for _ in range(n):
        one, two = (
            sum(p * max(one, x) for x, p in enumerate(law)),
            sum(p * max(two, one + x) for x, p in enumerate(law)),
        )
    prophet = sum(
        prod(law[x] for x in draws) * sum(sorted(draws)[-2:])
        for draws in product(range(3), repeat=n)
    )
    return two / prophet


if __name__ == "__main__":
    short = ratio(4, [2, 1, 2])
    long = ratio(5, [13, 4, 8])
    if not (Q(950, 997) == short < long == Q(1450316, 1521285)):
        raise ArithmeticError((short, long))
    print(short, long, long - short)
