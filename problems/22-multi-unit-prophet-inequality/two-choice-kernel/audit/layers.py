"""Matching the expected prophet count on every layer can raise online value."""
from fractions import Fraction as Q
from math import comb


def layer(n, x):
    return sum(min(i, 2)*comb(n, i)*x**i*(1-x)**(n-i) for i in range(n+1))


def reward(n, a, b):
    # Atoms 0, 1 and 2 with upper tails b (at 1) and a (at 2).
    lo = hi = 0
    for _ in range(n):
        lo, hi = ((1-b)*lo+(b-a)*max(1, lo)+a*max(2, lo),
                  (1-b)*hi+(b-a)*max(1+lo, hi)+a*max(2+lo, hi))
    return hi


def check():
    short = Q(1, 10), Q(9, 10)
    lower = Q(2, 25), Q(829, 1000)
    diffs = tuple(layer(4, p)-layer(5, q) for p, q in zip(short, lower))
    if diffs != (Q(71893, 78125000), Q(36546895447, 10**15)):
        raise ArithmeticError('incorrect comparison of prophet layers')
    v = reward(4, *short)
    gap = reward(5, *lower)-v
    if v != Q(229, 100) or gap != Q(64345841783, 25000000000000):
        raise ArithmeticError('incorrect comparison of online rewards')
    print('Four-draw prophet counts minus the proposed lower counts', *diffs)
    print('Four-draw online reward', v)
    print('Lower bound for the increase with matched prophet layers', gap)


if __name__ == '__main__':
    check()
