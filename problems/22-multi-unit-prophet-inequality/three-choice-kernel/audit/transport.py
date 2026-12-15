"""Exact tests of two possible stronger three-selection comparisons."""
from fractions import Fraction as Q
from math import comb


def count(n, p):
    return sum(min(3, j)*comb(n, j)*p**j*(1-p)**(n-j) for j in range(n+1))


def online(n, a, b):
    # The upper tails at 2 and 1 are a and b respectively.
    if not 0 <= a <= b <= 1:
        raise ArithmeticError('not a probability law')
    v = [Q(0)]*4
    for _ in range(n):
        v = [0]+[(1-b)*v[j]+(b-a)*max(v[j], 1+v[j-1])+
                 a*max(v[j], 2+v[j-1]) for j in range(1, 4)]
    return v[-1]


def run():
    fixed = Q(1, 3), Q(2, 3)
    ratios = [online(n, *fixed)/sum(count(n, p) for p in fixed) for n in (6, 7)]
    if ratios != [Q(84, 89), Q(698, 737)] or not ratios[0] < ratios[1]:
        raise ArithmeticError('incorrect fixed-law comparison')
    short, lower = (Q(1, 10), Q(9, 10)), (Q(1, 12), Q(167, 200))
    gaps = [count(5, p)-count(6, q) for p, q in zip(short, lower)]
    improvement = online(6, *lower)-online(5, *short)
    if min(gaps) <= 0 or improvement <= 0:
        raise ArithmeticError('failed matching comparison')
    print('Fixed law, six and seven draws', *ratios)
    print('Five-draw count minus six-draw lower comparison', *gaps)
    print('Five-draw online reward', online(5, *short))
    print('Lower bound for online gain when matching each layer', improvement)


if __name__ == '__main__':
    run()
