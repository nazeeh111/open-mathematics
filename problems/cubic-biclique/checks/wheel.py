#!/usr/bin/env python3
"""Evaluate the two sides of Proposition 3.1 by exact, direct spin sums."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from irregular import check_graph, inertia

RIM = [(0,1),(1,2),(2,3),(3,0)]
WHEEL = RIM + [(i,4) for i in range(4)]
K33 = list(product(range(3),range(3,6)))
K4 = list(combinations(range(4),2))


def check(name, weights, denominator, h):
    """Use W = h/denominator and normalize the integer weights to mass 1."""
    n = len(weights)
    d = denominator
    a = sum(weights)
    assert min(weights) >= 0 and a > 0 and d > 0
    assert len(h) == n and min(map(min,h)) >= 0 and inertia(h)[0] == 1
    assert all(sum(u*v for u,v in zip(row,weights)) == a*d for row in h)
    assert inertia([[d-z for z in row] for row in h])[1] == 0
    spins = range(n)

    def part(m,edges):
        numerator = sum(prod(weights[i] for i in f)*prod(h[f[i]][f[j]] for i,j in edges)
                        for f in product(spins,repeat=m))
        return Q(numerator,a**m*d**len(edges))

    s = Q(sum(weights[i]*weights[j]*sum(weights[k]*(d-h[i][k])*(d-h[k][j])
               for k in spins)**2 for i,j in product(spins,repeat=2)),(a*d)**4)
    wheel = part(5,WHEEL)
    k = part(6,K33)
    clique = part(4,K4)
    assert k >= (1+3*s)**2 and clique <= 1
    # Test wheel <= 1 + (1 + 22/(3 sqrt(3))) s without rounding.
    assert 27*max(0,wheel-1-s)**2 <= (22*s)**2
    assert wheel**9 <= k**8
    assert (wheel**9 == k**8) == (s == 0)
    print(name, 's',s,'wheel',wheel,'K33',k,'K4',clique)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    assert check_graph(5,WHEEL) == (3,3,3,3,4)
    assert check_graph(6,K33) == (3,)*6
    assert check_graph(4,K4) == (3,)*4
    check('constant',[2,1],1,[[1,1],[1,1]])
    check('bipartite',[1,1],1,[[0,2],[2,0]])
    check('nonuniform',[1,1,2],2,[[0,2,3],[2,0,3],[3,3,1]])
    check('zero-mass',[1,1,0],2,[[1,3,2],[3,1,2],[2,2,2]])
    # Integer Gram vectors with mean zero, varying both rank and scale.
    for a,b in [(1,0),(1,1),(2,1),(3,2)]:
        vectors = [(a,0),(0,b),(-a,-b)]
        for scale in (1,2,5):
            d = (a*a+b*b)*scale
            h = [[d-sum(x*y for x,y in zip(u,v)) for v in vectors] for u in vectors]
            check(f'gram-{a}-{b}-{scale}',[1,1,1],d,h)
    print('PASS. 16 exact wheel and clique comparisons.')


if __name__ == '__main__':
    main()
