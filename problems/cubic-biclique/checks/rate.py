#!/usr/bin/env python3
"""Exercise the quantitative proof using exactly normalized rational models."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod

from irregular import inertia
from regular import char_inertia, eliminate, examples, triangles
from stability import audit_graph, pair_law


M = 150 * 39**2


def cases():
    # Masses are proportional to the cubes of the integer amplitudes.
    return {
        'constant': ([1,2], [(0,), (0,)]),
        'bipartite': ([1,1], [(1,), (-1,)]),
        'zero-mass': ([1,0,1], [(1,), (0,), (-1,)]),
        'small-T': ([1,1], [(Q(19,20),), (-Q(19,20),)]),
        'near-constant': ([1,1], [(Q(1,2**24),), (-Q(1,2**24),)]),
        'unequal': ([1,2], [(1,), (-Q(1,8),)]),
        'rank-three': ([1,1,2], [(1,0), (0,1), (-Q(1,8),-Q(1,8))]),
        'rare': ([1,1,1000], [(1,0), (0,1), (-Q(1,10**9),-Q(1,10**9))]),
        'singular': ([1,1,2,2], [(1,0), (-1,0), (0,1), (0,-1)]),
        'rank-four': ([1,1,2,2,3,3], [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0),
                                             (0,0,1), (0,0,-1)]),
    }


def check(tag, a, vectors):
    S = range(len(a))
    total = sum(x**3 for x in a)
    mu = [Q(x**3,total) for x in a]
    assert all(len(v) == len(vectors[0]) for v in vectors)
    A = [[sum(Q(x)*y for x,y in zip(v,w)) for w in vectors] for v in vectors]
    W = [[1-x for x in row] for row in A]
    assert sum(mu) == 1 and min(mu) >= 0
    assert min(map(min,W)) >= 0 and max(map(max,W)) <= 2 and inertia(A)[1] == 0
    assert all(sum(mu[i]*W[x][i] for i in S) == 1 for x in S)
    d = lcm(*(x.denominator for row in W for x in row))
    H = [[int(d*W[x][y])*a[x]*a[y] for y in S] for x in S]
    sig = inertia(H)
    assert sig == char_inertia(H) and sig[0] == 1
    pairs = list(product(S,repeat=2))
    triples = list(product(S,repeat=3))

    def power(B,C):
        return [[sum(mu[t]*B[x][t]*C[t][y] for t in S) for y in S] for x in S]

    C = power(A,A)
    W2 = power(W,W)
    W3 = power(W2,W)
    assert all(C[x][y] == W2[x][y]-1 for x,y in pairs)
    s = sum(mu[x]*mu[y]*C[x][y]**2 for x,y in pairs)
    assert 0 <= s <= 1 and (s == 0) == (sig[1] == 0)
    t = {p:sum(mu[x]*prod(W[x][i] for i in p) for x in S) for p in triples}
    assert min(t.values()) >= 0 and max(t.values()) <= 4
    u = [[sum(mu[z]*t[x,y,z]**3 for z in S) for y in S] for x in S]
    B = [sum(mu[y]*u[x][y] for y in S) for x in S]
    K = sum(mu[x]*B[x] for x in S)
    assert (1+3*s)**2 <= K <= min(16,1+24*s)
    assert max(map(max,u)) <= 32 and 0 < min(B) <= max(B) <= 16
    b = [x/K for x in B]
    L = [[u[x][y]-K*b[x]*b[y] for y in S] for x in S]
    v2 = E = Er = ETr = 0
    L2 = [[Q(0) for _ in S] for _ in S]
    for p,T in t.items():
        mass = prod(mu[i] for i in p)
        D = [prod(W[x][i] for i in p)-T*b[x] for x in S]
        r = sum(mu[x]*sum(mu[y]*A[x][y]*D[y] for y in S)**2 for x in S)
        assert r <= 4*T**2 and 50*T*r >= 14*r-(T-1)**2
        v2 += mass*(T-1)**2
        E += mass*(T-1)**2*(T+2)
        Er += mass*r
        ETr += mass*T*r
        for x,y in pairs:
            L2[x][y] += mass*T*D[x]*D[y]
    inner = sum(mu[x]*mu[y]*C[x][y]*L[x][y] for x,y in pairs)
    norm = sum(mu[x]*mu[y]*L[x][y]**2 for x,y in pairs)
    assert v2 <= 4*s and E == K-1 and Er >= s and ETr >= s/5
    assert L2 == L and ETr == inner and inner**2 <= s*norm and s <= 25*norm
    raw,independent,lo,hi = pair_law(H)
    assert raw == K * total**6 * d**9 and independent == (s == 0)
    if independent:
        assert lo <= 1 <= hi
        lo = hi = Q(1)
    assert norm <= 6*39**2*(1-hi) and hi <= 1-s/M
    assert 27*(Q(21,4)-1)**2 >= 22**2
    assert max(1/(1+3*s),(1+Q(21,4)*s)/(1+Q(16,3)*s)) <= 1-s/76 <= (1-s/304)**4
    assert 24 * 188 * M <= 2**30
    D = sum(mu[x]*mu[y]*W[x][y]*W3[x][y]**2 for x,y in pairs)
    assert D >= (1+s)**2
    graphs = examples()
    for name,g in graphs.items():
        n,edges = g
        outside,m,_ = audit_graph(g)
        z = Q(eliminate(g,H),total**n * d**len(edges))
        steps = m+len(triangles(g))
        assert outside <= 188*steps
        assert z**6 <= (1-s/M)**(6*steps)*K**n
        if name == 'cube':
            assert z >= D**2 and outside == 8 and z**6 >= K
    low = sum(0 < T < Q(7,25) for T in t.values())
    if tag == 'small-T':
        assert low > 0
    print(tag, 'rank',sum(sig[:2]),'s',s,'positive T below 7/25',low,'graphs',len(graphs))


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--model',choices=cases(),help='check one input only')
    args = parser.parse_args()
    for tag,case in cases().items():
        if not args.model or args.model == tag:
            check(tag,*case)
    print('PASS. Quantitative joint law, losses, cube and graph bounds.')


if __name__ == '__main__':
    main()
