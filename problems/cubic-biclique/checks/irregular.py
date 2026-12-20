#!/usr/bin/env python3
"""Two exact replays of Kripner et al., Hexagon 2610.00241v1, t=1/2.

No third-party packages. The direct replay uses every spin assignment and
symmetric elimination. The second uses the two signed vectors per direction,
the centered triangle formula and summation over one side of a biclique.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def inertia(h):
    """Exact symmetric elimination by congruence, including 2x2 pivots."""
    a = [[Q(v) for v in row] for row in h]
    assert all(len(r) == len(a) for r in a)
    assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(i))
    pos = neg = 0
    while a:
        idx = range(len(a))
        pivot = next((i for i in idx if a[i][i]), None)
        if pivot is not None:
            p = a[pivot][pivot]
            pos += p > 0
            neg += p < 0
            rest = [i for i in idx if i != pivot]
            a = [[a[i][j] - a[i][pivot]*a[pivot][j]/p for j in rest] for i in rest]
        else:
            pair = next(((i, j) for i in idx for j in range(i) if a[i][j]), None)
            if pair is None:
                break
            u, v = pair
            pos += 1
            neg += 1
            rest = [i for i in idx if i not in pair]
            a = [[a[i][j] - (a[i][u]*a[v][j] + a[i][v]*a[u][j])/a[u][v]
                  for j in rest] for i in rest]
    return pos, neg, len(a)


def check_graph(n, edges):
    assert all(0 <= i < n and 0 <= j < n and i != j for i, j in edges)
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    return tuple(sum(v in e for e in edges) for v in range(n))


def brute(n, edges, h):
    return sum(prod(h[s[u]][s[v]] for u, v in edges)
               for s in product(range(len(h)), repeat=n))


def biclique(r, s, h):
    return sum(sum(prod(row[j] for j in left) for row in h)**s
               for left in product(range(len(h)), repeat=r))


def integer_interaction():
    # Spin order (+,-) within each of the three pairs. Multiplying H by
    # 2^17 clears every denominator. The table is the Gram matrix of 256b.
    a = (1, 256, 65536)
    g = ((65536, 16384, -256), (16384, 8192, 64), (-256, 64, 5))
    return [[2**17*a[i//2]*a[j//2] - (-1)**(i+j)*g[i//2][j//2]
             for j in range(6)] for i in range(6)]


def centered():
    spins = tuple(product(range(3), (1, -1)))
    a = (1, 2**8, 2**16)
    b = ((1, 0), (Q(1, 4), Q(1, 4)), (-Q(1, 256), Q(1, 128)))
    x = [(Q(e*r, a[i]), Q(e*s, a[i])) for i, e in spins for r, s in [b[i]]]
    def dot(i, j):
        return sum(u*v for u, v in zip(x[i], x[j]))
    scale = [a[i] for i, _ in spins]
    h = [[scale[i]*scale[j]*(1 - dot(i, j)/2) for j in range(6)] for i in range(6)]
    s = {d: sum(t**d for t in scale) for d in (1, 2, 3, 4)}
    law = {d: [Q(t**d, s[d]) for t in scale] for d in s}
    assert all(sum(p*r[l] for p, r in zip(m, x)) == 0 for m in law.values()
               for l in range(2))
    def trace(i, j, k):
        return sum(law[i][u]*law[j][v]*law[k][w]*dot(u,v)*dot(v,w)*dot(w,u)
                   for u, v, w in product(range(6), repeat=3))
    mix = trace(2, 3, 4)
    assert mix*s[2]*s[3]*s[4] == -8*Q(22466248714, 65536)
    assert mix < -Q(1, 2**129) and trace(3, 3, 3) > 0
    z = (1 - mix/8)*s[1]**3*s[2]*s[3]*s[4]
    return h, z, mix, trace(3, 3, 3)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    h = integer_interaction()
    assert min(map(min, h)) > 0
    assert inertia(h) == (1, 2, 3)
    edges = [(0,1), (1,2), (2,0), (1,3), (2,4), (2,5)]
    d = check_graph(6, edges)
    assert d == (2, 3, 4, 1, 1, 1)
    z = brute(6, edges, h)
    h0, z0, mix, same = centered()
    assert h == [[v*2**17 for v in row] for row in h0]
    assert z == z0*2**(17*6)
    print('degrees', d, 'inertia (+,-,0)', inertia(h))
    print('mixed trace', mix)
    print('equal-degree trace', same)
    print('Z(G, 2^17 H)', z)
    rhs = 1
    rhs0 = Q(1)
    for u, v in edges:
        r, s = sorted((d[u], d[v]))
        e = [(i, r+j) for i in range(r) for j in range(s)]
        assert check_graph(r+s, e) == (s,)*r + (r,)*s
        k = brute(r+s, e, h)
        k0 = biclique(r, s, h0)
        assert k == k0*2**(17*r*s)
        assert 24 % (r*s) == 0
        rhs *= k**(24//(r*s))
        rhs0 *= k0**(24//(r*s))
        print(f'K({r},{s}) scaled partition', k, 'exponent', 24//(r*s))
    assert z**24 > rhs and z0**24 > rhs0
    gap = Q(z**24-rhs, rhs)
    assert gap == (z0**24-rhs0)/rhs0
    lo = rhs.bit_length() - (z**24-rhs).bit_length()
    while gap < Q(1, 2**lo):
        lo += 1
    assert Q(1, 2**lo) < gap < Q(1, 2**(lo-1))
    print(f'2^(-{lo}) < Z^24 / comparison^24 - 1 < 2^(-{lo-1})')
    assert (2**135 * gap) // 1 == 2008
    print('floor(2^135 times relative excess) = 2008')
    print('PASS. Strict reversal on the irregular graph.')


if __name__ == '__main__':
    main()
