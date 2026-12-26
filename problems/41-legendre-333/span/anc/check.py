#!/usr/bin/env python3
"""Exact checks for low-dimensional column alphabets, Python 3.9+."""
from itertools import product, combinations, combinations_with_replacement, permutations
from functools import lru_cache
from math import gcd

Z = (0, 0)
H = (Z, (1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1))
T = (-1, 0, 1)
TRI = ((0, 0), (1, 0), (0, 1))
REAL = [TRI + suffix for suffix in
        [(), ((1, 1),), ((2, 1),), ((2, 0),), ((1, 1), (2, 1))]]


def norm(v):
    x, y = v
    return x*x - x*y + y*y


def mul(a, b):
    x, y = a
    u, v = b
    return x*u - y*v, x*v + y*u - y*v


def bar(a):
    return a[0] - a[1], -a[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def cross(x, y, z):
    return x[0]*det(y[1:], z[1:]) - y[0]*det(x[1:], z[1:]) + z[0]*det(x[1:], y[1:])


def normals():
    cube = tuple(product(T, repeat=3))
    result = []
    for a, b, c in combinations_with_replacement(range(5), 3):
        for d in range(1, 5):
            if gcd(a, b, c, d) != 1 or 3 * (37*d)**2 > 668*(a*a+b*b+c*c+b*c):
                continue
            S = [(x, y, z) for x, y, z in cube if a*x+b*y+c*z == d]
            if any(cross(*u) for u in combinations(S, 3)):
                result.append((a, b, c, d, len(S)))
    return result


def modplanes(p):
    # Project affinely onto two coordinates, then normalize an ordered frame.
    grid = list(product(T, repeat=2))
    for n in range(4, 10):
        seen = set()
        for S in combinations(grid, n):
            best = None
            for a, b, c in permutations(S, 3):
                u, v = sub(b, a), sub(c, a)
                d = det(u, v) % p
                if d == 0:
                    continue
                e = pow(d, -1, p)
                P = TRI + tuple(sorted((e*det(sub(x, a), v) % p,
                                        e*det(u, sub(x, a)) % p)
                                       for x in S if x not in (a, b, c)))
                if best is None or P < best:
                    best = P
            if best and best not in seen:
                seen.add(best)
                yield best


def rank(rows):
    A = list(rows)
    r = 0
    for j in range(len(A[0])):
        for k in range(r, len(A)):
            if A[k][j]:
                break
        else:
            continue
        A[r], A[k] = A[k], A[r]
        c = A[r][j]
        for k in range(r+1, len(A)):
            d = A[k][j]
            if d:
                A[k] = [c*u - d*v for u, v in zip(A[k], A[r])]
        r += 1
    return r


@lru_cache(None)
def orbit(F):
    return tuple(sorted({tuple(mul(u, bar(t) if h else t) for t in F)
                         for u in H[1:] for h in (0, 1)}))


def maps(P, p):
    out = set()
    def red(x):
        return (x+p//2) % p - p//2 if p else x
    for a, b, c in product(H, repeat=3):
        F = tuple(tuple(red(h+x*(k-h)+y*(l-h)) for h, k, l in zip(a, b, c))
                  for x, y in P)
        if all(f in H for f in F):
            out.add(orbit(F)[0])
    return sorted(out)


def parts(n, k):
    for v in combinations(range(1, n), k-1):
        yield tuple(b-a for a,b in zip((0,)+v, v+(n,)))


def weighted(F, m):
    return (sum(x*k for (x,y), k in zip(F,m)), sum(y*k for (x,y), k in zip(F,m)))


def canonical(P, m, p):
    if p:
        return True
    i = REAL.index(P)
    return (m[0]<=m[1]<=m[2], m[0]==min(m) and m[1]<=m[2],
            m[0]<=m[1], m[0]<=m[-1], m[0]<=m[1])[i]


def candidates(P, p, B):
    n = len(P)
    one = [(1,)*n] if p else []
    @lru_cache(None)
    def rank_ok(seq):
        return rank(one+[col for i in set(seq) for col in zip(*B[i])]) >= (4 if p else 3)
    def feasible(seq):
        return rank_ok(tuple(sorted(set(seq))))
    W = [tuple(map(norm, F)) for F in B]
    def go(m, pairs, start, k, u, v, seq):
        if u > 37*k or v > 167 or u < 0 or v < 0:
            return
        if not k:
            if not (u or v) and feasible(seq):
                yield m, seq
            return
        for t in range(start, len(pairs)):
            a,b,j = pairs[t]
            if k*b > v:
                break
            if a<=u:
                yield from go(m, pairs, t, k-1, u-a, v-b, seq+(j,))
    for m in parts(37,n):
        if not canonical(P, m, p):
            continue
        pairs = []
        for j,F in enumerate(B):
            b = norm(weighted(F,m))
            if b <= 167:
                a = sum(x*y for x,y in zip(W[j],m))
                pairs.append((a,b,j))
        pairs.sort(key=lambda x:x[1])
        if pairs and feasible([j for a,b,j in pairs]):
            yield from go(m, pairs, 0, 6, 167, 167, ())



def add3(a, b, c):
    return tuple(x + y + z for x,y,z in zip(a,b,c))


def orientations(B, m, J):
    # Each entry of a triple contributes in two different mixed products.
    # Common unit multiplication leaves the three products unchanged.
    # Keep both conjugate representatives for the first slot.
    @lru_cache(None)
    def total(a):
        return weighted(a, m)
    @lru_cache(None)
    def edge(a, b, shift):
        def term(x, y):
            z = mul(bar(x),y)
            return mul((-1,-1),z) if shift else z
        return weighted([term(x,y) for x,y in zip(a,b)],m)+term(total(a),total(b))

    @lru_cache(None)
    def values(i, j, k):
        D = set()
        for a in {B[i], tuple(map(bar,B[i]))}:
            for b in orbit(B[j]):
                x = edge(a,b,False)
                for c in orbit(B[k]):
                    D.add(add3(x,edge(b,c,False),edge(c,a,True)))
        return D

    # Exchange the two triples and cyclically permute either one.
    for i, j, k, u, v, w in set(permutations(J)):
        if min(i,j,k,u,v,w) != i or min(u,v,w) != u:
            continue
        x = values(i,j,k)
        y = values(u,v,w)
        if any((-a,-b,-c,-d) in y for a,b,c,d in x):
            return True
    return False


def distances(B,J):
    return tuple(sum(norm(sub(B[h][i],B[h][j])) for h in J)
                 for i,j in combinations(range(len(B[0])),2))



def explore(p):
    table = []
    for P in (modplanes(p) if p else REAL):
        B = maps(P,p)
        if p and rank([(1,)*len(P)]+[r for F in B for r in zip(*F)])<4:
            continue
        a = b = 0
        for m,J in candidates(P,p,B):
            a += 1
            if orientations(B,m,J):
                b += 1
                assert not p and m == (9, 10, 18) and distances(B,J) == (8,16,15)
        print(p, P[3:], len(B), a, b, flush=True)
        table.append((len(B),a,b))
    return table


def small_cases():
    assert {pow(167,j,37) for j in range(36)} == set(range(1,37))
    assert all((x*x-k*k+5*r) % 167 for r in (1,2,4) for k in range(1,5)
               if k*k < 5*r for x in range(167))
    cube = list(product(T,repeat=3))
    volume = {abs(cross(*[tuple(x-y for x,y in zip(v,a)) for v in (b,c,d)]))
              for a,b,c,d in combinations(cube,4)}
    assert volume == set(range(11)) | {12,16}
    assert normals() == [(0,1,2,1,6),(1,1,2,1,4),(1,1,3,1,3),(1,2,2,1,5),
                         (1,2,3,1,3),(1,2,4,1,3),(2,2,3,1,3),(2,3,4,1,3)]
    assert [(x,y,z) for x,y,z in product(range(38),repeat=3)
            if 8*x+16*y+15*z == 334 and x+y+z <= 37
            and all(j%2==0 and j<=i for i,j in zip((18,20,36),(x+y,x+z,y+z)))
            ] == [(0,4,18)]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("run without -O")
    small_cases()
    assert explore(0)==[(36,9,1),(20,0,0),(10,10,0),(12,0,0),(10,0,0)]
    assert sorted(explore(5))==[(5,2,0),(5,56,0),(7,42,0),(7,80,0),(12,498,0),(13,8,0)]
    assert explore(7)==[(7,8,0)]
    print("OK")
