"""Exact support planes, the majority obstruction and a growing fan."""
from fractions import Fraction as Q
from math import lcm
from orders import Disk, accepts, solve, area, sides, edge
from check_orders import red_sets, direct, mono, connected, angular


def homogeneous(t):
    den = lcm(*(x.denominator for x in t))
    return tuple(int(den*x) for x in t) + (den,)


def det3(a, b, c):
    x, y, z = a
    u, v, w = b
    r, s, t = c
    return x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)


def normal(a, b, c):
    return tuple((-1)**i * det3(*(p[:i]+p[i+1:] for p in (a, b, c)))
                 for i in range(4))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def supports(P, H, triangles):
    rows = [homogeneous((x, y, h)) for (x, y), h in zip(P, H)]
    for a, b, c in triangles:
        g = normal(rows[a], rows[b], rows[c])
        assert g[2]
        assert all(dot(g, p)*g[2] < 0 for i, p in enumerate(rows)
                   if i not in (a, b, c))


def verify_space(P, heights, T, M=200):
    """Check all supports after perspective transformation and reproject."""
    H = [w - heights[0] for w in heights]
    assert set(T[0]) == {0, 1, 2}
    assert H[:3] == [0]*3 and min(H[3:]) > 0 and max(H) < M
    rows = [homogeneous((Q(M*x, M-h), Q(M*y, M-h), Q(M*h, M-h)))
            for (x, y), h in zip(P, H)]
    p = (0, 0, -M, 1)
    for t in T:
        g = normal(*(rows[i] for i in t))
        values = [dot(g, z) for j, z in enumerate(rows) if j not in t]
        assert min(values) > 0 or max(values) < 0
        assert dot(g, p) and (dot(g, p)*values[0] < 0) == (t == T[0])
    for (x, y, z, d), (u, v) in zip(rows, P):
        assert M*x == u*(M*d+z) and M*y == v*(M*d+z)
    return max(abs(w).bit_length() for row in rows for w in row)


def decode(text):
    return tuple(int(i, 16) for i in text)


def majority():
    P = [(0, 0), (26, 0), (0, 26), (11, 3), (8, 13), (19, 4),
         (2, 2), (20, 5), (21, 2), (3, 22), (22, 2), (23, 1), (20, 1), (17, 1)]
    H = [0, 0, 0, 27, 25, 16, 18, 9, 14, 10, 11, 8, 10, 11]
    words = ("012 345 346 457 358 469 479 57a 58a 38b 3bc 3cd 36d "
             "026 269 129 179 17a 18a 18b 1bc 1cd 01d 06d").split()
    T = [decode(w) for w in words]
    d = Disk(P, T[0], T)
    assert d.four_connected()
    supports(P, H, T[1:])
    verify_space(P, H, T)
    rank = d.order(decode("02d345b678ca91"))
    assert rank is not None
    R = set(decode("02345678bd"))
    sets = [R-{i} for i in (6, 7, 8)]
    assert R == {v for v in d.sites if sum(v in A for A in sets) >= 2}
    C = d.direct(rank)
    I = d.direct(rank, incident=True)
    for A in sets + [R]:
        assert accepts(d.ideal(rank), A) and connected(d, A, d.E)
        assert accepts(C, A) == direct(d, A) == (A != R)
    chosen = ["34 47 58 3b", "45 46 58 3b 3d 26 19 7a 0d",
              "35 46 47 3d 26 18 0d"]
    for A, assignment in zip(sets, chosen):
        missing = [j for j, t in enumerate(T) if mono(t, A)]
        choices = [decode(w) for w in assignment.split()]
        assert len(choices) == len(missing)
        for j, e in zip(missing, choices):
            assert e in d.free and j in d.inc[e]
            other, = set(d.inc[e]) - {j}
            assert not mono(T[other], A)
    answers = [sum(accepts(clauses, A) for A in red_sets(d))
               for clauses in (C, I)]
    assert answers == [9, 1]
    print('majority example, full and incident counts', answers)


def parabola(L):
    assert L >= 9
    # A, B, V, D, then Z_1,...,Z_L and Z_+.
    X = [Q(i, L+1)-1 for i in range(1, L+1)] + [Q(1, 8)]
    P = [(-1, -2), (1, -2), (0, 1), (0, -1)] + [(s, s*(s+9)/4) for s in X]
    H = [0, 0, 0, Q(3, 2)] + [1-s*s for s in X]
    chain = [0] + list(range(4, L+5)) + [1]
    T = [(0, 1, 2), (0, 1, 3)] + [(v, a, b) for v in (2, 3)
                                   for a, b in zip(chain, chain[1:])]
    supports(P, H, T[1:])
    verify_space(P, H, T)
    d = Disk(P, T[0], T)
    assert d.four_connected()
    rank = d.order([0] + list(range(4, L+4)) + [2, 3, L+4, 1])
    assert rank is not None
    R = {0, 2} | set(range(4, L+4))
    assert accepts(d.ideal(rank), R) and connected(d, R, d.E)
    assert not direct(d, R)
    assert solve(d.n, d.direct(rank, incident=True)) is None
    assert {(2, j) for j in range(4, L+4)} <= d.free
    assert (3, L+4) in d.free
    assert all(set(sides((3, j, j+1))).isdisjoint(d.free) for j in range(4, L+3))
    assert accepts(d.fans(rank), R) and angular(d, R, rank)
    assert not accepts(d.fans(rank, cap=L-1), R)
    assert sum(mono(t, R) for t in T) == L+1
    opt = {0, 2, 3}
    assert connected(d, opt, d.E) and all(not mono(t, opt) for t in T)
    tri = [5, L+2, 1]
    assert all(area(P, 3, a, b) < 0 for a, b in zip(tri, tri[1:]+tri[:1]))
    print('parabola', L, 'sites', d.n, 'omissions', L+1)


if __name__ == '__main__':
    majority()
    for length in (9, 10, 11, 16, 32, 64):
        parabola(length)
