"""Exact coordinates for two depths of the quadrangular construction."""
from fractions import Fraction as Q

SITES = "abcdijklABCDpIJKL"
OUTER = "abcd"
SPOKES = "ABCD"
INSIDE = "ijkl"
SPLITS = "IJKL"
STEPS = "pijAlBCkDIJKL"
LEVELS = ((3, 9, 15, 24, 36), (32, 76, 130, 230, 360))


def affine(x, t, y):
    return tuple(a + t * (b - a) for a, b in zip(x, y))


def midpoint(x, y):
    return affine(x, Q(1, 2), y)


def push(x, t):
    return tuple((1+t)*a for a in x)


def corners(j):
    return j, (j + 1) % 4


def shape(H, parameters):
    """The reference interior point is the origin."""
    lam, delta, eta, xi, zeta = (Q(1, 2**n) for n in parameters)
    H = dict(zip(OUTER, H))
    H['p'] = push(midpoint(H['a'], H['c']), delta)
    q = push(H['p'], eta)
    for j, u in enumerate(OUTER):
        H[SPOKES[j]] = affine(q, lam**2 if j % 2 else Q(1, 2), H[u])
    for j in range(4):
        e, f = sorted(corners(j), key=lambda k: k % 2)
        t = affine(H[OUTER[e]], lam, H[OUTER[f]])
        H[INSIDE[j]] = push(midpoint(H[SPOKES[e]], t), xi)
        a, b = (H[SPOKES[k]] for k in corners(j))
        H[SPLITS[j]] = push(midpoint(a, b), zeta)
    return H


def slots(F):
    """Ordered child quadruples with the two diagonal ends first and third."""
    return [(F[SPOKES[k]], F['p'], F[SPLITS[j]], F[INSIDE[j]])
            for j in range(4) for k in corners(j)]


def example(depth=1, flat=False, levels=LEVELS):
    assert 1 <= depth <= 2
    ring = [(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)]
    if flat:
        P = [(0, 0, 2)] + [(x, y, -1) for x, y, _ in ring]
        first = [(0, 1, 2, 3)]
    else:
        P = ring + [(0, 0, 1), (0, 0, -1)]
        first = [(i, 4, (i+1)%4, 5) for i in range(4)]
    current = first
    records = {}
    for level in range(depth):
        following = []
        for q in current:
            H = shape([P[k] for k in q], levels[level])
            F = dict(zip(OUTER, q))
            for u in SITES[4:]:
                F[u] = len(P)
                P.append(H[u])
            records[q] = F
            following.extend(slots(F))
        current = following

    denominator = max(x.denominator for p in P for x in p)
    assert all(denominator % x.denominator == 0 for p in P for x in p)
    V = [tuple(int(denominator*x) for x in p) for p in P]
    if not flat:
        assert (len(P)-1)**6 < 2**128
        V = [tuple((x << 128) + i**j for j, x in enumerate(p, 1))
             for i, p in enumerate(V)]
    return V, first, records
