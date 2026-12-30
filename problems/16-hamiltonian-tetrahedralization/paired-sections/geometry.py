"""Integral homogeneous coordinates for the two families. Python 3.10+."""

from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def key(*args):
    return tuple(sorted(args))


def linear(*terms):
    return tuple(sum(m * x[i] for m, x in terms) for i in range(4))


def det4(a, b, c, d):
    p, q, r, s = a
    u, v, w, t = b
    x, y, z, h = c
    i, j, k, l = d
    return (
        (p * v - q * u) * (z * l - h * k)
        - (p * w - r * u) * (y * l - h * j)
        + (p * t - s * u) * (y * k - z * j)
        + (q * w - r * v) * (x * l - h * i)
        - (q * t - s * v) * (x * k - z * i)
        + (r * t - s * w) * (x * j - y * i)
    )


def det(P, T):
    return det4(*(P[i] for i in T))


# Base vertices 1,2,3, outer triangle corners facing the three
# internal matched edges 4,5,6, central point 7, and witness 0.
piece = [
    (1, 2, 2, -1),
    (1, 5, 0, 0),
    (1, 0, 5, 0),
    (1, 0, 0, 0),
    (1, 3, 2, 1),
    (1, 3, -1, 2),
    (1, -1, 1, 2),
    (1, 0, 0, 5),
]
COEFF = ((5, 4, 1, -5), (7, 3, 5, -10), (3, 5, 7, -10), (10, 10, 10, -25))
FACE = (
    (1, 2, 4),
    (1, 3, 5),
    (2, 3, 6),
    (1, 4, 7),
    (1, 5, 7),
    (2, 4, 7),
    (2, 6, 7),
    (3, 5, 7),
    (3, 6, 7),
)
PAIR = ((3, 4), (5, 6), (7, 8))


def host(k, full):
    """Return initial point rows, ordered host faces to expand,
    the remaining faces, and a point strictly below the expanded faces.
    """
    assert k % 2 == 0
    if full:
        t = k // 2
        assert t >= 4
        # One convex polygon on the parabola and its two apices.
        B = [(1, i, i * i, 0) for i in range(t)]
        gx = sum(x[1] for x in B)
        gy = sum(x[2] for x in B)
        P = B + [(t, gx, gy, t), (t, gx, gy, -t)]
        F = [(i, (i + 1) % t, p) for p in (t, t + 1) for i in range(t)]
        return P, F, set(), (t, gx, gy, 0)
    assert k >= 4
    # Angular host with a strip of alternating triangles.
    p, q = k + 2, k + 3
    P = [
        (1 + 2 * j * j, j, j * j + 4 * (-1) ** j, j * j - 4 * (-1) ** j)
        for j in range(k + 2)
    ]
    P.extend([(1, 0, 1, 0), (1, 0, 0, 1)])
    F = [(i, i + 1, i - 1) for i in range(1, k + 1)]
    T = {key(0, p, q), key(k + 1, p, q), key(0, 1, q), key(k, k + 1, p)}
    for i in range(1, k + 1):
        T.add(key(i - 1, i + 1, p if i % 2 else q))
    return P, F, T, linear((1, P[p]), (1, P[q]))


def labels(h, i, t):
    return (None,) + tuple(t) + tuple(range(h + 4 * i, h + 4 * i + 4))


def rel(g, T):
    return key(*(g[i] for i in T))


def patch(P, F, H, inside, B):
    h = len(P)
    P = P.copy()
    boundary = H.copy()
    blocks = []
    M = {}
    for i, t in enumerate(F):
        rows = [P[v] for v in t]
        for a, b, c, d in COEFF:
            P.append(
                linear(
                    (B * a, rows[0]),
                    (2 * B * b, rows[1]),
                    (B * c, rows[2]),
                    (d, inside),
                )
            )
        g = labels(h, i, t)
        blocks.append(g)
        U = [rel(g, T) for T in FACE]
        boundary.update(U)
        for j, (l, r) in enumerate(PAIR):
            M[("in", i, j + 1)] = (U[l], U[r])
    return P, boundary, blocks, M


def seams(G, M, full):
    edges = {}
    for i, g in enumerate(G):
        for f in FACE[:3]:
            e = rel(g, f[:2])
            if e in edges:
                T = edges.pop(e)
                M[("out",) + e] = (T, rel(g, f))
            else:
                edges[e] = rel(g, f)
    if full:
        assert not edges


def expand(P, boundary, M, B):
    """The labels of the inserted vertices index the paired exterior cells."""
    inside = tuple(sum(t[j] for t in P) for j in range(4))
    P = P.copy()
    boundary = boundary.copy()
    labels = {}
    caps = {}
    for j, (X, Y) in M.items():
        a, b = sorted(set(X) & set(Y))
        z = len(P)
        labels[j] = z
        P.append(linear((B, P[a]), (B, P[b]), (-1, inside)))
        caps[j] = (key(*X, z), key(*Y, z))
        for T in X, Y:
            boundary.remove(T)
            (u,) = set(T) - {a, b}
            boundary.update([key(a, z, u), key(b, z, u)])
    return P, boundary, labels, caps


def separate(P):
    """A common integer scale preserves every strict sign.
    Multiplication by S and addition of a Vandermonde row excludes zero.
    """
    n = len(P)
    L = max(abs(u) for p in P for u in p)
    S = 1024 * max(n**3, L) ** 4 + 1
    return [linear((S, p), (1, (1, i, i * i, i**3))) for i, p in enumerate(P)], S


def support(P, T):
    if not all(p[0] > 0 for p in P):
        return False
    for t in T:
        d = 0
        for i in range(len(P)):
            if i in t:
                continue
            s = det(P, t + (i,))
            if not s or d * s < 0:
                return False
            d = s
    return bool(T)


def signs(P, G):
    # The virtual eighth point applies to every external vertex.
    for g in G:
        orientation = det(P, g[1:5]) * det(piece, (1, 2, 3, 4))
        for f in combinations(range(1, 8), 3):
            F = rel(g, f)
            order = tuple(g.index(i) for i in F)
            base = det(piece, order + (0,))
            if not base:
                return False
            for v in range(len(P)):
                if v not in g and det(P, F + (v,)) * base * orientation <= 0:
                    return False
    return True


def extra_signs(D, G, M, L):
    for g in G:
        faces = {rel(g, f) for f in FACE}
        o = det(D, g[1:5]) * det(piece, (1, 2, 3, 4))
        outside = [L[j] for j, t in M.items() if faces.isdisjoint(t)]
        for local in combinations(range(1, 8), 3):
            f = tuple(g[i] for i in local)
            base = det(piece, local + (0,)) * o
            if any(base * det(D, f + (z,)) <= 0 for z in outside):
                return False
    return True


def family(k, full):
    P, F, H, W = host(k, full)
    for b in range(2, 300, 4):
        R, T, G, M = patch(P, F, H, W, 2**b)
        if not support(R, T) or not signs(R, G):
            continue
        if not full:
            p, q = k + 2, k + 3
            if not all(
                det(R, (p, q, x, g[7])) * det(R, (p, q, g[7], y)) > 0
                for g, (x, y, z) in zip(G, F)
            ):
                continue
        break
    else:
        raise ValueError("Could not place patches")
    seams(G, M, full)
    for c in range(2, 500, 4):
        D, U, L, K = expand(R, T, M, 2**c)
        if support(D, U) and extra_signs(D, G, M, L):
            break
    else:
        raise ValueError("Could not place exterior caps")
    Z, S = separate(D)
    return Z, T, U, G, M, L, K, (b, c, S)
