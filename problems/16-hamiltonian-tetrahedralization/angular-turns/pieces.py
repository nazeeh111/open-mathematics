"""Construct the angular examples and make the prescribed traversals.

Family and original block labels from N. Abdul-Hadi, Two vertices and
path covers of the dual of a tetrahedralization. This is a separate
implementation of the coordinates, switches and path assembly.
"""

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

a, b = -2, -1
UP = tuple(tuple(map(int, s)) for s in "234 245 125 156 016 067 078 089".split())
LOW = tuple(tuple(map(int, s)) for s in "567 457 478 348 389".split())
ROOF = ((0, 9, 18), (18, 27, 36), (0, 18, 36))
TURNS = ("LR", "LU", "UR")
TWO = {"LR": ("LU", "UR"), "LU": ("LR", "LU"), "UR": ("UR", "LR")}


def determinants(p, r, s, t):
    # Laplace expansion along the first column.
    def minor(U, V, W):
        _, d, e, f = U
        _, g, h, i = V
        _, j, k, l = W
        return d * (h * l - i * k) - e * (g * l - i * j) + f * (g * k - h * j)

    return (
        p[0] * minor(r, s, t)
        - r[0] * minor(p, s, t)
        + s[0] * minor(p, r, t)
        - t[0] * minor(p, r, s)
    )


def det(P, T):
    return determinants(*(P[v] for v in T))


def rows(k, flat):
    """Each (l,t,y,z) means the affine point (t,y,z)/(l+y+z)."""
    n = 36 * k
    M = 10**9 + n**6
    W = 9 * (M + 16)
    c = (768, 500, 234, -30, -16, 4, 30, 5, 0, 0)
    h = [10000 * v + i**3 for i, v in enumerate(c)]
    F = [0, 1]
    for i in range(1, n):
        F.append(2 * F[i] - F[i - 1] + (2 if i % 9 else M))

    def joint(j):
        return 6 * F[j] - (W if j % 36 else 0)

    scale = 1 if flat else 100 * n**6 * M
    P = {a: (0, 0, 1, 0), b: (0, 0, 0, 1)}
    for i in range(n + 1):
        t = min(i // 9, 4 * k - 1) * 9
        j = i - t
        numerator = 9 * h[j] + (9 - j) * (joint(t) - h[0]) + j * (joint(t + 9) - h[9])
        if not flat and i == 0:
            numerator += 1
        y = scale * numerator + (0 if flat else i**3)
        P[i] = (9 * scale, 9 * i * scale, y, 9 * scale * F[i] - y)
    return P


def translate(t, s):
    return tuple(v + s if v >= 0 else v for v in t)


def topfan(k):
    return tuple((0, i, i + 1) for i in range(1, k))


def boundary(k, top):
    n = 36 * k
    out = {(a, b, 0), (a, b, n), (a, 0, n)}
    for j in range(0, n, 9):
        out.update(translate(t, j) for t in UP + LOW)
        out.update((b, j + x, j + y) for x, y in ((0, 1), (1, 2), (2, 3), (3, 9)))
    for j in range(0, n, 36):
        out.update(translate(t, j) for t in ROOF)
    out.update(tuple(36 * i for i in t) for t in top)
    return out


def block(j):
    out = [(a,) + t for t in UP] + [(b,) + t for t in LOW]
    out.extend((a, b, i, i + 1) for i in range(9))
    return [translate(t, j) for t in out]


def roof(j):
    return [(a,) + translate(t, j) for t in ROOF]


def origin(k, top):
    cells = {t for i in range(4 * k) for t in block(9 * i)}
    cells.update(t for i in range(k) for t in roof(36 * i))
    cells.update((a, 36 * l, 36 * i, 36 * r) for l, i, r in top)
    return cells


def switches(k):
    for i in range(k):
        j = 36 * i
        for u in range(4):
            p, r = block(j + 9 * u)[6:8]
            yield (i, u), (p, r)
        c, d, v = roof(j)
        yield (i, 4), (c, v)


def exchange(pair):
    V = sorted(set().union(*pair))
    assert len(V) == 5
    return [
        tuple(V[:i] + V[i + 1 :])
        for i in range(5)
        if tuple(V[:i] + V[i + 1 :]) not in pair
    ]


def mesh(k, top, bits):
    cells = origin(k, top)
    for (i, u), pair in switches(k):
        if bits[i] >> u & 1:
            cells.difference_update(pair)
            cells.update(exchange(pair))
    return cells


# Local directed paths indexed by terminal name in the paper's labels.
BASE = {
    "LU": (
        13,
        4,
        3,
        2,
        14,
        15,
        0,
        1,
        17,
        16,
        11,
        12,
        21,
        20,
        10,
        9,
        8,
        18,
        19,
        5,
        6,
        7,
    ),
    "UR": (
        21,
        12,
        11,
        10,
        9,
        8,
        18,
        3,
        2,
        1,
        17,
        16,
        0,
        15,
        14,
        13,
        4,
        5,
        19,
        20,
        6,
        7,
    )[::-1],
}
CHANGED = {
    "LR": (
        13,
        4,
        3,
        2,
        14,
        15,
        16,
        0,
        1,
        17,
        9,
        8,
        18,
        19,
        5,
        22,
        6,
        7,
        20,
        10,
        11,
        12,
        21,
    ),
    "LU": (
        13,
        4,
        5,
        19,
        8,
        18,
        3,
        2,
        14,
        15,
        16,
        0,
        1,
        17,
        9,
        10,
        11,
        12,
        21,
        20,
        7,
        6,
        22,
    ),
    "UR": (
        21,
        12,
        11,
        10,
        9,
        8,
        18,
        3,
        2,
        1,
        17,
        16,
        0,
        15,
        14,
        13,
        4,
        5,
        19,
        20,
        7,
        6,
        22,
    )[::-1],
}


def route(j, on, turn):
    C = block(j)
    if on:
        C[6], C[7], Z = exchange(C[6:8])
        C.append(Z)
    return [C[i] for i in (CHANGED if on else BASE)[turn]]


def join(left, right, parent, turn):
    t, u = TWO[turn]
    A = left(t)
    B = right(u)
    if turn == "LR":
        return A + [parent] + B
    if turn == "LU":
        return A + B + [parent]
    return [parent] + A + B


def group(i, bits, turn):
    j = 36 * i
    f = [lambda t, q=q: route(j + 9 * q, bits >> q & 1, t) for q in range(4)]
    c, d, v = roof(j)
    l = lambda t: join(f[0], f[1], c, t)
    r = lambda t: join(f[2], f[3], d, t)
    if turn == "partial":
        assert not bits
        return l("LR") + r("LR")
    if not bits & 16:
        return join(l, r, v, turn)
    z, y, x = exchange((c, v))
    if turn == "LR":
        return f[0]("LU") + [x, z, y] + f[1]("UR") + r("LR")
    assert turn == "LU" and bits & 7 == 7
    return f[0]("LR") + f[1]("LR") + r("LU") + [y, z, x]


def tree(k, top, turn, bits=None):
    pivot = {(l, r): i for l, i, r in top}

    def go(l, r, t):
        if r == l + 1:
            if bits is None:
                return [t]
            return group(l, bits[l], t)
        i = pivot[l, r]
        if bits is None:
            x, y = TWO[t]
            return go(l, i, x) + go(i, r, y)
        node = (a, 36 * l, 36 * i, 36 * r)
        return join(lambda v: go(l, i, v), lambda v: go(i, r, v), node, t)

    return go(0, k, turn)


def optimal_bits(k, top, turns):
    req = [set() for _ in range(k)]
    for t in turns:
        for i, u in enumerate(tree(k, top, t)):
            req[i].add(u)

    def local(S):
        if S == {"LR"}:
            return 16
        return 9 * ("LR" in S) + 4 * ("LU" in S) + 2 * ("UR" in S)

    return [local(s) for s in req]


def covers(k, r):
    """L and R as the two ends of one path. Use the fan on top."""
    top = topfan(k)
    if r >= k:
        bits = optimal_bits(k, top, ["LR"])
        return bits, [tree(k, top, "LR", bits)]
    s = k - r
    H = list(range(s)) if s % 2 else list(range(s - 1)) + [k - 1]
    bits = [0 if j in H else 16 for j in range(k)]
    W = [
        cell
        for j in range(k)
        for cell in group(j, bits[j], "partial" if not bits[j] else "LR")
    ]
    paths = [W]
    cap = [(a, 36 * l, 36 * i, 36 * r_) for l, i, r_ in top]
    Q = lambda j: roof(36 * j)[2]
    for u in range(0, s, 2):
        v = H[u + 1] if u + 1 < s else None
        start = max(H[u] - 1, 0)
        end = v if v is not None else k - 1
        paths.append([Q(H[u])] + cap[start:end] + ([Q(v)] if v is not None else []))
    return bits, paths
