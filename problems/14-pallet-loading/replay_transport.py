"""Exact transport assembly on physical tilings, including normal-coordinate decoding."""

from functools import lru_cache
from itertools import pairwise

from transport_codec import dumps, loads
from transport_graph import instance, stats
from transport_normal import decode, encode, search, word


def mult(d, *args):
    out = []
    for w in args:
        for t, u in w:
            if out and t == out[-1][0]:
                u += out.pop()[1]
            if u % d:
                out.append((t, u % d))
    return tuple(out)


def inverse(w):
    return tuple((t, -u) for t, u in w[::-1])


def segment(p, q):
    assert p[0] == q[0] or p[1] == q[1]
    k = int(p[0] == q[0])
    return ((k, q[k] - p[k]),)


def stepword(p):
    return tuple(x for i, j in pairwise(p) for x in segment(i, j))


def path4(path):
    return [(4 * x, 4 * y) for x, y in path]


def normalword(phases, d, h):
    return mult(d, *[((0, c), (1, u * h), (0, -c)) for c, u in phases])


def fullgraph(comps, d):
    return {r: (c, u % d) for c, M in comps for r, u in M.items()}


def validate(W, H, a, b, T, d):
    old, clean, arcs, holes, _special, N, eps = instance(W, H, a, b, T, d)
    h = a * b // d
    code, ids = encode(W, H, d, N, eps, arcs)
    decoded, dids = decode(W, H, d, N, eps, code)
    assert dids == ids
    bits = dumps(W, H, a, b, d, holes, code)
    assert loads(W, H, a, b, d, holes, bits) == decoded
    graphs = [fullgraph(old, d), fullgraph(clean, d), decoded]
    dbs = [search(g) for g in graphs]

    def probe(path):
        values = [word(path, db, g, d, N) for db, g in zip(dbs, graphs)]
        assert values[0] == values[1] == values[2], (path, values)
        stats["paths"] += 1
        return normalword(values[2], d, h)

    base = (0, 0)

    @lru_cache(None)
    def reference(p):
        x, y = p
        if y == 0 or x in (0, W):
            v = [base, (x, 0), p]
            return v, mult(d, stepword(v))
        if y == H:
            v = [base, (0, H), p]
            return v, mult(d, stepword(v))
        q = next(z for z in sorted(holes) if x - z[0] in (0, 1) and y - z[1] in (0, 1))
        i, j = q
        prefix = [base, (i, 0), q]
        arc = path4(prefix) + [(4 * i + 2, 4 * j + 2 - eps)]
        norm = probe(arc)
        tail = [q, (x, j), p]
        return prefix + tail[1:], mult(d, norm, ((0, i),), stepword(tail))

    def bridge(p, q):
        L, g = reference(p)
        R, f = reference(q)
        total = probe(path4(L + R[::-1]))
        return mult(d, inverse(g), total, f)

    for t_axis in (0, 1):
        dim, coord = (W, H) if t_axis else (H, W)
        tiles = [(y, x, v, u) if t_axis else (x, y, u, v) for x, y, u, v in T]
        blank = {(y, x) if t_axis else (x, y) for x, y in holes}
        for t in range(coord):
            lo = 0
            for hi in sorted(y for x, y in blank if x == t) + [dim]:
                if hi > lo:
                    p, q = ((lo, t), (hi, t)) if t_axis else ((t, lo), (t, hi))
                    actual = bridge(p, q)
                    hit = sorted(
                        (y, x, w, n)
                        for x, y, w, n in tiles
                        if x <= t < x + w and lo <= y < hi
                    )
                    assert sum(n for _, _, w, n in hit) == hi - lo
                    required = ()
                    for y, x, w, n in hit:
                        u = t - x
                        required = mult(
                            d, required, ((t_axis, -u), (1 - t_axis, n), (t_axis, u))
                        )
                    assert actual == required, (
                        t,
                        lo,
                        hi,
                        t_axis,
                        actual,
                        required,
                        hit,
                    )
                    stats["operational line intervals"] += 1
                lo = hi + 1
    print(
        "graph",
        W,
        H,
        a,
        b,
        d,
        "vacancies",
        len(holes),
        "old",
        sum(len(M) for _, M in old),
        "arcs",
        len(arcs),
        "truncation boxes",
        len(code[0]),
        "edge counts",
        len(code[1]),
        "crossings",
        sum(code[1]),
        flush=True,
    )


def rectangle(W, H, a, b):
    left = [(0, y, b, a) for y in range(0, H, a)]
    rest = [(x, y, a, b) for x in range(b, W, a) for y in range(0, H, b)]
    return left + rest


def shell():
    # Independent copy of the d=3, q=1 nested frame geometry.
    return (
        [(x, y, 4, 3) for x in (0, 13) for y in range(0, 15, 3)]
        + [(x, y, 3, 4) for x in (4, 7, 10) for y in (0, 7, 11)]
        + [(4, 4, 4, 3), (9, 4, 4, 3)]
    )


def cases():
    yield 5, 5, 2, 3, [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)]
    yield 6, 4, 2, 3, [(0, 0, 3, 2), (0, 2, 3, 2), (3, 2, 3, 2)]
    yield 7, 6, 2, 3, rectangle(7, 6, 2, 3)
    yield (
        6,
        6,
        2,
        3,
        [(x, y, 3, 2) for x in (0, 3) for y in (0, 2, 4) if (x, y) != (0, 0)],
    )
    yield 17, 15, 3, 4, shell()


if __name__ == "__main__":
    for W, H, a, b, T in cases():
        for d in (a, b):
            validate(W, H, a, b, T, d)
    print(dict(stats))
    print("PASS")
