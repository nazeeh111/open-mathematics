"""Prefix losses in stacked three-polytopes. Python 3.10+, standard library.

Run python3 -B check.py. Counts and coordinates are generated here.
The proof for unbounded depth does not depend on these finite tests.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, permutations, product
from math import comb, lcm

if not __debug__:
    raise SystemExit("Run without -O or -OO.")


def triples(cell):
    return tuple(sorted(combinations(sorted(cell), 3)))


def boundary(mesh):
    by = Counter(f for c in mesh for f in triples(c))
    assert set(by.values()) <= {1, 2}
    return {f for f, count in by.items() if count == 1}


def generate(depth, pyramid=False):
    if pyramid:
        raw = [(-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1), (0, 0, 1)]
        start = [frozenset((0, 1, 2, 4)), frozenset((0, 2, 3, 4))]
        initial = sorted(f for f in boundary(start) if 4 in f)
    else:
        raw = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]
        start = [frozenset(range(4))]
        initial = sorted(boundary(start))
    old = len(raw)
    children = {}
    records = {}

    def add(face, rank):
        f = tuple(sorted(face))
        assert f not in children
        w = len(raw)
        factor = (1 + Fraction(1, 1000**rank)) / 3
        raw.append(tuple(factor * sum(raw[j][k] for j in f) for k in range(3)))
        children[f] = w
        return w

    def patch(face, level):
        a = sorted(face)
        base = 4 * level
        u = add(a, base + 1)
        r = [add([a[i], a[(i + 1) % 3], u], base + 2) for i in range(3)]
        s = [add([a[i], u, r[i]], base + 3) for i in range(3)]
        t = [add([u, r[i], s[i]], base + 4) for i in range(3)]
        private = {u, *r, *s, *t}
        arms = [(a[i], u, s[i], r[i - 1]) for i in range(3)]
        nested = sorted(
            tuple(sorted((t[i], j, k)))
            for i in range(3)
            for j, k in combinations((u, r[i], s[i]), 2)
        )
        assert len(private) == 10 and len(set(nested)) == 9
        assert all(sum(x in f for f in nested) >= 2 for x in private)
        records[tuple(a)] = (private, arms, nested)
        if level + 1 < depth:
            for f in nested:
                patch(f, level + 1)

    for f in initial:
        patch(f, 0)
    assert len(raw) == old + 5 * (9**depth - 1)
    scale = lcm(*(x.denominator for p in raw for x in p))
    points = [tuple(int(x * scale) for x in p) for p in raw]
    if not pyramid:
        # Every four-point determinant is nonzero modulo M. It reduces
        # to a Vandermonde determinant on four different integer labels.
        M = 1 << 128
        assert M > (len(points) - 1) ** 6
        points = [
            tuple(M * x + i ** (k + 1) for k, x in enumerate(p))
            for i, p in enumerate(points)
        ]
    return points, start, initial, children, records


def orders(initial, children):
    size = {}

    def measure(t):
        if t not in children:
            return 0
        w = children[t]
        faces = [f for f in triples(t + (w,)) if f != t]
        size[t] = 1 + sum(measure(f) for f in faces)
        return size[t]

    assert sum(measure(f) for f in initial) == len(children)

    def dfs(f):
        x = children[f]
        yield f, x
        parts = [g for g in triples(f + (x,)) if g != f and g in children]
        for g in sorted(parts, key=lambda g: (size[g], g)):
            yield from dfs(g)

    return [step for f in initial for step in dfs(f)]


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def cross(x, y):
    a, b, c = x
    u, v, w = y
    return b * w - c * v, c * u - a * w, a * v - b * u


def dot(n, p):
    a, b, c = n
    u, v, w = p
    return a * u + b * v + c * w


class Exact:
    def __init__(self, points):
        self.points = points
        self.planes = {}

    def plane(self, t):
        if t not in self.planes:
            a, b, c = (self.points[i] for i in t)
            n = cross(sub(b, a), sub(c, a))
            assert any(n)
            self.planes[t] = (n, dot(n, a))
        return self.planes[t]

    def det(self, t, j):
        n, h = self.plane(t)
        return dot(n, self.points[j]) - h

    def outside(self, t, j):
        n, h = self.plane(t)
        assert h
        z = dot(n, self.points[j]) - h
        assert z
        return (z > 0) == (h > 0)

    def volume(self, cell):
        a, b, c, d = sorted(cell)
        v = abs(self.det((a, b, c), d))
        assert v
        return v

    def pierces(self, t, x, y):
        a, b, c = t
        assert self.det(t, x) * self.det(t, y) < 0
        values = [self.det((x, y, i), j) for i, j in ((a, b), (b, c), (c, a))]
        assert max(values) < 0 or min(values) > 0


def rewire(g, walk, f, x):
    """A strict flip and a path with both surviving neighbors unchanged."""
    (i,) = (i for i, h in enumerate(walk) if set(f) <= h)
    old = walk[i]
    (y,) = old - set(f)
    g.pierces(f, x, y)
    new = [old - {j} | {x} for j in f]
    assert sum(map(g.volume, new)) == g.volume(old) + g.volume(f + (x,))
    assert all(len(u & v) == 3 for u, v in combinations(new, 2))
    for a, b, c in permutations(new):
        if i and len(a & walk[i - 1]) != 3:
            continue
        if i + 1 < len(walk) and len(c & walk[i + 1]) != 3:
            continue
        walk[i : i + 1] = [a, b, c]
        return
    raise AssertionError("No three-cell substitution")


def separated(g, walk):
    """Give a separating plane certificate for every unordered pair.
    Each weak separation restricts any common point to two exposed faces.
    """
    x = g.points
    normals = {t: [g.plane(f)[0] for f in triples(t)] for t in walk}
    directions = {t: [sub(x[i], x[j]) for i, j in combinations(t, 2)] for t in walk}

    def ok(t, u):
        common = t & u
        left, right = t, u
        for n in (
            normals[t]
            + normals[u]
            + [cross(a, b) for a, b in product(directions[t], directions[u])]
        ):
            if not any(n):
                continue
            val = {i: dot(n, x[i]) for i in t | u}
            a, b = [val[i] for i in t], [val[i] for i in u]
            if max(a) < min(b) or max(b) < min(a):
                return not common
            if max(a) == min(b):
                h = max(a)
            elif max(b) == min(a):
                h = max(b)
            else:
                continue
            plane = {i for i, w in val.items() if w == h}
            left = left & plane
            right = right & plane
            if left == common or right == common:
                return True
        return False

    for a, b in combinations(walk, 2):
        assert ok(a, b)
    return comb(len(walk), 2)


def check(depth, pyramid=False):
    points, start, initial, children, records = generate(depth, pyramid)
    g = Exact(points)
    n = len(points)
    ids = set(range(n))
    if not pyramid and depth == 1:
        for a, b, c, d in combinations(range(n), 4):
            assert g.det((a, b, c), d)
    walk = start[:]
    exposed = boundary(start)
    present = set().union(*start)
    for f in exposed:
        _, h = g.plane(f)
        assert h and all(g.det(f, i) * h <= 0 for i in present)
    frames = [set(start)]
    order = orders(initial, children)
    pending = set(initial)
    volume = sum(map(g.volume, start))
    widths = [len(pending)]
    for f, x in order:
        # The origin is interior. Strict inequalities certify each stacking.
        assert f in pending and f in exposed and x not in present
        assert all(g.outside(t, x) == (t == f) for t in exposed)
        present.add(x)
        exposed.remove(f)
        pending.remove(f)
        for a, b in combinations(f, 2):
            t = tuple(sorted((a, b, x)))
            exposed.add(t)
            if t in children:
                pending.add(t)
        volume += g.volume(f + (x,))
        rewire(g, walk, f, x)
        assert len(set(walk)) == len(walk)
        assert all(len(a & b) == 3 for a, b in pairwise(walk))
        frames.append(set(walk))
        widths.append(len(pending))
    assert not pending and present == ids
    assert len(exposed) == 2 * n - 4 and boundary(walk) == exposed
    for f in exposed:
        for j in ids - set(f):
            if pyramid and max(f) < 4 and j < 4:
                assert g.det(f, j) == 0
            else:
                assert not g.outside(f, j)
    assert sum(map(g.volume, walk)) == volume
    assert set().union(*walk) == ids

    # Verify every triangular section and every separating plane.
    def check_node(f):
        private, arms, nested = records[f]
        above = private.copy()
        for t in nested:
            if t in records:
                nxt = check_node(t)
                assert above.isdisjoint(nxt)
                above.update(nxt)
        assert all(g.outside(f, j) == (j in above) for j in ids - set(f))
        for a, u, p, q in arms:
            assert tuple(sorted((a, u, p))) in exposed
            assert tuple(sorted((a, u, q))) in exposed
            base = (u, p, q)
            assert all(
                g.det(base, j) * g.det(base, a) < 0 for j in ids - set(base) - {a}
            )
        return above

    for f in initial:
        check_node(f)
    loss = []
    runs = []
    for pending_size, mesh in zip(widths, frames, strict=True):
        b = len(mesh - frames[-1])
        s = sum(
            t not in mesh and (not i or walk[i - 1] in mesh) for i, t in enumerate(walk)
        )
        assert s <= b <= pending_size
        loss.append(b)
        runs.append(s)
    assert max(widths) <= len(initial) + 2 * (len(order).bit_length() - 1)
    count = separated(g, walk) if depth == 1 else None
    print(
        "pyramid" if pyramid else "tetrahedron",
        depth,
        "vertices",
        n,
        "planes",
        3 * len(records),
        "cells",
        len(walk),
        "max pending/lost/runs",
        max(widths),
        max(loss),
        max(runs),
        "additional pair checks",
        count,
        flush=True,
    )


def cut_check():
    """Exact binary-tree cutwidth by subset recursion through height 3."""
    for depth in (1, 2, 3):
        m = (1 << (depth + 1)) - 1
        width = [0] * (1 << m)
        for occupied in range(1, 1 << m):
            blue = set()
            red = set()
            for j in range(1, m):
                i = (j - 1) // 2
                if occupied >> i & 1 != occupied >> j & 1:
                    (red if occupied >> i & 1 else blue).add(j)
            maximal = blue.copy()
            for j in blue:
                while j:
                    j = (j - 1) // 2
                    maximal.discard(j)
            assert len(blue) <= len(red) + len(maximal)
            prior = min(
                width[occupied ^ (1 << j)] for j in range(m) if occupied >> j & 1
            )
            width[occupied] = max(len(red) + len(blue), prior)
        assert 2 * width[-1] >= depth
        print("binary height", depth, "cutwidth", width[-1], flush=True)


if __name__ == "__main__":
    cut_check()
    check(1)
    check(1, True)
    check(2)
