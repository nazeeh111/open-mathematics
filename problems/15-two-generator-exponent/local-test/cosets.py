"""Exact scalar cochains on SL2(4) right cosets in the affine group."""

from collections import deque
from itertools import product
import sys


def fm(a, b):
    return (a if b & 1 else 0) ^ ((a << 1) ^ (7 if a & 2 else 0) if b & 2 else 0)


def unpack(n):
    return [n >> k & 3 for k in (0, 2, 4, 6)]


def pack(a, b, c, d):
    return a | (b << 2) | (c << 4) | (d << 6)


def det(n):
    a, b, c, d = unpack(n)
    return fm(a, d) ^ fm(b, c)


def mm(n, m):
    a, b, c, d = unpack(n)
    e, f, g, h = unpack(m)
    return pack(
        fm(a, e) ^ fm(b, g),
        fm(a, f) ^ fm(b, h),
        fm(c, e) ^ fm(d, g),
        fm(c, f) ^ fm(d, h),
    )


S = [n for n in range(256) if det(n) == 1]
I = pack(1, 0, 0, 1)
E = (0, I)
mult = {h: [mm(h, v) for v in range(256)] for h in S}
inv = {h: next(k for k in S if mult[h][k] == I) for h in S}


def mul(x, y):
    a, h = x
    b, k = y
    return (a ^ mult[h][b], mult[h][k])


# A transvection and an element of order five generating SL2(4).
def subgroup(gens):
    paths = {E: ()}
    q = deque([E])
    while q:
        x = q.popleft()
        for j, s in enumerate(gens):
            y = mul(x, s)
            if y not in paths:
                paths[y] = paths[x] + (j,)
                q.append(y)
    return paths


h = pack(1, 1, 0, 1)
k = next(k for k in S if len(subgroup([(0, h), (0, k)])) == 60)
gens = [(I, I), (0, h), (0, k)]
paths = subgroup(gens)
assert len(paths) == 15360
odd = "--c5" in sys.argv
K = (
    next([h for a, h in group] for k0 in S if len(group := subgroup([(0, k0)])) == 5)
    if odd
    else S
)
coset = {}
reps = []
for h0 in S:
    if h0 not in coset:
        i = len(reps)
        reps.append(h0)
        for k0 in K:
            coset[mult[k0][h0]] = i
vertices = range(len(reps) * 256)


def action(x, g):
    a, h = g
    idx, v = divmod(x, 256)
    return 256 * coset[mult[reps[idx]][h]] + mult[inv[h]][v ^ a]


def add(v, w):
    a, b = v
    c, d = w
    return (a ^ c, b ^ d ^ (a & c))


# Quotient by coboundaries by setting tree coordinates to zero.
edges = {}
seen = {0}
q = deque([0])
while q:
    x = q.popleft()
    for j, s in enumerate(gens):
        y = action(x, s)
        if y not in seen:
            seen.add(y)
            q.append(y)
            edges[x, j] = 0
assert len(seen) == len(vertices)
n = 0
for x, j in product(vertices, range(3)):
    if (x, j) not in edges:
        edges[x, j] = 1 << n
        n += 1
step = [[action(x, s) for s in gens] for x in vertices]


def walk(x, w):
    v = (0, 0)
    for j in w:
        v = add(v, (edges[x, j], 0))
        x = step[x][j]
    return v


class Rows:
    """Descending leading-coordinate pivots; close even pivots under doubling."""

    def __init__(self):
        self.basis = {}

    def reduce(self, v, insert=False):
        a, b = v
        while a or b:
            i = (a | b).bit_length()
            bit = 1 << (i - 1)
            old = self.basis.get(i)
            odd = bool(a & bit)
            if old is None or (odd and not old[2]):
                if not insert:
                    return False
                if odd and b & bit:
                    b ^= a
                self.basis[i] = (a, b, odd)
                if not odd and a:
                    self.reduce((0, a), True)
                if old is not None:
                    a, b, _ = old
                    continue
                return True
            c, d, unit = old
            if not unit:
                b ^= d ^ (a & c)
                a ^= c
            elif not odd:
                b ^= c
            else:
                b ^= d ^ (0 if b & bit else c) ^ (a & c)
                a ^= c
        return True

    def insert(self, v):
        self.reduce(v, True)

    def vanishes(self, v):
        return self.reduce(v)


target = [walk(x, 4 * paths[(I, I)]) for x in vertices]
rows = Rows()
bad = [
    g for g in paths if mul(mul(g, g), mul(g, g)) == E and (g[1] != I or not det(g[0]))
]


# Distinct powers generate identical path traces round each orbit.
def orbits(g):
    seen = set()
    for x in vertices:
        if x not in seen:
            yield x
            t = x
            for _ in range(4):
                seen.add(t)
                t = action(t, g)


def check(stage, i):
    if all(rows.vanishes(v) for v in target):
        print(
            f"Identity-matrix path-lift fourth powers vanish at all {len(vertices)} starts after {stage} {i}."
        )
        print(
            f"chords={n} unit_pivots={sum(row[2] for row in rows.basis.values())} even_pivots={sum(not row[2] for row in rows.basis.values())}"
        )
        return True
    return False


if __name__ == "__main__":
    print(f"K={len(K)} Q={len(paths)} bad={len(bad)} generators={gens}", flush=True)
    if "--fixed" in sys.argv:
        for v in target:
            rows.insert(add(v, target[0]))  # Each target is even, hence self-inverse.
        target = target[:1]
    if "--sample" in sys.argv:
        from random import Random

        rng = Random(2049)
        for i in range(1, 50001):
            g = rng.choice(bad)
            x = rng.choice(vertices)
            rows.insert(walk(x, 4 * paths[g]))
            if i % 500 == 0:
                if check("sampled rows", i):
                    sys.exit(0)
                print(f"sampled={i} pivots={len(rows.basis)}", flush=True)
        sys.exit(1)
    for i, g in enumerate(bad, 1):
        w = 4 * paths[g]
        for x in orbits(g):
            rows.insert(walk(x, w))
        if i % 10 == 0 and check("path powers", i):
            sys.exit(0)
    print(
        "Some target cochain survives the path-power test; norm test required.",
        flush=True,
    )
