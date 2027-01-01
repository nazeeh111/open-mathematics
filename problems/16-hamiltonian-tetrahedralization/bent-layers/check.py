"""Exact checks for Crossings between layers in Hamiltonian tetrahedralizations.

Run with python3 -B check.py.  No packages or generated tables are required.
The checks use abstract oriented triangles.  The realization argument is in the paper.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product


if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def cyclic(seq):
    return zip(seq, seq[1:] + seq[:1])


def I(j):
    return ('I', j)


def O(j):
    return ('O', j)


@dataclass(frozen=True)
class Block:
    u: int
    v: int
    g: int
    h: int

    @property
    def m(self):
        return self.u + self.v + self.g + self.h

    @property
    def r(self):
        return self.u + self.g - 1

    @property
    def cost(self):
        return 2 * min((self.g + 2) // 3, (self.h + 1) // 3) + 1

    def words(self):
        assert min(self.u, self.v) >= 5 and min(self.g, self.h) >= 1
        return [
            (1,) * (self.u - 1) + (self.m - self.u + 1,),
            (1,) * self.m,
            (0,) * self.r + (1,) * self.v + (0,) * (self.h + 1),
        ]

    def even(self, i, j):
        assert 0 <= i < self.u - 1 and 0 <= j < self.v - 1
        y = self.r + j
        return [
            [(I(i), O(i)), (I(i + 1), O(i + 1)), (O(y), O(y + 1))],
            [(I(z), O(z)) for z in (i, i + 1, y, y + 1)],
            [(I(i), I(i + 1)), (I(y), O(j)), (I(y + 1), O(j + 1))],
        ]

    def odd(self):
        a = self.cost // 2
        reverse = (self.g + 2) // 3 > a
        t = self.u - 2 + self.h if reverse else self.r
        x = t - 3 * a
        us = [(I(x), O(x))]
        ws = []
        vs = []
        for d in range(a + 1):
            z = 3 * d + x
            ws.append((I(z), O(z)))
            if d < a:
                us.append((O(z + 2), O(z + 3)))
                ws.append((O(z + 1), I(z + 2)))
                vs.append((I(z), I(z + 1)))
        vs.append((I(t), O(0)))
        if not reverse:
            return x, 0, [us, ws, vs]

        def rev(k, tags):
            return [(k(b), k(a)) for a, b in tags]

        def ru(pt):
            sign, j = pt
            if sign == 'I':
                return I(self.u - 1 - j)
            return O((self.u - 2 - j) % self.m)

        def rw(pt):
            sign, j = pt
            return sign, (self.u - (2 if sign == 'I' else 3) - j) % self.m

        def rv(pt):
            sign, j = pt
            if sign == 'O':
                return O(self.v - 1 - j)
            return I((self.u - 3 - j) % self.m)

        return self.u - 1 - x, self.v - 1, [rev(ru, us), rev(rw, ws), rev(rv, vs)]

    def relaxed(self):
        # Independent lower check. At each intermediate site, allow either
        # direction of reflection and allow revisits of the same indices.
        left = {self.m - 1, *range(self.u)}
        right = set(range(self.r, self.r + self.v + 1))
        q = deque((x, 0, 0) for x in left)
        seen = set()
        while q:
            x, side, d = q.popleft()
            if (x, side) in seen:
                continue
            seen.add((x, side))
            for y in (x, (x + (1 if side else -1)) % self.m):
                if not side and y in right:
                    return d + 1
                for z in ((y - 1) % self.m, (y + 1) % self.m):
                    q.append((z, 1 - side, d + 1))
        raise AssertionError('No chain')


class Sphere:
    """Reconstruct oriented triangles, then use incidence to recover the dual."""

    def __init__(self, n):
        self.serial = n + 1
        self.a = list(range(1, n + 1))
        self.f = []
        self.layers = []
        self.lookup = []
        self.cuts = []
        self.ring([(0, self.a[j], self.a[j - 1]) for j in range(n)],
                  [O(j) for j in range(n)], [])

    def ring(self, faces, tags, cuts):
        xs = list(range(len(self.f), len(self.f) + len(faces)))
        assert len(xs) == len(tags) == len(set(tags))
        self.layers.append(xs)
        self.lookup.append(dict(zip(tags, xs)))
        self.cuts.append(cuts)
        self.f.extend(faces)

    def add(self, c, cuts, rotation=0):
        rotation %= len(self.a)
        a = self.a[-rotation:] + self.a[:-rotation]
        assert len(a) == len(c)
        b = list(range(self.serial, self.serial + sum(c)))
        self.serial += len(b)
        z, tri, tags = 0, [], []
        for j, t in enumerate(c):
            tri.append((a[j - 1], a[j], b[z - 1]))
            tags.append(I(j))
            for _ in range(t):
                tri.append((a[j], b[z], b[z - 1]))
                tags.append(O(z))
                z += 1
        self.ring(tri, tags, cuts)
        self.a = b

    def insert(self, b, cuts, rotation=0):
        for j, (c, cut) in enumerate(zip(b.words(), cuts, strict=True)):
            self.add(c, cut, rotation if j == 0 else 0)

    def alternate(self, j, shift, through=2):
        w = len(self.a)
        assert shift in (0, -1)
        links = []
        for k in range(through):
            t = (j + k) % w
            links.append((I(t), O(t)) if shift == 0 else (O((t - 1) % w), I(t)))
        self.add((1,) * w, links)

    def finish(self, l, r=None):
        a = self.a
        w = len(self.layers[0])
        self.cuts[0] = [(O(l), O((l + 1) % w))]
        self.ring([(self.serial, a[j - 1], a[j]) for j in range(len(a))],
                  [I(j) for j in range(len(a))],
                  [] if r is None else [(I(r), I((r + 1) % len(a)))])

    def dual(self):
        triples = set(map(frozenset, self.f))
        assert len(triples) == len(self.f)
        oriented = {}
        nbr = defaultdict(set)
        for h, tri in enumerate(self.f):
            for i, j in cyclic(tri):
                assert (i, j) not in oriented
                oriented[i, j] = h
                nbr[i].add(j)
        dual = defaultdict(set)
        for (i, j), h in oriented.items():
            dual[h].add(oriented[j, i])
        assert len(nbr) - len(oriented) // 2 + len(self.f) == 2
        assert all(len(dual[h]) == 3 for h in range(len(self.f)))
        assert all(len(nbr[x]) >= 5 for x in nbr)
        # Triangle test and absence of induced squares by two-step walks.
        for x in nbr:
            for y in nbr[x]:
                common = nbr[x] & nbr[y]
                assert len(common) == 2
                assert all(frozenset((x, y, z)) in triples for z in common)
            for y, z in combinations(nbr[x], 2):
                if z not in nbr[y]:
                    assert (nbr[y] & nbr[z]) - {x} <= nbr[x]
        for ring in self.layers:
            assert all(y in dual[x] for x, y in cyclic(ring))
        return dual

    def verify(self, counts, ends=None):
        dual = self.dual()
        where = {x: i for i, cyc in enumerate(self.layers) for x in cyc}
        assert len(where) == len(self.f)
        wanted = set(range(len(self.f))) if ends is None else set().union(*self.layers[:-1])
        route = defaultdict(set)
        for i, (cyc, table, cuts) in enumerate(zip(self.layers, self.lookup, self.cuts,
                                                   strict=True)):
            if cyc[0] not in wanted:
                continue
            remove = {(table[x], table[y]) for x, y in cuts}
            assert remove <= set(cyclic(cyc))
            assert len(set().union(*(set(t) for t in remove))) == 2 * len(cuts)
            for a, b in cyclic(cyc):
                if (a, b) not in remove:
                    route[a].add(b)
                    route[b].add(a)
            for a in cyc:
                assert len(route[a]) in (1, 2)
                if len(route[a]) == 1 and (ends is None or a not in ends):
                    b, = dual[a] - set(cyc)
                    assert b in wanted and abs(where[a] - where[b]) == 1
                    route[a].add(b)
        assert all(x in route[y] and y in dual[x] for x in wanted for y in route[x])
        degrees = {x for x in wanted if len(route[x]) == 1}
        assert degrees == (set() if ends is None else set(ends))
        x = min(wanted) if ends is None else ends[0]
        queue, visited = [x], {x}
        for u in queue:
            for y in route[u]:
                if y not in visited:
                    queue.append(y)
                    visited.add(y)
        assert visited == wanted
        actual = [0] * len(counts)
        for x in wanted:
            for y in route[x]:
                if where[x] < where[y]:
                    actual[where[x]] += 1
        assert actual == counts
        return len(wanted)


def marked(b, first, last):
    a, z, table = b.odd()
    S = Sphere(b.u)
    f = (first + 1) % b.u
    for _ in range(b.u - 1):
        shift = 0 if f == a else -1
        S.alternate(f, shift, 1)
        f = (f + shift) % b.u
    assert f == a
    S.insert(b, table)
    for _ in range(b.v - 1):
        shift = 0 if z == last else -1
        S.alternate(z, shift, 1)
        z = (z + shift) % b.v
    assert z == last
    S.finish(first)
    counts = [1] * b.u + [b.cost, b.cost] + [1] * (b.v - 1)
    ends = S.lookup[0][O(first)], S.lookup[-2][O(last)]
    return S.verify(counts, ends)


def unmarked(b, i, j):
    S = Sphere(b.u)
    S.insert(b, b.even(i, j))
    S.alternate(j, 0)
    S.finish(i)
    return S.verify([2, 4, 4, 2], (S.lookup[-2][O(j)], S.lookup[-2][O(j + 1)]))


def turns(blocks, rotations, left, right):
    # These are the cuts of the two cap cycles, chosen independently.
    u, v = blocks[0].u, blocks[-1].v
    S = Sphere(u)
    i = min(left, u - 2)
    S.alternate(left, i - left)
    counts = [2, 2]
    for t, b in enumerate(blocks):
        offset = rotations[t - 1] if t else 0
        if t + 1 == len(blocks):
            j = right if right < v - 1 else 0
        else:
            j = next(x for x in range(b.v - 1) if (x + rotations[t]) % b.v != b.v - 1)
        S.insert(b, b.even(i, j), offset)
        counts.extend([4, 4, 2])
        if t + 1 < len(blocks):
            i = (j + rotations[t]) % b.v
    S.alternate(j, 0 if j == right else -1)
    counts.append(2)
    S.finish(left, right)
    return S.verify(counts)


def figure_one():
    """Verify both sets of interface loads in the illustrated 117-cell mesh."""
    b = Block(5, 5, 6, 7)
    x, z, table = b.odd()
    assert (x, z) == (4, 0)
    sphere = Sphere(b.u)
    sphere.insert(b, table)
    sphere.alternate(z, 0, 1)
    sphere.finish(3)
    ends = sphere.lookup[0][O(3)], sphere.lookup[-2][O(0)]
    assert sphere.verify([1, 5, 5, 1], ends) == 117
    assert unmarked(b, 0, 1) == 117
    print("Both walks in Figure 1 verified on the same 117-cell mesh.")


def main():
    figure_one()
    checks = defaultdict(int)
    for g, h in product(range(1, 11), repeat=2):
        b = Block(5 + g % 3, 5 + h % 4, g, h)
        assert b.relaxed() == b.cost
        marked(b, g % b.u, h % b.v)
        checks['marked'] += 1
        for i, j in ((0, 0), (b.u - 2, b.v - 2), (g % (b.u - 1), h % (b.v - 1))):
            unmarked(b, i, j)
            checks['free'] += 1
    for s in (2, 5, 30):
        b = Block(5, 5, 3 * s, 3 * s + 1)
        assert b.relaxed() == b.cost == 2 * s + 1
        for i, j in product(range(5), repeat=2):
            marked(b, i, j)
            checks['marked'] += 1
        for i, j in product(range(4), repeat=2):
            unmarked(b, i, j)
            checks['free'] += 1
    blocks = [Block(5, 6, 6, 7), Block(6, 7, 7, 10), Block(7, 5, 9, 11)]
    for offsets in product(range(6), range(7)):
        for i, j in product(range(5), repeat=2):
            turns(blocks, offsets, i, j)
            checks['cycles'] += 1
    print('Verified', checks['marked'], 'prescribed passages,', checks['free'],
          'unmarked paths and', checks['cycles'], 'cycles with independent cap cuts.')


if __name__ == '__main__':
    main()
