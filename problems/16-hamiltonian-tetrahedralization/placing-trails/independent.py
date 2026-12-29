"""Independent replay and searches. Python 3.10+, no imports from the finder.

Run next to orders.txt and interval34-witness.txt. All arithmetic is integral.
"""

import json
from ast import literal_eval
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, pairwise, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).parent


def determinant(p, q, r, s):
    # Expansion into six products after subtracting p.
    a, b, c = (x - y for x, y in zip(q, p))
    u, v, w = (x - y for x, y in zip(r, p))
    i, j, k = (x - y for x, y in zip(s, p))
    return a * v * k + b * w * i + c * u * j - c * v * i - b * u * k - a * w * j


class Hull:
    def __init__(self, x):
        self.x = x
        self.ids = tuple(range(len(x)))
        self.full = (1 << len(x)) - 1
        sides = {t: [0, 0] for t in combinations(self.ids, 3)}
        # Every quadruple contributes four signs in increasing face order.
        for t in combinations(self.ids, 4):
            val = determinant(*(x[i] for i in t))
            assert val
            for j, q in enumerate(t):
                f = t[:j] + t[j + 1 :]
                sides[f][(val > 0) ^ (j % 2 == 0)] |= 1 << q
        self.sides = sides
        self.surface = lru_cache(512)(self.surface)
        self.surface(self.full)

    def surface(self, mask):
        ids = [i for i in self.ids if mask >> i & 1]
        exterior = {}
        for t in combinations(ids, 3):
            a, b = self.sides[t]
            if not (a & mask):
                exterior[t] = a
            elif not (b & mask):
                exterior[t] = b
        assert len(exterior) == 2 * len(ids) - 4 and set().union(*exterior) == set(ids)
        return exterior

    def place(self, order):
        assert sorted(order) == list(self.ids)
        cells = [tuple(sorted(order[:4]))]
        used = sum(1 << i for i in order[:4])
        yield cells, used
        for i in order[4:]:
            new = [
                tuple(sorted((*f, i)))
                for f, outside in self.surface(used).items()
                if outside >> i & 1
            ]
            assert new
            used |= 1 << i
            cells.extend(new)
            yield cells, used

    def check(self, cells, used):
        assert len(cells) == len(set(cells))
        by = defaultdict(list)
        for i, t in enumerate(cells):
            for f in combinations(t, 3):
                by[f].append(i)
        surf = self.surface(used)
        assert {f for f, u in by.items() if len(u) == 1} == set(surf)

        def vol(t):
            return abs(determinant(*(self.x[j] for j in t)))

        apex = min(j for j in self.ids if used >> j & 1)
        assert sum(map(vol, cells)) == sum(vol((*f, apex)) for f in surf)
        dual = [set() for i in cells]
        for f, row in by.items():
            if len(row) == 1:
                continue
            u, v = row
            (first,) = set(cells[u]) - set(f)
            (second,) = set(cells[v]) - set(f)
            x, _y = self.sides[f]
            assert bool(x >> first & 1) != bool(x >> second & 1)
            dual[u].add(v)
            dual[v].add(u)
        return dual


def robust(graph):
    for omit in range(len(graph)):
        todo = [(omit + 1) % len(graph)]
        seen = {omit}
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            todo.extend(graph[i] - seen)
        if len(seen) < len(graph):
            return False
    return len(graph) > 2


def reduce_dual(graph):
    """Independent contraction certificate. First suppress every double edge."""
    edges = Counter((i, j) for i, row in enumerate(graph) for j in row if i < j)
    remaining = len(graph)
    while remaining > 1:
        pair = next((p for p, w in edges.items() if w > 1), None)
        if pair:
            group = set(pair)
        else:
            hood = defaultdict(set)
            for a, b in edges:
                hood[a].add(b)
                hood[b].add(a)
            witness = next(
                (
                    (a, b, max(hood[a] & hood[b]))
                    for a, b in sorted(edges, reverse=True)
                    if hood[a] & hood[b]
                ),
                None,
            )
            if witness is None:
                return False
            group = set(witness)
        label = max(group)
        nxt = Counter()
        for (u, v), w in edges.items():
            i = label if u in group else u
            j = label if v in group else v
            if i != j:
                nxt[min(i, j), max(i, j)] += w
        edges = nxt
        remaining -= len(group) - 1
    return True


def parity(graph):
    """Directly enumerate connected spanning edge sets on small duals."""
    edges = [(u, v) for u, row in enumerate(graph) for v in row if u < v]
    n = len(graph)
    reached = set()
    for mask in range(1 << len(edges)):
        if mask.bit_count() < n - 1:
            continue
        roots = list(range(n))
        odd = 0
        for j, (u, v) in enumerate(edges):
            if mask >> j & 1:
                odd ^= (1 << u) | (1 << v)
                a, b = roots[u], roots[v]
                if a != b:
                    roots = [a if p == b else p for p in roots]
        if len(set(roots)) == 1:
            reached.add(odd)
    return len(reached) == 1 << (n - 1)


def branches(octa):
    for peak, expected in (([330, 60, 60], 2), ([330, 330, 330], 6)):
        x = [peak] + [
            [(v - i ** (k + 1)) // 10**15 for k, v in enumerate(pt)]
            for i, pt in enumerate(octa)
        ]
        g = Hull(
            [
                [c * 10**15 + j ** (k + 1) for k, c in enumerate(pt)]
                for j, pt in enumerate(x)
            ]
        )
        patch = [t for t, positive in g.surface(g.full - 1).items() if positive & 1]
        centers = {}
        for a, b in permutations(range(1, 7), 2):
            order = sorted(set(range(1, 7)) - {a, b}) + [a, b, 0]
            records = [(tuple(cells), used) for cells, used in g.place(order)]
            cells, _old = records[-2]
            if len(cells) == 4:
                center = frozenset.intersection(*map(frozenset, cells))
                assert len(center) == 2
                centers[center] = records[-1]
        assert len(centers) == 3
        count = 0
        for a, b, c in permutations(patch, 3):
            if len(set(a) & set(b)) == len(set(b) & set(c)) == 2:
                center = frozenset(a) ^ frozenset(b)
                dual = g.check(*centers[center])
                assert robust(dual) and parity(dual)
                count += 1
        assert count == expected
        print("Bases", len(patch), "valid oriented triples", count, flush=True)


def orders():
    rows = [json.loads(row) for row in (here / "orders.txt").read_text().splitlines()]
    checked = 0
    for case in rows:
        g = Hull(case["vertices"])
        sizes = []
        for name in ("compact", "connected"):
            for cells, used in g.place(case[name]):
                adj = g.check(cells, used)
                if name == "compact":
                    assert reduce_dual(adj)
                elif used.bit_count() >= 7:
                    assert robust(adj) and reduce_dual(adj)
                checked += 1
            n = len(g.x)
            ceiling = (n - 3) * (n - 2) // 2 if n <= 11 else 8 * n - 52
            assert len(cells) <= ceiling
            sizes.append(len(cells))
        print(case["name"], len(g.x), sizes, flush=True)
        if case["name"] == "octahedron":
            counts = Counter()
            for u, v in permutations(g.ids, 2):
                order = sorted(set(g.ids) - {u, v}) + [u, v]
                cells = list(g.place(order))[-1][0]
                dual = g.check(cells, g.full)
                assert parity(dual) == (len(cells) == 5)
                assert len(cells) in (4, 5)
                if len(cells) == 4:
                    assert all(len(q) == 2 for q in dual)
                else:
                    assert not robust(dual)
                counts[len(cells)] += 1
            assert counts == {4: 12, 5: 18}
            print("Octahedral placing orders by cell count", dict(counts))
            branches(g.x)
    print("All checked prefixes", checked, flush=True)


def chronology():
    axis = tuple(
        tuple(s * int(i == j) for i in range(3)) for j in range(3) for s in (1, -1)
    )
    base = [tuple(300000 * z for z in q) for q in axis]
    for a, b, c in product((0, 1), (2, 3), (4, 5)):
        for j in (a, b, c):
            base.append(
                tuple(
                    101049 * (axis[a][i] + axis[b][i] + axis[c][i]) - 150 * axis[j][i]
                    for i in range(3)
                )
            )
    coords = [tuple(2000000 * z for z in q) for q in base]
    for a, b in product((0, 1), (2, 3)):
        coords.append(tuple(300000300000 * (axis[a][i] + axis[b][i]) for i in range(3)))
    g = Hull(
        [
            tuple(10**18 * x + j ** (i + 1) for i, x in enumerate(p))
            for j, p in enumerate(coords)
        ]
    )
    facets = g.surface(g.full)
    for a, b, c in combinations(g.ids, 3):
        if all(
            any(x in f and y in f for f in facets) for x, y in ((a, b), (b, c), (c, a))
        ):
            assert (a, b, c) in facets
    # Recompute the entire boundary at each deletion, and enumerate cap walks
    # by extension through shared triangles, without assuming the dual is a tree.
    depth = Counter()

    @lru_cache(None)
    def possible(mask, port):
        k = 34 - mask.bit_count()
        depth[k] += 1
        if mask.bit_count() == 4:
            return True
        for v in port or g.ids:
            nextmask = mask ^ (1 << v)
            patch = frozenset(
                f for f, outside in g.surface(nextmask).items() if outside >> v & 1
            )
            assert patch
            todo = [(f, patch - {f}) for f in patch if set(port) <= {*f, v}]
            while todo:
                endpoint, unused = todo.pop()
                if not unused and possible(nextmask, endpoint):
                    return True
                for f in unused:
                    if len(set(f) & set(endpoint)) == 2:
                        todo.append((f, unused - {f}))
        return False

    assert not possible(g.full, ())
    assert [depth[i] for i in range(8)] == [1, 56, 64, 56, 48, 48, 32, 8]
    assert sum(depth.values()) == 313
    order, walk = literal_eval((here / "interval34-witness.txt").read_text())
    walk = [tuple(sorted(t)) for t in walk]
    assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(walk))
    index = {q: i for i, q in enumerate(walk)}
    assert len(index) == len(walk) == 88
    for cells, mask in g.place(order):
        g.check(cells, mask)
        used = [index[q] for q in cells]
        assert len(used) == max(used) - min(used) + 1
    assert set(cells) == set(walk)
    print("34 vertices, 313 rejected states, 88-cell witness verified", flush=True)


if __name__ == "__main__":
    chronology()
    orders()
