"""Independent geometry and census checks.

Run node extensions.mjs --json | python3 check.py. Python 3.10+ suffices.
All geometry here is in an affine chart scaled to integer triples.
"""

import json
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, pairwise
from math import lcm


def check_order(cells, first, last):
    assert first <= cells[0] and last <= cells[-1]
    assert len(set(cells)) == len(cells)
    for a, b in zip(cells, cells[1:] + cells[:1]):
        assert len(a & b) == 3


def order_flags(cells, first, last):
    """For each visited set and endpoint, track all possible starts."""
    n = len(cells)
    edges = [sum(1 << i for i, u in enumerate(cells) if len(t & u) == 3) for t in cells]

    def owner(face):
        return next(i for i, t in enumerate(cells) if face <= t)

    head, tail = owner(first), owner(last)
    paths = {(1 << i, i): 1 << i for i in range(n)}
    for _ in range(n - 1):
        longer = {}
        for (used, end), starts in paths.items():
            free = edges[end] & ~used
            while free:
                bit = free & -free
                free -= bit
                state = (used | bit, bit.bit_length() - 1)
                longer[state] = longer.get(state, 0) | starts
        paths = longer
    cycle = any(edges[i] & starts for (_, i), starts in paths.items())
    marked = bool(paths.get(((1 << n) - 1, tail), 0) & (1 << head))
    return bool(paths), cycle, marked


def maximal_cliques(graph):
    """Bron-Kerbosch with a pivot, using the compatibility graph."""

    def visit(clique, available, excluded):
        if not available and not excluded:
            yield tuple(clique)
            return
        pivot = max(available | excluded, key=lambda i: len(available & graph[i]))
        for v in available - graph[pivot]:
            yield from visit(clique + [v], available & graph[v], excluded & graph[v])
            available.remove(v)
            excluded.add(v)

    yield from visit([], set(graph), set())


class Configuration:
    def __init__(self, row):
        h = [tuple(map(int, t)) for t in row["representatives"]]
        # Keep the memoized geometry local to this configuration.
        self.normal = cache(self.normal)
        self.orient = cache(self.orient)
        self.separated = cache(self.separated)
        self.n = len(h)
        self.labels = set(range(self.n))
        weights = [z + 10 * w for _, _, z, w in h]
        assert min(weights) > 0
        common = lcm(*weights)
        self.points = [
            tuple(coord * (common // weights[i]) for coord in (u, v, w))
            for i, (u, v, _, w) in enumerate(h)
        ]
        assert all(self.orient(*q) for q in combinations(self.labels, 4))
        self.p = self.hull(self.labels)
        self.q = self.hull(self.labels - {7})
        assert self.p == set(map(frozenset, row["P"]))
        assert self.q == set(map(frozenset, row["Q"]))
        self.vp = sum(self.volume(f | {0}) for f in self.p if 0 not in f)
        self.vq = sum(self.volume(f | {0}) for f in self.q if 0 not in f)
        self.old, self.fixed = [
            list(map(frozenset, row[name])) for name in ("old", "fixed")
        ]
        self.first, self.last = self.old[0] - {6}, self.old[-1] - {6}
        assert self.first in self.p and self.last in self.p
        assert len(self.first & self.last) == 2
        for cells, boundary, volume in [
            (self.old, self.q, self.vq),
            (self.fixed, self.p, self.vp),
        ]:
            check_order(cells, self.first, self.last)
            self.verify(cells, boundary, volume)
        assert len(set(self.old) - set(self.fixed)) == 2
        assert sum(not t & {6, 7} for t in self.fixed) == 1

    def difference(self, i, j):
        return tuple(a - b for a, b in zip(self.points[i], self.points[j]))

    def normal(self, a, b, c):
        x, y, z = self.difference(b, a)
        u, v, w = self.difference(c, a)
        return y * w - z * v, z * u - x * w, x * v - y * u

    def orient(self, a, b, c, d):
        return sum(p * q for p, q in zip(self.normal(a, b, c), self.difference(d, a)))

    def hull(self, ids):
        faces = set()
        for f in combinations(sorted(ids), 3):
            if len({self.orient(*f, i) > 0 for i in ids - set(f)}) == 1:
                faces.add(frozenset(f))
        return faces

    def volume(self, t):
        return abs(self.orient(*sorted(t)))

    def separated(self, t, u):
        # Seek a weak separating plane. All shared labels must lie on it.
        # An extreme ray of the cone of separators has three tight labels.
        for f in combinations(sorted(t | u), 3):
            if not (t & u) <= set(f):
                continue
            a = [self.orient(*f, i) for i in t]
            b = [self.orient(*f, i) for i in u]
            if min(a) >= 0 >= max(b) or min(b) >= 0 >= max(a):
                return True
        return False

    def verify(self, cells, faces, volume):
        assert sum(map(self.volume, cells)) == volume
        assert all(self.separated(t, u) for t, u in combinations(cells, 2))
        counts = Counter(frozenset(f) for t in cells for f in combinations(t, 3))
        assert {f for f, count in counts.items() if count == 1} == faces
        assert max(counts.values()) <= 2

    def census(self):
        # Every complete mesh is a maximal compatible set. A maximal
        # set can have holes, which the exact volume test detects.
        assert self.n == 8
        assert self.first == {2, 3, 5} and self.last == {3, 4, 5}
        graph = {frozenset(t): set() for t in combinations(self.labels, 4)}
        for a, b in combinations(graph, 2):
            if self.separated(a, b):
                graph[a].add(b)
                graph[b].add(a)
        maximal = 0
        counts = defaultdict(lambda: [0, 0, 0, 0])
        best = [len(self.old) + 1] * 3
        sizes = Counter()
        for cells in maximal_cliques(graph):
            maximal += 1
            if sum(map(self.volume, cells)) != self.vp:
                continue
            self.verify(cells, self.p, self.vp)
            off = sum(not t & {6, 7} for t in cells)
            sizes[len(cells)] += 1
            result = order_flags(cells, self.first, self.last)
            for j, flag in enumerate([1, *result]):
                counts[off][j] += int(flag)
            for j, flag in enumerate(result):
                if flag:
                    best[j] = min(best[j], len(set(self.old) - set(cells)))
        expected = [
            [7, 7, 0, 0],
            [25, 25, 15, 4],
            [32, 32, 24, 7],
            [30, 30, 18, 9],
            [25, 25, 10, 4],
            [9, 9, 1, 0],
        ]
        assert maximal == 214 and len(counts) == 6
        assert [counts[k] for k in range(6)] == expected
        assert best == [0, 2, 2] and max(sizes) == 13
        print(f"{maximal} maximal compatible sets, {sum(sizes.values())} meshes")
        print("Counts by cells missing both poles", expected)
        print("Minimum old cells lost for free path, cycle, marked path", best)

    def verify_links(self, paths):
        disk = {t for t in self.p if not t & {6, 7}}
        edges = {frozenset(e) for t in disk for e in combinations(t, 2)}
        # Count increasing paths using orientations at the edge 67.
        before = {
            (i, j)
            for i in self.labels - {6, 7}
            for j in self.labels - {6, 7}
            if self.orient(6, 7, i, j) * self.orient(6, 7, 0, 2) > 0
        }
        order = sorted(
            self.labels - {6, 7}, key=lambda v: sum(j == v for i, j in before)
        )
        assert order[0] == 0 and order[-1] == 2
        assert all(pair in before for pair in combinations(order, 2))
        counts = {0: 1}
        for i in order[1:]:
            counts[i] = sum(counts[j] for j in counts if frozenset([i, j]) in edges)
        assert counts[2] == len(paths) == len(set(map(tuple, paths)))
        for path in paths:
            assert path[0] == 0 and path[-1] == 2
            assert all(edge in before for edge in pairwise(path))
            link = {frozenset(e) for e in pairwise(path)}
            assert link <= edges
            # Force each pole by testing geometric compatibility with
            # established cells. No disk-side propagation is used.
            cells = [e | {6, 7} for e in link]
            todo = set(disk)
            while todo:
                done = []
                for f in todo:
                    valid = [
                        f | {a}
                        for a in (6, 7)
                        if all(self.separated(f | {a}, t) for t in cells)
                    ]
                    assert valid
                    if len(valid) == 1:
                        cells.append(valid[0])
                        done.append(f)
                assert done
                todo.difference_update(done)
            self.verify(cells, self.p, self.vp)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    rows = json.load(sys.stdin)
    expected = [
        (8, 7),
        (10, 11),
        (11, 16),
        (12, 15),
        (13, 20),
        (14, 43),
        (14, 19),
        (15, 24),
        (16, 47),
        (17, 124),
        (18, 51),
        (13, 27),
        (14, 38),
    ]
    assert len(rows) == len(expected)
    for row, (n, count) in zip(rows, expected):
        case = Configuration(row)
        assert case.n == n and len(row["paths"]) == count
        if n == 8:
            case.census()
        case.verify_links(row["paths"])
        print(f"{n} vertices, {count} links, old and repaired cycles verified")
        case.separated.cache_clear()
        case.orient.cache_clear()
        case.normal.cache_clear()


if __name__ == "__main__":
    main()
