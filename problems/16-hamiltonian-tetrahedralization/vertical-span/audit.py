"""Enumerate all fillings on small cores and solve their contracted dual graphs."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import sys

from geometry import bracket, simplex
from scan import cuts, powerset, span_cost

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class Fan:
    def __init__(self, m, planar):
        self.m = m
        self.a, self.b = m + 1, m + 2
        if planar:
            self.points = [(i, (m + 1)**2 - i*i, 0) for i in range(m + 1)]
            self.points.extend([(0, 0, 1), (0, 0, -1)])
        else:
            self.points = [(i, i*i, i*i*i) for i in [*range(1, m + 2), 0, m + 2]]
        self.ids = range(m + 3)
        self.ends = [simplex(self.a, self.b, i) for i in (0, m)]
        self.wall = {i: [simplex(x, i - 1, i) for x in (self.a, self.b)]
                     for i in range(1, m + 1)}
        self.outside = set(self.ends).union(*self.wall.values())
        self.data = {}
        self.candidates = defaultdict(list)
        self.size = {}
        self.core = {simplex(self.a, self.b, i - 1, i) for i in range(1, m + 1)}
        for t in combinations(self.ids, 4):
            vol = abs(bracket(*(self.points[i] for i in t)))
            if vol == 0:
                continue
            self.size[t] = vol
            self.data[t] = {}
            for j in t:
                f = tuple(i for i in t if i != j)
                sign = self.direction(f, j)
                self.data[t][f] = sign
                self.candidates[(f, sign)].append(t)
        self.volume = sum(self.size[t] for t in self.core)
        self.boundary = {}
        for f in combinations(self.ids, 3):
            signs = {self.direction(f, i) for i in self.ids if i not in f}
            if len(signs) == 1:
                assert 0 not in signs
                self.boundary[f] = signs.pop()
        assert set(self.boundary) == self.outside

    @lru_cache(None)
    def direction(self, f, i):
        d = bracket(*(self.points[j] for j in (*f, i)))
        return (d > 0) - (d < 0)

    @lru_cache(None)
    def compatible(self, t, u):
        first, second = set(t), set(u)
        unseparated = first ^ second
        for f in combinations(sorted(first | second), 3):
            values = {i: self.direction(f, i) for i in first | second}
            left = {values[i] for i in first} - {0}
            right = {values[i] for i in second} - {0}
            if left.isdisjoint(right):
                unseparated -= {i for i, d in values.items() if d}
        return not unseparated

    def lists(self, need=None, done=None, mesh=()):
        if need is None:
            need, done = self.boundary, set()
        if not need:
            assert sum(self.size[t] for t in mesh) == self.volume
            assert all(self.compatible(u, v) for u, v in combinations(mesh, 2))
            yield mesh
            return
        choice = min(need.items(), key=lambda q: len(self.candidates[q]))
        for t in self.candidates[choice]:
            if any(f in done or need.get(f, side) != side for f, side in self.data[t].items()):
                continue
            open_now, fixed = need.copy(), done.copy()
            for f, side in self.data[t].items():
                if f in open_now:
                    del open_now[f]
                    fixed.add(f)
                else:
                    open_now[f] = -side
            yield from self.lists(open_now, fixed, (*mesh, t))

    def graph(self, mesh, marked):
        edges = []
        at = {}
        for i, t in enumerate(mesh):
            for f in self.data[t]:
                if f in at:
                    edges.append((at[f], i))
                at[f] = i
        top = len(mesh)
        for pair in [self.ends, *(self.wall[i] for i in sorted(marked))]:
            for owner in sorted({at[f] for f in pair}):
                edges.append((owner, top))
            top += 1
        return top, tuple(sorted(edges))


def minimum(n, edges):
    """Search path covers from an endpoint, using at most budget paths."""
    graph = [0] * n
    for a, b in edges:
        graph[a] |= 1 << b
        graph[b] |= 1 << a

    def vertices(mask):
        while mask:
            u = mask & -mask
            yield u.bit_length() - 1
            mask ^= u

    @lru_cache(None)
    def profile(mask):
        deg = [(graph[i] & mask).bit_count() for i in range(n)]
        ends = sum(max(0, 2 - deg[x]) for x in vertices(mask))
        smallest = min(deg[x] for x in vertices(mask))
        starts = [x for x in vertices(mask) if deg[x] == smallest]
        if smallest < 2:
            # Any leaf is an endpoint in every cover. A singleton also works.
            starts = starts[:1]
        else:
            starts = sorted(vertices(mask), key=deg.__getitem__)
        return deg, ends, starts

    @lru_cache(None)
    def possible(mask, start, budget):
        rest = mask ^ (1 << start)
        if not rest:
            return True
        deg, ends, _ = profile(mask)
        if ends + int(deg[start] > 1) > 2 * budget:
            return False
        for nxt in sorted(vertices(graph[start] & rest), key=deg.__getitem__):
            if possible(rest, nxt, budget):
                return True
        return budget > 1 and begin(rest, budget - 1)

    @lru_cache(None)
    def begin(mask, budget):
        _, ends, starts = profile(mask)
        if ends > 2 * budget:
            return False
        return any(possible(mask, i, budget) for i in starts)

    result = next(q for q in range(1, n + 1) if begin((1 << n) - 1, q))
    for routine in (begin, possible, profile):
        routine.cache_clear()
    return result


def check(m, planar):
    fan = Fan(m, planar)
    meshes = list(fan.lists())
    assert len(meshes) == len({frozenset(t) for t in meshes})
    tested = 0
    for marked in powerset(m):
        record = {}
        best_size = best_loss = 10**6
        for mesh in meshes:
            seams = {simplex(fan.a, fan.b, j): j for j in range(1, m)}
            lost = frozenset(i for f, i in seams.items()
                             if not any(set(f) <= set(t) for t in mesh))
            amount = len(fan.core - set(mesh))
            assert amount == len(lost | {i + 1 for i in lost})
            number = minimum(*fan.graph(mesh, marked))
            tested += 1
            assert number >= len(cuts(m, lost, marked))
            assert len(mesh) >= m + len(lost)
            if len(mesh) == m + len(lost):
                record[lost] = min(record.get(lost, number), number)
            if number == 1:
                best_size, best_loss = min(best_size, len(mesh)), min(best_loss, amount)
        assert len(record) == 2**(m - 1)
        assert all(number == len(cuts(m, lost, marked)) for lost, number in record.items())
        assert (best_size - m, best_loss) == span_cost(marked)
    print("planar" if planar else "moment", m, "fillings", len(meshes), "graphs", tested)


if __name__ == "__main__":
    sizes = list(map(int, sys.argv[1:])) or [1, 2, 3, 4, 5]
    for m in sizes:
        for planar in (False, True):
            check(m, planar)
