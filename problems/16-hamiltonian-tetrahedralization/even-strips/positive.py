"""Rotation, cycle and sparsity routines from the companion positive.py.

Python 3.10+, standard library. Imported by mixed.py and supports.py.
The search is untrusted. Every density contradiction is counted directly on
the indicated sites, and every cycle is traced in the actual rotation system.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def records(name):
    with Path(__file__).with_name(name).open(encoding="ascii") as lines:
        for line in lines:
            yield tuple(map(int, line.split()))


@dataclass(frozen=True)
class Move:
    support: frozenset
    ports: tuple  # two pairs of links, each directed from inside to outside


class Sphere:
    def __init__(self, n, rotation):
        assert n >= 4 and len(rotation) == 3 * n
        graph = [rotation[i:i+3] for i in range(0, 3*n, 3)]
        for a, row in enumerate(graph):
            assert len(set(row)) == 3 and a not in row
            assert all(0 <= b < n and a in graph[b] for b in row)
        self.graph = graph

        # The directed links with the successor rule give the sites of T.
        label = {}
        stars = []
        for u, row in enumerate(graph):
            for v in row:
                if (u, v) in label:
                    continue
                a, b = u, v
                ring = []
                while (a, b) not in label:
                    label[a, b] = len(stars)
                    ring.append(a)
                    a, b = b, graph[b][(graph[b].index(a) + 1) % 3]
                assert (a, b) == (u, v) and len(set(ring)) == len(ring) >= 4
                stars.append(frozenset(ring))
        triangles = [frozenset(label[u, v] for v in row)
                     for u, row in enumerate(graph)]
        assert len(set(triangles)) == n and all(len(t) == 3 for t in triangles)
        assert 2 * len(stars) == n + 4
        self.stars = stars
        self.triangles = triangles
        self.sides = []
        self.moves = []
        self.incident = [set() for _ in graph]
        # Dual links are numbered by scanning each row and taking a<b.
        for a, row in enumerate(graph):
            for b in row:
                if a >= b:
                    continue
                side = triangles[a] & triangles[b]
                assert len(side) == 2
                support = frozenset((a, b))
                for t in support:
                    self.incident[t].add(len(self.sides))
                self.sides.append(tuple(sorted(side)))
                groups = tuple(tuple((t, u) for t in (a, b) for u in graph[t]
                                     if u not in support and x in triangles[u])
                               for x in sorted(side))
                self.moves.append(Move(support, groups))
        assert len(set(self.sides)) == len(self.sides) == 3*n//2
        assert {tuple(sorted(e)) for t in triangles
                for e in combinations(t, 2)} == set(self.sides)
        self.axes = {}
        for x, ring in enumerate(stars):
            if len(ring) != 4:
                continue
            a = min(ring)
            b, d = sorted(set(graph[a]) & ring)
            c, = ring - {a, b, d}
            assert b in graph[c] and d in graph[c]
            exits = []
            for t in (a, b, c, d):
                u, = set(graph[t]) - ring
                exits.append((t, u))
            self.axes[x] = (len(self.moves), len(self.moves) + 1)
            for _ in range(2):
                groups = (tuple(exits[:2]), tuple(exits[2:]))
                self.moves.append(Move(ring, groups))
                exits = exits[1:] + exits[:1]
        for move in self.moves:
            assert all(len(g) == 2 for g in move.ports)
            assert set(sum(move.ports, ())) == {
                (t, u) for t in move.support for u in graph[t] if u not in move.support}
            assert len(set(sum(move.ports, ()))) == 4

    def cycle(self, word):
        """Trace the mixed links. Record the one unused neighbor, or -1 if absent."""
        assert 0 < word < 1 << len(self.stars) and word % 2 == 0
        neighbors = [[] for _ in self.graph]
        for (x, y), move in zip(self.sides, self.moves):
            if ((word >> x) ^ (word >> y)) & 1:
                a, b = move.support
                neighbors[a].append(b)
                neighbors[b].append(a)
        assert all(len(row) in (0, 2) for row in neighbors)
        absent = {a for a, row in enumerate(neighbors) if not row}
        start = next(a for a, row in enumerate(neighbors) if row)
        prev, v = -1, start
        reached = set()
        while v not in reached:
            reached.add(v)
            i, j = neighbors[v]
            prev, v = v, i if i != prev else j
        assert v == start and len(reached) + len(absent) == len(self.graph)
        unused = [-1] * len(self.graph)
        for a in reached:
            unused[a], = set(self.graph[a]) - set(neighbors[a])
        return absent, unused

    def deletions(self, words):
        # This step needs only positive witnesses. Completeness of the
        # resulting table is independently checked by negative.cc.
        holes = [{u: set() for u in row} for row in self.graph]
        assert tuple(sorted(set(words))) == words
        for word in words:
            missing, unused = self.cycle(word)
            h, = missing
            for a, b in enumerate(unused):
                if b != -1:
                    holes[a][b].add(h)
        return holes

    def combinations(self, f, data):
        assert data and len(data) % 5 == 0
        accepted = set()
        read = lru_cache(maxsize=None)(self.cycle)
        for i in range(0, len(data), 5):
            a, b = data[i:i+2]
            assert 0 <= a <= b < len(self.moves)
            selection = frozenset((a, b))
            assert selection not in accepted
            patch = [self.moves[j] for j in selection]
            inside = set().union(*(p.support for p in patch))
            assert len(inside) == sum(len(p.support) for p in patch) and f not in inside
            for w, link in zip(data[i+2:i+5], self.graph[f], strict=True):
                missing, unused = read(w)
                assert missing <= inside and unused[f] == link
                for move in patch:
                    for group in move.ports:
                        # A triangle that is missing uses no port.
                        assert sum(unused[t] not in (-1, u) for t, u in group) == 1
            accepted.add(selection)
        return accepted


def overfull(edges):
    """Find and check a set with more than 2r-3 induced sides.

    Withhold three slots at the ends of a specified side, then try to
    assign every edge to one of its endpoint slots by augmenting paths.
    Only a directly checked inequality can cause a positive return.
    """
    if len(edges) < 6:
        return False
    sites = set().union(*edges)
    if len(edges) > 2*len(sites) - 3:
        return True
    for a, b in edges:
        owner = {(a, 0): None, (a, 1): None, (b, 0): None}

        def assign(edge):
            for x in edge:
                if x in seen:
                    continue
                seen.add(x)
                for j in (0, 1):
                    slot = (x, j)
                    if slot not in owner or (owner[slot] is not None and assign(owner[slot])):
                        owner[slot] = edge
                        return True
            return False

        for edge in edges:
            seen = set()
            if not assign(edge):
                sites = seen | {a, b}
                assert len(sites) >= 2
                count = sum(u in sites and v in sites for u, v in edges)
                assert count > 2*len(sites) - 3
                return True
    return False
