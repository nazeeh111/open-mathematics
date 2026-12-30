"""Independently replay strip incidences, including the two failed transfers.

Python 3.10+, standard library. Run next to catalogue.txt and strips.txt.
Search directly for conflicting charges and reconstruct one expanded mesh
of vertex labels per selection. The all-length proof is in the paper.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, pairwise
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def rows(name):
    with Path(__file__).with_name(name).open(encoding="ascii") as stream:
        for line in stream:
            yield list(map(int, line.split()))


class Surface:
    def __init__(self, n, rotation):
        assert len(rotation) == 3*n
        self.g = g = [rotation[i:i+3] for i in range(0, 3*n, 3)]
        dart = {}
        count = 0
        for u, row in enumerate(g):
            assert len(set(row)) == 3 and u not in row
            assert all(0 <= v < n and u in g[v] for v in row)
            for v in row:
                if (u, v) in dart:
                    continue
                a, b = u, v
                while (a, b) not in dart:
                    dart[a, b] = count
                    a, b = b, g[b][(g[b].index(a)+1) % 3]
                assert (a, b) == (u, v)
                count += 1
        assert 2*count == n+4
        self.nsites = count
        self.tri = t = [frozenset(dart[i, j] for j in row) for i, row in enumerate(g)]
        assert all(len(q) == 3 for q in t) and len(set(t)) == n
        assert all((len(t[i] & t[j]) == 2) == (j in g[i])
                   for i, j in combinations(range(n), 2))
        self.edges = [(i, j) for i, row in enumerate(g) for j in row if i < j]
        assert len({self.side(e) for e in self.edges}) == 3*n//2

    def side(self, e):
        return self.tri[e[0]] & self.tri[e[1]]

    def cycle(self, color, f, skip):
        """Walk the mixed links and verify the specified turn at f."""
        assert 0 < color < 1 << self.nsites and color % 2 == 0
        used = [set() for _ in self.g]
        for i, j in self.edges:
            x, y = self.side((i, j))
            if ((color >> x) ^ (color >> y)) & 1:
                used[i].add(j)
                used[j].add(i)
        assert used[f] == set(self.g[f]) - {skip}
        holes = {i for i, row in enumerate(used) if not row}
        assert all(holes.isdisjoint(self.g[i]) for i in holes)
        walk(used, f, len(self.g)-len(holes))
        return used, holes

    def guards(self, selected, used, holes):
        """Identify the two kinds of reversal risk at fully visited supports."""
        assert holes and holes <= set().union(*selected)
        defects = set()
        for edge in selected:
            ends = self.side(edge)
            exits = [self.side((u, w)) for u in edge for w in used[u] if w not in edge]
            assert len(exits) == 2 and all(sum(x in z for z in exits) == 1 for x in ends)
            if holes.intersection(edge):
                assert len(holes.intersection(edge)) == 1
                continue
            for u, v in (edge, edge[::-1]):
                assert v in used[u]
                if holes.intersection(self.g[u]):
                    defects.add("adjacent")
                w, = used[u] - {v}
                if w != self.f:
                    z, = used[w] - {u}
                    t = self.tri
                    if t[v] & t[u] & t[w] & t[z]:
                        defects.add("return")
        return defects


def walk(graph, start, target):
    seen = set()
    prev, cur = None, start
    while cur not in seen:
        seen.add(cur)
        a, b = graph[cur]
        prev, cur = cur, (a if a != prev else b)
    assert cur == start and len(seen) == target


def matching(s, selected, seed):
    """Exercise both expanded and unexpanded supports at reproducible lengths."""
    matched = {s.f}
    lengths = {}
    preferred = [e for i, e in enumerate(selected) if seed >> i & 1]
    incident = set().union(*selected)
    others = [e for e in s.edges if e not in selected]
    cut = seed % len(others)
    order = preferred + sorted(others[cut:]+others[:cut], key=incident.isdisjoint)
    for i, edge in enumerate(order):
        if matched.isdisjoint(edge):
            lengths[edge] = 3 + 2*((i+seed) % 4)
            matched.update(edge)
    return lengths


def snake(u, v, columns):
    for j in columns:
        yield u, j
        yield v, j
        u, v = v, u


class Lift:
    def __init__(self, s, selected, lengths, seed):
        self.s, self.selected, self.lengths = s, selected, lengths
        # A triangle is indexed by its old row and its new column from zero.
        self.tri = t = {(i, 0): q for i, q in enumerate(s.tri)}
        fresh = s.nsites
        previous = {s.f}
        for (u, v), k in lengths.items():
            assert previous.isdisjoint((u, v)) and k >= 3 and k % 2
            previous.update((u, v))
            a, b = sorted(s.side((u, v)))
            points = [a] + list(range(fresh, fresh+k-1)) + [b]
            fresh += k-1
            for r in (u, v):
                tip, = t.pop((r, 0)) - {a, b}
                for j in range(k):
                    t[r, j] = frozenset((tip, points[j], points[j+1]))
        assert len(t) == len(set(t.values())) == 2*fresh-4
        self.hits = defaultdict(set)
        for i, q in t.items():
            for e in combinations(q, 2):
                self.hits[frozenset(e)].add(i)
        assert all(len(pair) == 2 for pair in self.hits.values())

        # Store the actual vertex labels of the new cells. The apex is -1.
        # Each selected support changes one column or two adjacent columns.
        self.block, self.slice, self.chains = {}, {}, []
        for h, edge in enumerate(selected):
            u, v = edge
            width = 1
            if edge in lengths:
                k = lengths[edge]
                width = 2 if (seed+h) % 3 == 2 else 1
                j = (seed//3+h) % (k-width+1)
                self.slice[edge] = j, width
                block = {(r, i) for r in edge for i in range(j, j+width)}
                left = t[u, j] & t[v, j]
                if width == 2:
                    right = t[u, j+1] & t[v, j+1]
                    x, = left & right
                    a, = left - {x}
                    b, = right - {x}
                else:
                    a, b = left
            else:
                a, b = s.side(edge)
                block = self.hits[s.side(edge)]
            assert len(block) == 2*width and {r for r, _ in block} == set(edge)
            for key in block:
                assert key not in self.block
                self.block[key] = h
            sites = set().union(*(t[i] for i in block))
            if width == 2:
                c, d = sites - {a, b, x}
                chain = [{-1, a, c, d}, {x, a, c, d}, {x, b, c, d}, {-1, b, c, d}]
            else:
                c, d = sites - {a, b}
                chain = [{-1, a, c, d}, {-1, b, c, d}]
                if (seed+h) % 3 != 1:
                    chain.insert(1, {a, b, c, d})
            self.chains.append(list(map(frozenset, chain)))

    def links(self, used, holes):
        """Yield selected adjacencies, still indexed by the input triangles."""
        for u, row in enumerate(used):
            for v in row:
                if u < v and (u, v) not in self.lengths:
                    yield self.hits[self.s.side((u, v))]
        for (u, v), k in self.lengths.items():
            x, y = sorted(self.s.side((u, v)))
            if (u, v) in self.slice:
                # Enter the changed block independently from each end.
                j, width = self.slice[u, v]
                arms = [(x, range(j), j), (y, range(k-1, j+width-1, -1), j+width-1)]
                for z, columns, stop in arms:
                    r, = [i for i in (u, v) if any(w not in (u, v) and z in self.s.tri[w]
                                                   for w in used[i])]
                    path = list(snake(r, u+v-r, columns))
                    if path:
                        yield from pairwise(path)
                        yield path[-1], (path[-1][0], stop)
            elif u in holes or v in holes:
                h, r = (u, v) if u in holes else (v, u)
                edge, = [e for e in self.selected if h in e]
                z, = self.s.side(edge) & {x, y}
                first, step = (0, 1) if z == x else (k-1, -1)
                columns = range(first+step, first+k*step, step)
                yield from pairwise([(r, first), *snake(r, h, columns)])
            elif v not in used[u]:
                for r in (u, v):
                    yield from pairwise((r, j) for j in range(k))
            else:
                b, = used[u] - {v}
                c, = used[v] - {u}
                first = x in self.s.tri[b]
                columns = list(range(k)) if first else list(reversed(range(k)))
                if first == (x in self.s.tri[c]):
                    yield from pairwise([(u, j) for j in columns] +
                                        [(v, j) for j in reversed(columns)])
                else:
                    yield from pairwise(snake(u, v, columns))

    def check(self, used, holes):
        t = self.tri
        graph = {q | {-1}: set() for i, q in t.items() if i not in self.block}

        def owner(i, face):
            if i not in self.block:
                return t[i] | {-1}
            cell, = [q for q in self.chains[self.block[i]] if face <= q]
            return cell

        def join(a, b):
            assert len(a & b) == 3 and b not in graph[a]
            graph[a].add(b)
            graph[b].add(a)

        for chain in self.chains:
            for q in chain:
                assert len(q) == 4 and q not in graph
                graph[q] = set()
            for a, b in pairwise(chain):
                join(a, b)
        for i, j in self.links(used, holes):
            if i in self.block and self.block[i] == self.block.get(j):
                continue
            face = (t[i] & t[j]) | {-1}
            assert len(face) == 3
            join(owner(i, face), owner(j, face))
        # Keep F as a formal node, then delete its visit.
        f = self.s.f
        root = t[f, 0] | {-1}
        marks = {(q & root) - {-1} for q in graph[root]}
        assert marks == {self.s.side((f, i)) for i in used[f]}
        walk(graph, root, len(graph))
        return len(graph)-1


def reject_charges(s, f, choices):
    """Direct search. Try to charge at least one end in every selection."""
    # A bit stands for a directed side (x,y), charged at x. Each selection
    # supplies a clause saying that one of its directed sides is charged.
    rim, faces = s.tri[f], set(s.tri)
    clauses = set()
    arcs = {}
    for choice in sorted(choices):
        mask = 0
        for i in choice:
            x, y = s.side(s.edges[i])
            for u, v in ((x, y), (y, x)):
                if u not in rim:
                    assert sum(u in t for t in faces) >= 5
                    mask |= 1 << arcs.setdefault((u, v), len(arcs))
        clauses.add(mask)

    # Only one direction per side. Two charges at one site must be
    # consecutive there. Even these necessary conditions are inconsistent.
    forbidden = [0]*len(arcs)
    for ((x, y), i), ((u, v), j) in combinations(arcs.items(), 2):
        if (x, y) == (v, u) or (x == u and frozenset((x, y, v)) not in faces):
            forbidden[i] |= 1 << j
            forbidden[j] |= 1 << i

    @lru_cache(None)
    def reject(todo):
        if not todo:
            return False
        pivot = min(todo, key=lambda w: (w.bit_count(), w))
        while pivot:
            bit = pivot & -pivot
            pivot ^= bit
            banned = forbidden[bit.bit_length()-1]
            remaining = frozenset(w & ~banned for w in todo if not w & bit)
            if not reject(remaining):
                return False
        # An empty clause has no branches, hence is immediately impossible.
        return True

    assert reject(frozenset(clauses))
    reject.cache_clear()


def examples(s):
    """Reproduce both failed transfers in the diagram."""
    s.f = 20
    assert s.edges[:2] == [(0, 1), (0, 2)] and s.edges[13] == (6, 12)
    rows = [
        (0, 3941944, "return", 7, [(7, 0), (2, 2), (2, 1), (2, 0),
                                   (6, 0), (6, 1), (6, 2), (12, 0), (17, 0)]),
        (1, 4874838, "adjacent", 4, [(5, 0), (6, 0), (6, 1), (2, 1),
                                      (2, 2), (6, 2), (12, 0), (18, 0)])]
    for i, word, defect, end, path in rows:
        selected = [s.edges[i], s.edges[13]]
        used, holes = s.cycle(word, s.f, 13)
        assert s.guards(selected, used, holes) == {defect}
        expansion = Lift(s, selected, {(2, 6): 3}, 0)
        links = {frozenset(pair) for pair in expansion.links(used, holes)}
        assert all(frozenset(pair) in links for pair in pairwise(path))
        shaded = {(6, 2), (12, 0)}
        exits = [expansion.tri[u] & expansion.tri[v] for u, v in links
                 if (u in shaded) != (v in shaded)]
        assert len(exits) == 2 and all(e & {4, 7} == {end} for e in exits)
        print("Word", word, "has two exits at site", end)


def main():
    surfaces = {}
    for g, n, *data in rows("catalogue.txt"):
        assert (g, n) not in surfaces
        surfaces[g, n] = Surface(n, data)
    assert len(surfaces) == 207
    examples(surfaces[427, 44])
    openings = set()
    tests = Counter()
    for g, n, f, *data in rows("strips.txt"):
        assert (g, n, f) not in openings and data and len(data) % 5 == 0
        openings.add((g, n, f))
        s = surfaces[g, n]
        assert 0 <= f < n
        s.f = f
        seen = set()
        for i in range(0, len(data), 5):
            a, b, *words = data[i:i+5]
            assert 0 <= a <= b < len(s.edges) and (a, b) not in seen
            seen.add((a, b))
            selected = [s.edges[j] for j in sorted({a, b})]
            nodes = set().union(*selected)
            assert f not in nodes and len(nodes) == 2*len(selected)
            seed = tests["selections"]
            expansion = Lift(s, selected, matching(s, selected, seed), seed)
            tests["selections"] += 1
            for word, skip in zip(words, s.g[f], strict=True):
                used, holes = s.cycle(word, f, skip)
                assert not s.guards(selected, used, holes)
                tests["turns"] += 1
                tests["fully visited supports"] += len(selected)-len(holes)
                tests["tetrahedron visits"] += expansion.check(used, holes)
        reject_charges(s, f, seen)
    assert len(openings) == 84 and tests["selections"] == 2375
    assert tests["turns"] == 7125 and tests["fully visited supports"] == 3231
    assert tests["tetrahedron visits"] == 1916226
    print(len(openings), "inconsistent charge systems", dict(tests))


if __name__ == "__main__":
    main()
