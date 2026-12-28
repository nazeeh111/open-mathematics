"""Count all 21 changes to the explicit 24-site cone.

The matching census is checked by coloring the original sites. A third test
counts paths directly on the face-adjacency graph of each changed mesh.
Run python3 -B check-exchanges.py with Python 3.10 or newer.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Use Python without -O. The replay needs assertions.")


def matching_counts(sp):
    """Count spanning cycles after one omission by unused edges."""
    graph = list(map(set, sp["G"]))
    vertices = set(range(len(graph)))
    disk = vertices - sp["patch"]
    opening = sp["F"]
    turns = sorted(graph[opening])
    assert turns == [2, 8, 13] and graph[opening].isdisjoint(disk)

    def matchings(todo, mate):
        if not todo:
            yield mate
            return
        v = min(todo, key=lambda i: (len(graph[i] & todo), i))
        for w in graph[v] & todo:
            mate[v], mate[w] = w, v
            yield from matchings(todo - {v, w}, mate)
            del mate[v], mate[w]

    counts = Counter()
    for omitted in sorted(disk):
        # The three remaining neighbors of the missing vertex have degree
        # two. All their edges in the punctured graph must be used.
        todo = vertices - {omitted} - graph[omitted]
        for mate in matchings(todo, {}):
            cycle = {opening}
            u = opening
            v = min(graph[u] - {mate[u]})
            while v != opening:
                assert v not in cycle
                cycle.add(v)
                w, = graph[v] - {u, omitted, mate.get(v)}
                u, v = v, w
            if cycle == vertices - {omitted}:
                counts[omitted, mate[opening]] += 1
    result = {(v, w): tuple(counts[v, j]+counts[w, j] for j in turns)
              for v, w in combinations(sorted(disk), 2) if w in graph[v]}
    assert len(result) == len(sp["diags"]) == 21
    assert {tuple(sorted(sp["T"][v] & sp["T"][w])) for v, w in result} == sp["diags"]
    assert [e for e in result if not all(result[e])] == [
        (20, 21), (20, 26), (25, 31), (25, 32), (26, 32)]
    assert result[40, 41] == (34, 32, 30) and result[42, 43] == (40, 40, 40)
    return result, counts


def coloring_counts(sp):
    """Color the opening and enforce mixing at every subsequent insertion."""
    triangles = sp["T"]
    sites = sp["V"]
    rim = triangles[sp["F"]]
    adjacent = {v: set() for v in sites}
    for a, b in sp["E"]:
        adjacent[a].add(b)
        adjacent[b].add(a)
    counts = Counter()
    stats = Counter()

    def connected(group):
        start = next(iter(group))
        reached = {start}
        queue = [start]
        for v in queue:
            new = (adjacent[v] & group) - reached
            reached.update(new)
            queue.extend(new)
        return reached == group

    def visit(k, blue):
        if k < len(sp["insertions"]):
            _, x, a, b, _ = sp["insertions"][k]
            if a in blue or b in blue:
                visit(k+1, blue)
            if a not in blue or b not in blue:
                visit(k+1, blue | {x})
            return
        stats["mixed"] += 1
        if not connected(blue) or not connected(sites - blue):
            return
        stats["connected"] += 1
        omitted = [i for i, face in enumerate(triangles)
                   if face <= blue or face.isdisjoint(blue)]
        assert omitted and sp["patch"].isdisjoint(omitted)
        if len(omitted) == 1:
            counts[omitted[0], turn] += 1
            stats["one"] += 1

    for turn, expected in [(2, (18496, 3101, 310)), (8, (30600, 4716, 308)),
                           (13, (18900, 2370, 210))]:
        stats.clear()
        singleton = rim - triangles[turn]
        assert len(singleton) == 1
        visit(0, singleton)
        assert tuple(stats[x] for x in ("mixed", "connected", "one")) == expected
        print("Unused neighbor", turn, dict(stats))
    return counts


def direct_counts(sp, v, w):
    """Build this one mesh geometrically. Count paths without using its origin."""
    apex = sp["N"]
    triangles = sp["T"]
    rim_index = sp["F"]
    cells = [t | {apex} for i, t in enumerate(triangles) if i not in (v, w, rim_index)]
    a, b = triangles[v] & triangles[w]
    c, = triangles[v] - {a, b}
    d, = triangles[w] - {a, b}
    cells.extend(map(frozenset, ((apex, a, c, d), (a, b, c, d), (apex, b, c, d))))
    assert len(set(cells)) == 44
    sp["validate_mesh"](frozenset(cells))

    owners = {}
    for i in sp["G"][rim_index]:
        port = (triangles[i] & triangles[rim_index]) | {apex}
        owners[i], = [j for j, t in enumerate(cells) if port <= t]
    graph = [sum(1 << j for j, t in enumerate(cells) if len(t & u) == 3) for u in cells]
    full = (1 << len(cells)) - 1

    def paths(start, end):
        @cache
        def walk(current, left):
            if not left:
                return int(bool(graph[current] & (1 << end)))
            choices = graph[current] & left
            if not choices or not graph[end] & left:
                return 0
            # Each internal cell still to be visited needs two incidences.
            alive = left | (1 << current) | (1 << end)
            for i in sp["binary"](left):
                if (graph[i] & alive).bit_count() < 2:
                    return 0
            return sum(walk(i, left ^ (1 << i)) for i in sp["binary"](choices))

        answer = walk(start, full ^ (1 << start) ^ (1 << end))
        walk.cache_clear()
        return answer

    return tuple(paths(*(owners[i] for i in sorted(owners) if i != j)) for j in sorted(owners))


if __name__ == "__main__":
    data = run_path(str(Path(__file__).with_name("spanning.py")))
    pairs, counts = matching_counts(data)
    assert coloring_counts(data) == counts
    for (v, w), answer in pairs.items():
        assert direct_counts(data, v, w) == answer
    print("All 21 single-exchange meshes, 63 path counts and omission tallies agree.")
    print("All three contact pairs work in", sum(all(x) for x in pairs.values()), "meshes.")
