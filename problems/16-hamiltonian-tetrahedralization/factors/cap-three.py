"""Generate all necessary capped-rank-three mesh templates as boundary triangles and strips."""

from itertools import combinations
from collections import defaultdict, Counter


def ring(m):
    cells = [frozenset((0, 1, 2 + j, 2 + (j + 1) % m)) for j in range(m)]
    joins = [(j, (j + 1) % m, cells[j] & cells[(j + 1) % m]) for j in range(m)]
    return cells, joins


def edges(cells, joins):
    # Distinguish equal-labeled edges whose tetrahedral sectors are disconnected.
    incident = defaultdict(set)
    for j, t in enumerate(cells):
        for e in combinations(t, 2):
            incident[frozenset(e)].add(j)
    for e, owners in incident.items():
        graph = {j: [] for j in owners}
        for i, j, f in joins:
            if e <= f:
                graph[i].append((j, f))
                graph[j].append((i, f))
        remaining = set(owners)
        while remaining:
            start = remaining.pop()
            component = {start}
            q = [start]
            while q:
                for v, f in graph[q.pop()]:
                    if v in remaining:
                        remaining.remove(v)
                        component.add(v)
                        q.append(v)
            ends = []
            for v in component:
                paired = {f for i, f in graph[v]}
                for x in cells[v] - e:
                    f = e | {x}
                    if f not in paired:
                        ends.append((v, x))
            if len(ends) == 2:
                yield e, ends


def attach(cells, joins, e, ends, k):
    (a, x), (b, y) = ends
    if not k:
        label = lambda v: x if v == y else v
        return (
            [frozenset(map(label, c)) for c in cells],
            [(i, j, frozenset(map(label, f))) for i, j, f in joins] + [(a, b, e | {x})],
        )
    first = max(set.union(*(set(c) for c in cells))) + 1
    rim = [x, *range(first, first + k - 1), y]
    cells = cells + [e | {u, v} for u, v in zip(rim, rim[1:])]
    run = [a, *range(len(cells) - k, len(cells)), b]
    return cells, joins + [(u, v, e | {w}) for u, v, w in zip(run, run[1:], rim)]


def extract(cells, joins):
    if len(cells) != len(set(cells)) or any(len(c) != 4 for c in cells):
        return
    inde = defaultdict(list)
    for i, c in enumerate(cells):
        for f in combinations(c, 3):
            inde[frozenset(f)].append(i)
    if any(len(row) > 2 for row in inde.values()):
        return
    reconstructed = {
        (min(i, j), max(i, j), f)
        for f, row in inde.items()
        if len(row) == 2
        for i, j in [row]
    }
    if reconstructed != {(min(i, j), max(i, j), f) for i, j, f in joins}:
        return
    if len(set.union(*(set(c) for c in cells))) != len(cells):
        return
    dual = [[] for c in cells]
    for i, j, f in reconstructed:
        dual[i].append(j)
        dual[j].append(i)
    boundary = [f for f, row in inde.items() if len(row) == 1]
    edgecounts = Counter(e for f in boundary for e in combinations(sorted(f), 2))
    if set(edgecounts.values()) != {2}:
        return
    unknown = {j for j, row in enumerate(dual) if len(row) == 2}
    strips = []
    while unknown:
        a = unknown.pop()
        run = [a]
        q = [a]
        while q:
            for v in dual[q.pop()]:
                if v in unknown:
                    unknown.remove(v)
                    run.append(v)
                    q.append(v)
        if len(run) > 2:
            return
        if len(run) == 2:
            c, d = (cells[i] for i in run)
            f = c & d
            private = [v for v in f if sum(v in t for t in cells) == 2]
            if len(private) != 1:
                return
            (center,) = private
            poles = sorted(f - {center})
            ends = sorted(c ^ d)
            strips.append((center, *poles, *ends))
    return list(map(sorted, boundary)), sorted(strips)


def gen():
    out = []
    for m in range(3, 13):
        c, j = ring(m)
        for e, en in edges(c, j):
            if e not in (frozenset((0, 2)), frozenset((2, 3))):
                continue
            for k2 in range(1, 13 - m):
                c2, j2 = attach(c, j, e, en, k2)
                if any(len(t) != 4 for t in c2):
                    continue
                for f, fn in edges(c2, j2):
                    for k3 in range(min(2, 12 - len(c2)) + 1):
                        shape = extract(*attach(c2, j2, f, fn, k3))
                        if shape:
                            out.append(shape)
    return out


if __name__ == "__main__":
    for faces, strips in gen():
        print(len(faces), len(strips), *(v for row in (*faces, *strips) for v in row))
