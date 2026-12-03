"""Generate digon-free loopless two-connected sphere maps up to reflection.

Each output line gives each vertex degree followed by its cyclic list of edge
labels. Start with every cycle (including a parallel pair) and insert a path
in a face between distinct corners, using new vertices internally. Every
two-connected graph has an open ear decomposition. Its given embedding puts
each successive ear inside one current face. An intermediate empty digon must
receive a new vertex in its interior: with only parallel edges inserted there,
a digon survives. Thus the number of digons is bounded by the vertices still
to be inserted. Euler's formula bounds the final edge count by 3*n-6.
"""
from collections import Counter, defaultdict
from itertools import combinations
import sys


def darts(rows):
    opposite = {}
    first = {}
    for v, row in enumerate(rows):
        for i, edge in enumerate(row):
            if edge in first:
                end = first.pop(edge)
                opposite[v, i] = end
                opposite[end] = (v, i)
            else:
                first[edge] = (v, i)
    assert not first
    return opposite


def canonical(rows):
    opposite = darts(rows)
    best = None
    minimum = min(map(len, rows))
    for v, row in enumerate(rows):
        if len(row) != minimum:
            continue
        for i in range(len(row)):
            for step in (1, -1):
                queue = [(v, i)]
                seen = {v}
                labels = {}
                code = []
                for u, first in queue:
                    result = []
                    for offset in range(len(rows[u])):
                        pos = (first + step*offset) % len(rows[u])
                        edge = rows[u][pos]
                        result.append(labels.setdefault(edge, len(labels)))
                        w, j = opposite[u, pos]
                        if w not in seen:
                            seen.add(w)
                            queue.append((w, j))
                    code.append(tuple(result))
                candidate = tuple(code)
                if best is None or candidate < best:
                    best = candidate
    return best


def faces(rows):
    opposite = darts(rows)
    remaining = set(opposite)
    while remaining:
        v, i = min(remaining)
        cycle = []
        while (v, i) in remaining:
            remaining.remove((v, i))
            cycle.append((v, i))
            v, i = opposite[v, i]
            i = (i+1) % len(rows[v])
        yield cycle


def generate(n):
    levels = defaultdict(set)
    for length in range(2, n+1):
        cycle = tuple(((i-1) % length, i) for i in range(length))
        levels[length].add(canonical(cycle))
    for edges in range(2, 3*n-5):
        for rows in sorted(levels.pop(edges, ())):
            boundary = list(faces(rows))
            assert len(rows)-edges+len(boundary) == 2
            empty = sum(len(f)==2 for f in boundary)
            if empty > n-len(rows):
                continue
            if len(rows) == n:
                yield rows
            for face in boundary:
                for (u,i), (v,j) in combinations(face, 2):
                    assert u != v
                    for new in range(min(n-len(rows), 3*n-7-edges)+1):
                        candidate = [list(r) for r in rows]
                        candidate[u].insert(i, edges)
                        candidate[v].insert(j, edges+new)
                        candidate.extend([[edges+k, edges+k+1] for k in range(new)])
                        # The ear runs in the face between its two indicated corners.
                        if sum(len(f)==2 for f in faces(candidate)) <= n-len(candidate):
                            levels[edges+new+1].add(canonical(candidate))


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv)>1 else 6
    counts = Counter()
    for rotation in generate(n):
        counts[sum(map(len,rotation))//2] += 1
        print(*(x for row in rotation for x in (len(row), *row)))
    print('counts by edge number', dict(sorted(counts.items())), file=sys.stderr)
