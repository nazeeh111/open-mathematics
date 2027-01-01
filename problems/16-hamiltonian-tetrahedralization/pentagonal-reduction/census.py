"""Exercise the opening reduction on 4-connected planar triangulations.

Usage: python3 -B census.py path/to/plantri [largest-order]
No census is required in the proof. An individual map is represented by
sets of neighbors. All cycle cuts use the current edges.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
from subprocess import check_output
import sys


def without(graph, drop):
    return {v: ns - drop for v, ns in graph.items() if v not in drop}


def cycles(graph):
    for a, c in combinations(sorted(graph), 2):
        if a in graph[c]:
            continue
        for b, d in combinations(sorted(graph[a] & graph[c]), 2):
            if b not in graph[d] and a < b:
                yield a, b, c, d


def grow(graph, q, c):
    reach = {q}
    todo = [q]
    for v in todo:
        for x in graph[v] - reach - set(c):
            todo.append(x)
            reach.add(x)
    return reach | set(c)


def pentagon(graph, rim, virtual, newest, mandatory):
    r = set(rim)
    assert len(rim) == len(r) == 5
    assert all(len(graph[u] & r) == 2 for u in rim)
    assert all(len(graph[u]) == (4 if u in virtual else max(5, len(graph[u])))
               for u in graph.keys() - r)
    width = [len(graph[u] - r) for u in rim]
    if newest is not None:
        assert width[rim.index(newest)] >= (1 if newest in virtual else 2)
    if 1 not in width:
        assert not r & virtual
        cap = '@'
        g = {k: v | ({cap} if k in r else set()) for k, v in graph.items()}
        g[cap] = r
        assert all(len(g[u] & g[v]) == 2 for u in g for v in g[u])
        assert all(any(g[x] == set(c) for x in virtual) for c in cycles(g))
        assert all((len(v) == 4) == (u in virtual) for u, v in g.items())
        return 'virtual' if virtual else 'five-connected'
    i = rim.index(newest) if newest in virtual else width.index(1)
    v = rim[i]
    y, = graph[v] - r
    if len(graph[y] & r) > 3:
        if len(graph[y] & r) == 5:
            assert len(graph) == 6 and (newest is None or newest in virtual)
            key = 'wheel'
        else:
            assert len(graph) == 7
            z, = graph.keys() - r - {y}
            assert z in virtual and z in graph[y] and y not in virtual
            assert sorted(width) == [1, 1, 1, 2, 2]
            key = 'two squares' if newest in virtual else 'one square'
        assert newest is not None or not mandatory
        return key
    assert len(graph[y] & r) == 3
    if y in virtual:
        totals['virtual exposures'] += 1
    totals['two-sector steps'] += 1
    return pentagon(without(graph, {v}), rim[:i] + (y,) + rim[i+1:],
                    virtual - {v}, y, mandatory)


def split(graph, rim, ab=None):
    q = '#'
    g = {k: v | ({q} if k in rim else set()) for k, v in graph.items()}
    g[q] = set(rim)
    faces = []
    while True:
        for c in cycles(g):
            if q in c or (ab and ab <= set(c)):
                continue
            keep = grow(g, q, c)
            if len(keep) < len(g):
                faces = [f for f in faces if f <= keep] + [set(c)]
                g = without(g, g.keys() - keep)
                break
        else:
            break
    virtual = {chr(0x100 + i) for i in range(len(faces))}
    for x, f in zip(sorted(virtual), faces):
        g[x] = f
        for v in f:
            g[v].add(x)
    assert g[q] == set(rim)
    assert all(len(g[u] & g[v]) == 2 for u in g for v in g[u])
    for c in cycles(g):
        if q not in c and not (ab and ab <= set(c)):
            assert set(c) in faces
    g = without(g, {q})
    if not ab:
        return pentagon(g, rim, virtual, None, False)
    a, b = sorted(ab)
    x, = g[a] & g[b]
    assert x not in virtual
    g[a].remove(b)
    g[b].remove(a)
    i = rim.index(a)
    j = rim.index(b)
    pos = j if (i+1) % 4 == j else i
    return pentagon(g, rim[:pos] + (x,) + rim[pos:], virtual, x, True)


def check(graph, rim):
    if len(rim) == 5:
        totals['five ' + split(graph, rim)] += 1
        return
    while True:
        r = set(rim)
        low = [u for u in rim if len(graph[u] - r) == 1]
        if not low:
            break
        v = low[0]
        y, = graph[v] - r
        if len(graph[y] & r) == 4:
            assert len(graph) == 5
            totals['four wheel'] += 1
            return
        graph = without(graph, {v})
        rim = tuple(y if u == v else u for u in rim)
    for v, w in zip(rim, rim[1:] + rim[:1]):
        totals['four ' + split(graph, rim, {v, w})] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    program = Path(sys.argv[1]).resolve()
    totals = Counter()
    for n in range(6, 1 + (int(sys.argv[2]) if len(sys.argv) > 2 else 12)):
        maps = check_output([str(program), '-c4a', str(n)]).decode().splitlines()
        for line in maps:
            _, raw = line.split()
            row = raw.split(',')
            graph = {chr(97+i): set(s) for i, s in enumerate(row)}
            for h, neigh in graph.items():
                if len(neigh) in (4, 5):
                    check(without(graph, {h}), tuple(row[ord(h)-97]))
            totals['spheres'] += 1
        print(n, len(maps), dict(totals), flush=True)
