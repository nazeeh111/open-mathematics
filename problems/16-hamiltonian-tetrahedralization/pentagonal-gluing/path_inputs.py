"""Check the incidence records used by Recenter.lean on a plantri census.

Run python3 -B path_inputs.py path/to/plantri with plantri 5.8.
No Python packages are needed. The Lean proof does not use this census.
"""

from collections import Counter
from pathlib import Path
from subprocess import DEVNULL, check_output
import sys


def edges(graph, sites):
    for a in sites:
        for b in graph[a] & sites:
            if a < b:
                yield a, b


def acyclic(graph, sites):
    roots = {x: x for x in sites}

    def find(x):
        while x != roots[x]:
            x = roots[x]
        return x

    for x, y in edges(graph, sites):
        a, b = find(x), find(y)
        if a == b:
            return False
        roots[a] = b
    return True


def far(graph, v):
    reached = {v} | graph[v]
    return set(graph) - reached - set().union(*(graph[x] for x in graph[v]))


def cyclic_order(cycle):
    order = [min(cycle)]
    previous, current = order[0], min(cycle[order[0]])
    while current != order[0]:
        assert current not in order
        order.append(current)
        nxt, = cycle[current] - {previous}
        previous, current = current, nxt
    assert set(order) == set(cycle)
    return order


def check(graph, p, counts):
    green = graph[p]
    blue = far(graph, p)
    if len(green) != 5 or not acyclic(graph, blue):
        return
    red = set(graph) - green - blue - {p}
    cycle = {x: {y for y in graph[x] & red if graph[x] & graph[y] & green}
             for x in red}
    assert all(len(adj) == 2 for adj in cycle.values())
    polygon = cyclic_order(cycle)
    marks = {x for x in polygon if len(graph[x] & green) == 2}
    assert len(marks) == 5
    tree = {(x,): set() for x in blue}
    cut = {}

    def node(a, b, c):
        key = tuple(sorted((a, b, c))) if c in red else (c,)
        tree.setdefault(key, set())
        return key

    def link(u, v, a, b):
        assert u != v and v not in tree[u]
        tree[u].add(v)
        tree[v].add(u)
        cut[u, v] = cut[v, u] = {a, b}

    owners = {}
    for a, b in edges(graph, red):
        opposite = graph[a] & graph[b]
        assert len(opposite) == 2
        if b in cycle[a]:
            g, = opposite & green
            x, = opposite - {g}
            owners[a, b] = owners[b, a] = node(a, b, x), g
        else:
            u, v = [node(a, b, x) for x in opposite]
            link(u, v, a, b)
    for x, y in edges(graph, blue):
        a, b = graph[x] & graph[y]
        assert {a, b} <= red
        link((x,), (y,), a, b)

    def incident(i):
        prev = polygon[i - 1]
        curr = polygon[i]
        nxt = polygon[(i + 1) % len(polygon)]
        a, b = owners[prev, curr][0], owners[curr, nxt][0]
        return a if a == b else None

    if len(tree) == 1:
        path = list(tree)
        a, b = 0, 1
    else:
        leaves = sorted(t for t in tree if len(tree[t]) == 1)
        assert len(leaves) == 2 and all(len(t) == 1 for t in leaves)
        path = [leaves[0]]
        while path[-1] != leaves[1]:
            w, = tree[path[-1]] - set(path)
            path.append(w)
        start, = [i for i in range(len(polygon))
                  if incident(i) == path[0] and incident(i - 1) != path[0]]
        polygon = polygon[start:] + polygon[:start]
        runs = [[i for i in range(len(polygon)) if incident(i) == leaf] for leaf in leaves]
        for group in runs:
            assert len(group) >= 2 and group == list(range(group[0], group[-1] + 1))
            assert all(polygon[i] in marks for i in group)
        a, b, c = runs[0][-1], runs[1][0], runs[1][-1]
        assert 0 < a < b < c < len(polygon)
        if marks.intersection(polygon[a + 1:b]):
            a, b = c, len(polygon)
            counts["wrap"] += 1
        else:
            counts["forward"] += 1
    assert set(path) == set(tree)
    d = len(path) - 1
    assert sum(map(len, tree.values())) == 2 * d
    counts[d] += 1
    point = polygon + [polygon[0]]
    owner, color = [], []
    for i, (r, s) in enumerate(zip(polygon, point[1:])):
        t, g = owners[r, s]
        owner.append(path.index(t))
        color.append(g)
        assert g in green and {r, s} <= graph[g]
        if len(t) == 1:
            assert {r, s} <= graph[t[0]]
        if i and color[i-1] != g:
            assert r in marks
    for u, v in zip(path, path[1:]):
        for t in (u, v):
            if len(t) == 1:
                assert cut[u, v] <= graph[t[0]]
    for i in range(1, len(polygon)):
        start, end = sorted((owner[i - 1], owner[i]))
        for e in range(start, end):
            assert point[i] in cut[path[e], path[e + 1]]
    assert not marks.intersection(point[a + 1:b])
    assert {owner[a], owner[b - 1]} == {0, d}
    g = color[a]
    assert set(point[a:b + 1]) <= graph[g]
    for e in range(d):
        assert cut[path[e], path[e + 1]].intersection(point[a + 1:b])
    rest = far(graph, g)
    assert rest < red and point[a] not in rest
    rank = {x: i if i >= a else len(polygon) + i for i, x in enumerate(polygon)}
    assert all(abs(rank[u] - rank[v]) == 1 for u, v in edges(graph, rest))
    assert acyclic(graph, rest)


def main(exe):
    counts = Counter()
    tested = 0
    for n in range(12, 23):
        lines = check_output([str(exe), "-ac5m5", str(n)], stderr=DEVNULL, text=True)
        for line in lines.splitlines():
            size, data = line.split()
            graph = {chr(97 + i): set(adj) for i, adj in enumerate(data.split(","))}
            assert int(size) == len(graph) == n
            for p in graph:
                check(graph, p, counts)
            tested += 1
    lengths = sorted((k, v) for k, v in counts.items() if isinstance(k, int))
    assert tested == 930 and lengths == list(enumerate([12, 18, 30, 64, 141, 65, 2]))
    assert counts["forward"] + counts["wrap"] == 320
    print("Spheres", tested, "centers by path length", lengths)
    print("Nonsingleton choices", counts["forward"], "and", counts["wrap"])


if __name__ == "__main__":
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("Supply the plantri path and enable assertions.")
    main(Path(sys.argv[1]).resolve(strict=True))
