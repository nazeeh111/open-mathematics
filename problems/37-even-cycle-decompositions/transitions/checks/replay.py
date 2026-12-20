#!/usr/bin/env python3
"""Independent numeric reconstruction. No import from the constructor."""
import json
from collections import Counter
from pathlib import Path


N = 376


def require(truth, what):
    if not truth:
        raise ValueError(what)


def graph():
    nb = [set() for _ in range(N)]

    def link(u, v):
        require(u != v and u not in nb[v], "loop or duplicate")
        nb[v].add(u)
        nb[u].add(v)

    # In the six-vertex graph the nonedges are the three opposite pairs.
    # Map each mark at its two ends by reducing their difference modulo six.
    ends = {1: (2, 4), 2: (3, 4), 4: (0, 1), 5: (2, 3)}
    for r in range(8):
        root = 48+r*41
        south = 48+((r+1)%8)*41
        # Ring edges along each surviving column and the six-vertex row paths.
        for c in range(6):
            link(6*r+c, (6*r+c+6) % 48)
            if c > 0:
                link(6*r+c, 6*r+c-1)
        link(6*r, root+7)
        link(6*r+5, root+2)
        link(root+8, south+4)
        z = root+30
        for a in range(6):
            for d in (2, 3, 4):
                link(root+5*a+d, root+5*a)
                link(root+5*a+d, root+5*a+1)
            for b in range(a+1, 6):
                if b-a == 3 or (a, b) == (0, 1):
                    continue
                for x, y in [(a, b), (b, a)]:
                    for i in ends[(y-x)%6]:
                        link(z, root+5*x+i)
                z += 1
        require(z == root+41, "leaf size")
    return nb


def structural(nb):
    for u in range(N):
        require(len(nb[u]) == 4, "degree")
        for v in nb[u]:
            require(u in nb[v] and nb[u].isdisjoint(nb[v]), "incidence or triangle")
    for deleted in range(N):
        # Connected with no cut vertex after each single deletion.
        order = {}
        low = {}

        def dfs(u, parent):
            order[u] = low[u] = len(order)
            children = 0
            for v in nb[u]:
                if v == parent or v == deleted:
                    continue
                if v in order:
                    low[u] = min(low[u], order[v])
                    continue
                children += 1
                dfs(v, u)
                low[u] = min(low[u], low[v])
                require(parent is None or low[v] < order[u], "cut vertex")
            require(parent is not None or children < 2, "root separates")

        dfs(int(deleted == 0), None)
        require(len(order) == N-1, "disconnected")
    for j in range(48, N, 41):
        shore = set(range(j, j+41))
        cut = sum(len(nb[x]-shore) for x in shore)
        require(cut == 4, "leaf boundary")
        seen, queue = {j}, [j]
        for x in queue:
            for y in nb[x] & shore - seen:
                queue.append(y)
                seen.add(y)
        require(seen == shore, "leaf not connected")


def replay(nb, cycles):
    left = {frozenset((u, v)) for u in range(N) for v in nb[u]}
    require(len(left) == 752, "edge count")
    for c in cycles:
        require(len(c) >= 4 and len(c)%2 == 0, "length")
        require(all(type(v) is int and v in range(N) for v in c), "label")
        require(len(set(c)) == len(c), "nonsimple")
        for k, v in enumerate(c):
            pair = frozenset((c[k-1], v))
            require(pair in left, "edge absent or already used")
            left.remove(pair)
    require(not left, "unused edge")


if __name__ == "__main__":
    graph_data = graph()
    structural(graph_data)
    words = json.loads(Path(__file__).with_name("cycles.json").read_text())
    replay(graph_data, words)
    print(N, "vertices, 752 edges, 376 articulation scans, eight disjoint four-cut shores")
    print(len(words), "cycles", dict(sorted(Counter(map(len, words)).items())))
    first = words[0]
    for bad in [words[1:], words+[first], [first+first]+words[1:],
                [first[:-1]]+words[1:], [[-1]+first[1:]]+words[1:]]:
        try:
            replay(graph_data, bad)
        except ValueError as error:
            print("rejected", str(error))
        else:
            raise AssertionError("negative control accepted")
