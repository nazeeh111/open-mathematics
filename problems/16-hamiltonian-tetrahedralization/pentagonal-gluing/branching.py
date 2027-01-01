"""Pentagonal replacement in a binary tree of octagonal annuli.

Run 'python3 -B branching.py' for a replay or append '--json' for the
coordinates, facets, paths of actual tetrahedra, and exchange records.
Only the standard library is required. Python assertions must be on.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, pairwise, product
import json
from pathlib import Path
import sys

P, B = 0, 1


def g(i):
    return 2 + i % 8


def r(i):
    return 10 + i % 8


def block():
    for i in range(8):
        yield P, g(i), g(i + 1)
        yield g(i), g(i + 1), r(i + 1)
        yield g(i), r(i), r(i + 1)
        yield B, r(i), r(i + 1)


def slot(i):
    return g(i - 1), r(i), r(i + 1), g(i + 1), P


OPEN = B, r(1), g(0), g(7), r(7)
OUT = slot(2), slot(5)
APEX = r(0)
LEAF = tuple(t for t in block() if APEX not in t)
FORK = tuple(t for t in LEAF if not {g(2), g(5)}.intersection(t))
assert len(LEAF) == 27 and len(FORK) == 17


def key(obj):
    return tuple(sorted(obj))


def sides(t):
    return combinations(key(t), 2)


def pairings(indices):
    """Nonempty noncrossing matchings using exactly these sides."""
    a = list(map(str, sorted(indices)))
    if len(a) == 2:
        yield "".join(a)
    if len(a) == 4:
        i, j, k, l = a
        yield i + j + k + l
        yield i + l + j + k


def pairs(word):
    return [word[i:i + 2] for i in range(0, len(word), 2)]


ALL = {w for n in (2, 4) for indices in combinations(range(5), n)
       for w in pairings(indices)}


def join(links, terminals, words, n):
    """Contract each child path to one node. Check coverage and reject cycles."""
    plug = {}
    needed = n
    for j, word in enumerate(words, 1):
        for pair in pairs(word):
            for i in pair:
                plug[j, int(i)] = j, pair
            needed += 1
    graph = defaultdict(list)
    # A directed step entering a child remembers its entry side.
    for left, right in links:
        u, v = plug.get(left, left), plug.get(right, right)
        graph[u].append((v, right))
        graph[v].append((u, left))

    used = set()
    out = {}
    for i in terminals:
        start = 0, i
        if start in used:
            continue
        path = []
        used.add(start)
        v, port = graph[start][0]
        while isinstance(v, int) or v[0] != 0:
            if isinstance(v, int):
                path.append(v)
            else:
                child, turn = v
                if turn[0] != str(port[1]):
                    turn = turn[::-1]
                path.append((child, turn))
            used.add(v)
            (v, port), = [t for t in graph[v] if t[0] not in used]
        used.add(v)
        out[str(i) + str(v[1])] = path
    if sum(map(len, out.values())) == needed:
        word = "".join(sorted(out))
        assert word in ALL
        return word, out
    return None


@cache
def charts(fork, gap=None):
    """List the exact local transitions by coloring sites with two colors."""
    faces = FORK if fork else LEAF
    boundaries = (OPEN, *OUT) if fork else (OPEN,)
    sites = sorted(set().union(*faces))
    bit = {v: 1 << j for j, v in enumerate(sites)}
    adj = defaultdict(list)
    tests = []
    for i, t in enumerate(faces):
        tests.append((sum(bit[x] for x in t), i == gap))
        for e in sides(t):
            adj[e].append(i)
    for j, rim in enumerate(boundaries):
        for i, v in enumerate(rim):
            adj[key((v, rim[(i + 1) % 5]))].append((j, i))
    assert all(len(p) == 2 for p in adj.values())
    edges = [(bit[u], bit[v], a, b) for (u, v), (a, b) in adj.items()]
    count = len(faces) - int(gap is not None)
    charts_by_child = defaultdict(dict)
    for mask in range(0, 1 << len(sites), 2):
        if any(((mask & t) in (0, t)) != omit for t, omit in tests):
            continue
        links = [(a, b) for i, j, a, b in edges if bool(mask & i) != bool(mask & j)]
        marks = [set() for _ in boundaries]
        for edge in links:
            for label in edge:
                if isinstance(label, tuple):
                    j, k = label
                    marks[j].add(k)
        for words in product(*(pairings(a) for a in marks[1:])):
            route = join(links, sorted(marks[0]), words, count)
            if route is not None:
                name, path = route
                charts_by_child[words].setdefault(name, path)
    return dict(charts_by_child)


def images(table):
    """Every cyclic shift and reversal, keeping the convention for words."""
    turns = set()
    for i, d in product(range(5), (1, -1)):
        def move(x):
            return str((i + d * int(x)) % 5)

        turns.add(frozenset("".join(sorted("".join(sorted(map(move, pair)))
                                           for pair in pairs(w))) for w in table))
    return turns


def transfer(a, b):
    return {w for (x, y), row in charts(True).items()
            if x in a and y in b for w in row}


def check_trees():
    """All local types and all ways of orienting a child."""
    assert len(charts(True)) == 183
    assert sum(map(len, charts(True).values())) == 340
    leaf = set(charts(False)[()])
    assert leaf == set("01 12 23 34 04 0123 0134 0412 0423 1234".split())
    assert images(leaf) == {frozenset(leaf)}
    fork = transfer(leaf, leaf)
    assert ALL - fork == {"04", "13", "0124", "0234"}
    nonleaf = images(fork) | {frozenset(ALL)}
    assert len(nonleaf) == 6
    for a, b in product(nonleaf, nonleaf | images(leaf)):
        assert transfer(a, b) == transfer(b, a) == ALL
    return {0: leaf, 1: fork, 2: ALL}


def surface(height, gap=None):
    """Generate the complete binary tree and expand its local paths."""
    faces = []
    nodes = list(range(6))
    rims = []

    def expand(depth, rim):
        start = len(faces)
        rims.append(rim)
        labels = dict(zip(OPEN, rim))
        local = FORK if depth else LEAF
        for i in sorted(set().union(*local) - set(labels)):
            labels[i] = len(nodes)
            nodes.append(labels[i])
        faces.extend(tuple(labels[x] for x in t) for t in local)
        skip = gap - start if gap is not None and start <= gap < len(faces) else None
        assert skip is None or depth == 0
        children = []
        if depth:
            children = [expand(depth - 1, tuple(labels[x] for x in q)) for q in OUT]
        result = {}
        for words, table in charts(bool(depth), skip).items():
            if not all(word in sub for word, sub in zip(words, children)):
                continue
            for name, path in table.items():
                if name in result:
                    continue
                routes = {}
                for pair, chain in path.items():
                    order = []
                    for t in chain:
                        if isinstance(t, int):
                            order.append(start + t)
                        else:
                            j, turn = t
                            sub = children[j - 1][words[j - 1]]
                            if turn in sub:
                                order.extend(sub[turn])
                            else:
                                order.extend(reversed(sub[turn[::-1]]))
                    routes[pair] = order
                result[name] = routes
        return result

    requests = expand(height, tuple(nodes[1:]))
    faces.extend((0, i + 1, (i + 1) % 5 + 1) for i in range(5))
    assert [len(nodes), len(faces), len(rims)] == [
        22 * 2**height - 4, 44 * 2**height - 12, 2**(height + 1) - 1]
    return faces, rims, requests


def graph_check(faces, height):
    """Verify graph hypotheses using all short cycles, centers and distances."""
    adj = defaultdict(set)
    for t in faces:
        for i, j in sides(t):
            adj[i].add(j)
            adj[j].add(i)
    assert set(adj) == set(range(22 * 2**height - 4))
    assert min(map(len, adj.values())) == 5
    assert max(map(len, adj.values())) == 10
    # In the strict triangulated sphere every 3-cycle is facial and every
    # 4-cycle has a chord. Thus no separator of size at most four exists.
    for u, v in combinations(adj, 2):
        common = adj[u] & adj[v]
        if u in adj[v]:
            assert len(common) == 2
        else:
            assert all(a in adj[b] for a, b in combinations(common, 2))
    eccentricities = []
    for root in adj:
        q, d = [root], {root: 0}
        for u in q:
            for v in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    q.append(v)
        assert len(d) == len(adj)
        eccentricities.append(max(d.values()))
        if height == 2:
            # Two adjacent residual triangles have a four-cycle in their union.
            sides_far = Counter(e for t in faces if min(d[u] for u in t) >= 3
                                for e in sides(t))
            assert 2 in sides_far.values()
    assert min(eccentricities) == height + 2
    return min(eccentricities), max(eccentricities)


def plane(a, b, c):
    x, y, z = (u - v for u, v in zip(b, a))
    p, q, r = (u - v for u, v in zip(c, a))
    i, j, k = y*r - z*q, z*p - x*r, x*q - y*p
    return i, j, k, -i*a[0] - j*a[1] - k*a[2]


def geometry(points, faces):
    n = len(points)
    boundary = set(map(key, faces))
    assert len(boundary) == len(faces) == 2 * n - 4
    assert set().union(*faces) == set(range(n))
    assert all(len(t) == 3 and all(type(a) == int for a in t) for t in points)

    @cache
    def det(a, b, c, d):
        i, j, k, t = plane(points[a], points[b], points[c])
        x, y, z = points[d]
        return i*x + j*y + k*z + t

    volume = 0
    for t in faces:
        values = [det(*t, j) for j in range(n) if j not in t]
        assert min(values) > 0 or max(values) < 0
        volume += plane(*(points[i] for i in t))[3] * (1 if values[0] > 0 else -1)
    assert volume > 0
    # The strict supporting facets already attain the Euler upper bound.
    return det, volume


def cells_for(order, ends, contacts, faces, flip, det):
    cells = [key((0, *faces[k])) for k in order]
    if flip is not None and flip[0] in order:
        donor, skipped = flip
        a, b = key(set(faces[donor]) & set(faces[skipped]))
        c, = set(faces[donor]) - {a, b}
        d, = set(faces[skipped]) - {a, b}
        assert det(0, a, b, c) * det(0, a, b, d) < 0
        tests = det(c, d, 0, a), det(c, d, a, b), det(c, d, b, 0)
        assert min(tests) > 0 or max(tests) < 0
        # Segment cd pierces the relative interior of 0ab. This gives
        # a strict exchange with precisely the same exterior triangles.
        m = order.index(donor)
        first = cells[m - 1] if m else contacts[int(ends[0])]
        if a not in first:
            a, b = b, a
        assert {0, a, c} <= set(first)
        cells[m:m + 1] = [key(t) for t in ((0, a, c, d), (a, b, c, d), (0, b, c, d))]
    return cells


def verify(name, paths, faces, det, volume, flip=None):
    assert "".join(sorted(paths)) == name
    ids = [i for p in paths.values() for i in p]
    missing = {flip[1]} if flip else set()
    assert len(set(ids)) == len(ids)
    assert set(ids) == set(range(len(faces) - 5)) - missing
    assert flip is None or flip[0] in ids
    contacts = faces[-5:]
    walks = {w: cells_for(p, w, contacts, faces, flip, det) for w, p in paths.items()}
    cells = [t for walk in walks.values() for t in walk]
    assert len(set(cells)) == len(cells) == len(faces) - 5 + int(flip is not None)
    assert set().union(*cells) == set().union(*faces)
    sizes = [abs(det(*cell)) for cell in cells]
    assert min(sizes) > 0 and sum(sizes) == volume
    incidence = defaultdict(list)
    for t in cells:
        for v in t:
            incidence[tuple(u for u in t if u != v)].append(v)
    assert {e for e, vs in incidence.items() if len(vs) == 1} == set(map(key, faces))
    for e, vs in incidence.items():
        if len(vs) != 1:
            u, v = vs
            assert det(*e, u) * det(*e, v) < 0
    for w, walk in walks.items():
        for end, t in zip(w, [walk[0], walk[-1]]):
            assert set(contacts[int(end)]) <= set(t)
        for t, t2 in pairwise(walk):
            e = key(set(t) & set(t2))
            assert len(e) == 3 and len(incidence[e]) == 2
    return {"exchange": flip, "paths": walks, "minimum": min(sizes)}


def examples():
    valid = check_trees()
    coords = json.loads(Path(__file__).with_name("branching.json").read_text())
    for h in (1, 2):
        faces, rims, table = surface(h)
        assert set(table) == valid[h]
        points = coords[str(h)]
        det, volume = geometry(points, faces)
        radius, diameter = graph_check(faces, h)
        records = {w: verify(w, routes, faces, det, volume)
                   for w, routes in sorted(table.items())}
        if h == 1:
            for w, d, s in [("04", 35, 36), ("13", 65, 69),
                            ("0124", 46, 47), ("0234", 46, 47)]:
                f, rr, new = surface(h, s)
                assert (f, rr) == (faces, rims) and w not in records
                records[w] = verify(w, new[w], faces, det, volume, (d, s))
        assert set(records) == ALL
        yield {"height": h, "vertices": points, "rims": rims, "apex": 0,
               "facets": faces, "sixfold_volume": volume, "radius": radius,
               "diameter": diameter, "covers": records}


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    runs = list(examples())
    if sys.argv[1:] == ["--json"]:
        print(json.dumps(runs, sort_keys=True, separators=(",", ":")))
    else:
        assert not sys.argv[1:]
        print("Fixed-cone requests on every full binary tree by height: 10, 16, 20 thereafter")
        for row in runs:
            n = len(row["vertices"])
            print(n, "vertices,", len(row["facets"]), "facets, radius", row["radius"],
                  "diameter", row["diameter"], "sixfold volume", row["sixfold_volume"])
            print("Verified requests by cell count", dict(Counter(
                sum(map(len, v["paths"].values())) for v in row["covers"].values())))
            print("Smallest sixfold cell volume",
                  min(v["minimum"] for v in row["covers"].values()))


if __name__ == "__main__":
    main()
