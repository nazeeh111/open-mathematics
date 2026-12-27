"""Check the two incidence descriptions against connected two-colorings.

Enumerate each simple disk by its triangle set and its boundary. The
exact-cover search uses site and triangle columns only.
"""

from collections import Counter
from itertools import combinations

from angular import Sphere, pairs
from make import BASE, RIM


def edges(t):
    return {frozenset(e) for e in combinations(t, 2)}


def pieces(faces):
    T = list(map(frozenset, faces))
    n = len(T)
    side = [edges(t) for t in T]
    owners = {}
    for i, row in enumerate(side):
        for a in row:
            owners.setdefault(a, set()).add(i)
    for a, hits in owners.items():
        assert len(hits) == 2
        yield a, hits, {a}, 0
    # Boundary over the two-element field. Keep one simple boundary.
    for mask in range(1, 2**n - 1):
        B = [i for i in range(n) if (mask >> i) & 1]
        outer = set()
        for i in B:
            outer ^= side[i]
        graph = {}
        for a in outer:
            for v in a:
                graph.setdefault(v, set()).update(a - {v})
        if not graph or any(len(row) != 2 for row in graph.values()):
            continue
        reached = {next(iter(graph))}
        work = list(reached)
        for u in work:
            for v in graph[u] - reached:
                work.append(v)
                reached.add(v)
        if len(reached) != len(graph):
            continue
        # On a sphere a simple cycle has precisely two disks as sides.
        sites = frozenset().union(*(T[i] for i in B))
        leaves = set()
        for a in outer:
            (j,) = owners[a].difference(B)
            if j in leaves or T[j] & sites != a:
                break
            leaves.add(j)
        else:
            yield sites, set(B) | leaves, set().union(*(side[i] for i in B)), len(B)


def exact(G, parts):
    x, y, z = G.rim
    columns = set(G.A) | {v + len(G.T) for v in G.V if v not in (x, y)}
    rows = {k: [] for k in columns}
    inactive = frozenset((x, z))
    for sites, foot, inside, cost in parts:
        if G.F in foot and inside & edges(G.rim) != {inactive}:
            continue
        for parent in sites:
            pay = sites - {parent}
            if pay.intersection((x, y)):
                continue
            take = foot | {v + len(G.T) for v in pay}
            for k in take:
                rows[k].append((take, inside, cost))

    def recur(left, sides, weight):
        if not left:
            yield sides, weight
            return
        k = min(left, key=lambda k: len(rows[k]))
        for take, side, w in rows[k]:
            if take <= left:
                yield from recur(left - take, sides.union(side), weight + w)

    return Counter(recur(columns, frozenset(), 0))


def test(name, faces):
    parts = list(pieces(faces))
    all_edges = set().union(*(edges(t) for t in faces))
    totals = [0] * 4
    for r in faces:
        for k in range(3):
            triple = r[k:] + r[:k]
            G = Sphere(faces, triple)
            expected = Counter(
                (
                    frozenset(e for e in all_edges if len(e & red) != 1),
                    len(G.omitted(red)),
                )
                for red in G.cuts()
            )
            assert exact(G, parts) == expected
            a, b, c = G.compare()
            assert a == sum(expected.values())
            totals = [u + v for u, v in zip(totals, (1, a, b, c))]
            # Exercise the label proof when all intervening corners are permitted.
            all_gaps = {(v, i) for v in G.sites for i in G.ring[v]}
            if all(G.labels(v, all_gaps) is not None for v in G.sites):
                assert G.color(G.match(all_gaps)) in set(G.cuts())
            if name == "ten" and tuple(triple) == RIM:
                assert (a, b, c) == (66, 50, 113)
    print(name, "turns, cycles, face incidences met, reduced assignments", *totals)
    return totals


def main():
    t = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    examples = [("tetrahedron", t)]
    for v in range(4, 8):
        a, b, c = t[-1]
        t = t[:-1] + [(v, a, b), (v, b, c), (v, c, a)]
    examples.append(("stacked", t))
    for m in (4, 5, 7):
        ring = [(m, u, v) for u, v in pairs(list(range(m)))]
        ring += [(m + 1, v, u) for u, v in pairs(list(range(m)))]
        examples.append((f"bipyramid-{m}", ring))
    examples.append(("ten", BASE))
    out = [test(name, faces) for name, faces in examples]
    print("totals", *[sum(col) for col in zip(*out)])


if __name__ == "__main__":
    main()
