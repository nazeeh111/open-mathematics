"""Compare designated-triangle extension with direct simple-cycle tests."""

from collections import Counter
from itertools import combinations, product
from random import Random

from extension import transversal
from omissions import coloring, minimum, repaired
from pentagon import graph_from_faces, questions


def legal(g, c, allowed):
    """Follow simple monochromatic paths. A cycle must be a listed triple."""

    def visit(path):
        v = path[-1]
        for w in g[v]:
            if w not in c or c[v] != c[w]:
                continue
            if (
                w == path[0]
                and len(path) >= 3
                and (len(path) > 3 or frozenset(path) not in allowed)
            ):
                return False
            if w > path[0] and w not in path and not visit(path + [w]):
                return False
        return True

    return all(visit([v]) for v in c)


def cost(c, allowed):
    return sum(1 for t in allowed if len({c[x] for x in t}) == 1)


def brute(g, c, L, allowed):
    undecided = sorted(L)

    def walk(i):
        if not legal(g, c, allowed):
            return None
        if i == len(undecided):
            return cost(c, allowed)
        x = undecided[i]
        best = None
        for z in L[x]:
            c[x] = z
            count = walk(i + 1)
            if count is not None:
                best = count if best is None else min(best, count)
                if best == 0:
                    break
        del c[x]
        return best

    return walk(0)


def all_triangles(g):
    return [
        frozenset((i, j, k))
        for i in range(len(g))
        for j, k in combinations(g[i], 2)
        if i < min(j, k) and j in g[k]
    ]


def compare(g, c, L, allowed, construct=False):
    expected = brute(g, dict(c), L, allowed)
    found = minimum(g, c, allowed, L)
    assert found == expected, (found, g, c, L, allowed)
    if construct and found is not None:
        t = coloring(g, c, allowed, L)
        assert all(t[x] in L[x] for x in L)
        assert all(t[x] == c[x] for x in c)
        assert legal(g, t, allowed)
        assert cost(t, allowed) == found
    return found


def conflict():
    # Two candidates need the same precolored side unless a second
    # color also permits a triangle at the second vertex.
    g = [set() for _ in range(6)]
    for i, j in [(0, 1), (2, 3)] + [(x, y) for x in range(4) for y in (4, 5)]:
        g[i].add(j)
        g[j].add(i)
    c = {0: 0, 1: 0, 2: 1, 3: 1}
    L = {4: {0, 1}, 5: {0, 1}}
    options = {frozenset((0, 1, x)) for x in [4, 5]}
    assert compare(g, c, L, options) is None
    options.add(frozenset((2, 3, 5)))
    assert compare(g, c, L, options, True) == 2
    assert compare(g, {**c, 4: 0}, {5: {0, 1}}, options, True) == 2
    assert compare(g, {**c, 4: 0, 5: 0}, {}, options) is None


def cliques():
    totals = Counter()
    for n in (3, 4, 5):
        G = [set(range(n)) - {x} for x in range(n)]
        faces = all_triangles(G)
        L = {x: {0, 1} for x in range(n)}
        for mask in range(1 << len(faces)):
            chosen = {t for i, t in enumerate(faces) if mask >> i & 1}
            totals[compare(G, {}, L, chosen, mask % 73 == 0)] += 1
    print("Clique cases", dict(totals))


def instances():
    r = Random(167029)
    totals = Counter()
    for i in range(1200):
        u = r.randint(1, 6)
        n = u + r.randint(2, 5)
        c = {x: r.randrange(2) for x in range(u, n)}
        L = {x: set(r.sample(range(3), r.choice([1, 2, 2, 2, 3]))) for x in range(u)}
        g = [set() for _ in range(n)]
        es = list(combinations(range(n), 2))
        r.shuffle(es)
        for x, y in es:
            if (
                x in L
                and len(g[x]) >= 2 * len(L[x])
                or y in L
                and len(g[y]) >= 2 * len(L[y])
            ):
                continue
            if x >= u and not r.randrange(2):
                continue
            g[x].add(y)
            g[y].add(x)
        triangles = {t for t in all_triangles(g) if r.randrange(2)}
        totals[compare(g, c, L, triangles, i % 23 == 0)] += 1
    print("List and precoloring cases", dict(totals))


def quotas():
    """Rank failures and successes cross-checked by direct enumeration."""
    from test_extension import acyclic

    def rank(edges):
        graph = [set() for _ in range(5)]
        for x, y in edges:
            graph[x].add(y)
            graph[y].add(x)
        seen = set()
        value = 0
        for x in range(5):
            if x in seen:
                continue
            seen.add(x)
            q = [x]
            for a in q:
                for b in graph[a] - seen:
                    seen.add(b)
                    q.append(b)
                    value += 1
        return value

    def feasible(row, quota):
        if len(set(row)) != len(row):
            return False
        if len(labels & set(row)) > quota:
            return False
        graph = [set() for _ in range(5)]
        for x, y in set(row) - labels:
            graph[x].add(y)
            graph[y].add(x)
        return acyclic(graph, dict.fromkeys(range(5), 1))

    r = Random(3927)
    labels = {(5, 6), (7, 8), (9, 10)}
    menu = list(combinations(range(5), 2)) + sorted(labels)
    counts = Counter()
    for i in range(500):
        groups = [r.sample(menu, r.randrange(1, 4)) for j in range(r.randrange(2, 8))]
        for budget in range(4):
            ok, found = transversal(groups, labels=labels, budget=budget)
            expected = any(feasible(row, budget) for row in product(*groups))
            assert expected == ok
            if ok:
                assert all(found[j] in group for j, group in enumerate(groups))
                assert feasible(list(found.values()), budget)
            else:
                pool = {e for k in found for e in groups[k]}
                assert rank(pool - labels) + min(budget, len(pool & labels)) < len(
                    found
                )
            counts[ok] += 1
    print("Exhaustive quota comparisons", dict(counts))


def blocks():
    """Tight cliques, unary chains, paired contacts and mixed cycles."""
    r = Random(513)
    counts = Counter()
    for n in [2, 3, 4, 5, 6, 7]:
        for t in range(120):
            # A cycle of even length gets just one positive multiplicity.
            cyclic = t % 2 and n >= 4
            maxpairs = 1 if cyclic else (n - 1) // 2
            pairs = (
                1
                if cyclic and n % 2 == 0
                else r.randint(0 if cyclic else max(0, n - 5), maxpairs)
            )
            singles = (2 if cyclic else n - 1) - 2 * pairs
            demand = [2] * pairs + [1] * singles + [0] * min(t % 3, 4 - pairs - singles)
            size = len(demand)
            L = {x: set(range(size)) for x in range(n)}
            c = {n + i: i // 2 for i in range(2 * size)}
            g = [set() for _ in range(n + len(c))]

            def add(x, y, g=g):
                g[x].add(y)
                g[y].add(x)

            if cyclic:
                for x in range(n):
                    add(x, (x + 1) % n)
            else:
                for x, y in combinations(range(n), 2):
                    add(x, y)
            for i, count in enumerate(demand):
                pool = (n + 2 * i, n + 2 * i + 1)
                if r.randrange(2):
                    add(*pool)
                for x in range(n):
                    for y in r.sample(pool, 2 - count):
                        add(x, y)
            options = {s for s in all_triangles(g) if r.randrange(4)}
            counts[compare(g, c, L, options, t % 17 == 0)] += 1
    print("Tight blocks", dict(counts))


def pentagon():
    import example
    import second

    for sites, faces, boxes in [
        (example.kept, example.ordinary, example.boxes),
        ("bcdefghijlm", second.ordinary, [second.box]),
    ]:
        ordinary = [tuple(sites.index(y) for y in f) for f in faces]
        H = graph_from_faces(
            len(sites), ordinary + [tuple(sites.index(y) for y in f) for f in boxes]
        )
        count = Counter()
        for mask in [0, (1 << len(faces)) - 1] + [1 << j for j in range(len(faces))]:
            allowed = {frozenset(t) for j, t in enumerate(ordinary) if mask >> j & 1}
            ans = repaired(H, allowed, witnesses=True)
            counts = repaired(H, allowed)
            for req, rim, arc in questions():
                g = [set(nbr) for nbr in H]
                if arc:
                    x, y = arc
                    g[x].add(y)
                    g[y].add(x)
                expected = brute(
                    g, dict(rim), {x: {0, 1} for x in range(5, len(g))}, allowed
                )
                assert counts.get(req) == expected
                assert (req in ans) == (expected is not None)
                if req in ans:
                    assert cost(ans[req], allowed) == expected
                    assert legal(g, ans[req], allowed)
                count[expected] += 1
        print("Ordinary triangles", len(faces), "request tests", dict(count))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    conflict()
    cliques()
    instances()
    blocks()
    quotas()
    pentagon()
