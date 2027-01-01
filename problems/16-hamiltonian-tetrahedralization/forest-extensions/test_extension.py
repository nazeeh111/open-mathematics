"""Independent exhaustive checks on small graphs and terminal partitions."""

from collections import Counter
from itertools import combinations, product
from random import Random

from extension import extendible, solve, transversal


def acyclic(graph, colored):
    """An independent cycle test by repeated deletion of leaves."""
    for color in set(colored.values()):
        s = {v for v, c in colored.items() if c == color}
        while s:
            leaves = {v for v in s if len(graph[v] & s) <= 1}
            if not leaves:
                return False
            s -= leaves
    return True


def brute(graph, colored, lists):
    pending = sorted(lists)

    def place(i):
        if not acyclic(graph, colored):
            return False
        if i == len(pending):
            return True
        v = pending[i]
        for c in sorted(lists[v]):
            colored[v] = c
            if place(i + 1):
                return True
        del colored[v]
        return False

    return place(0)


def trial(graph, colors, lists):
    answer = extendible(graph, colors, lists)
    assert answer == brute(graph, dict(colors), lists)
    if answer:
        result = solve(graph, colors, lists)
        assert all(result[i] == c for i, c in colors.items())
        assert all(result[v] in L for v, L in lists.items())
        assert acyclic(graph, result)
    return answer


def generate(r, blocks, names):
    """Make hard instances with arbitrarily shaped blocks and colors."""
    labels = {}
    g = []
    for polygon, weight in blocks:
        for x in polygon:
            while x >= len(g):
                g.append(set())
            labels.setdefault(x, Counter()).update(weight)
        links = (
            combinations(polygon, 2)
            if sum(weight.values()) == len(polygon) - 1
            else zip(polygon, polygon[1:] + polygon[:1])
        )
        for x, y in links:
            g[x].add(y)
            g[y].add(x)
    colors = {}
    roots = []
    for c, count in enumerate(names):
        roots.append(list(range(len(g), len(g) + count)))
        for x in roots[c]:
            colors[x] = c
            g.append(set())
    L = {}
    for x, d in labels.items():
        assert all(w <= 2 for w in d.values())
        L[x] = set(d) | {c for c in range(len(names)) if r.randrange(3) == 0}
        for c in L[x]:
            for j in range(2 - d[c]):
                y = r.choice(roots[c])
                z = len(g)
                colors[z] = c
                g.append({x, y})
                g[x].add(z)
                g[y].add(z)
    return g, colors, L


def check():
    r = Random(4619)
    tallies = Counter()
    hard = [
        [([0, 1], {0: 1})],
        [([0, 1, 2], {0: 1, 1: 1}), ([2, 3, 4], {0: 1, 1: 1})],
        [([0, 1, 2, 3, 4], {0: 1, 1: 1}), ([4, 5], {1: 1}), ([5, 6, 7], {0: 2})],
        [([0, 1, 2, 3, 4], {0: 2, 1: 2})],
        [([0, 1, 2, 3], {0: 1, 1: 1, 2: 1}), ([3, 4, 5, 6], {0: 1, 2: 1})],
        [([0, 1, 2, 3, 4], {0: 2, 1: 1, 2: 1}), ([4, 5], {2: 1})],
        [([0, 1, 2], {0: 2}), ([2, 3, 4, 5], {1: 2, 2: 1})],
        [([0, 1, 2, 3], {1: 2}), ([3, 4, 5], {0: 1, 2: 1}), ([6, 7], {2: 1})],
    ]
    for packet in hard:
        for size in range(24):
            g, c, L = generate(r, packet, [r.randrange(1, 4) for _ in range(3)])
            tallies["blocks", trial(g, c, L)] += 1
    # Independent comparison on small uncolored parts, allowing noncacti
    # and nonuniform lists. The palette includes a fourth optional color.
    for step in range(300):
        n = r.randint(1, 7)
        g = [set() for _ in range(n + 6)]
        colors = {x: r.randrange(3) for x in range(n, n + 6)}
        L = {x: set(r.sample(range(4), r.randint(1, 3))) for x in range(n)}
        edges = [(x, y) for x in range(n) for y in range(x + 1, n + 6)]
        r.shuffle(edges)
        for x, y in edges:
            if len(g[x]) == 2 * len(L[x]) or y < n and len(g[y]) == 2 * len(L[y]):
                continue
            if r.randrange(6):
                g[x].add(y)
                g[y].add(x)
        tallies["general", trial(g, colors, L)] += 1
    print("Checked against exhaustive vertex coloring", dict(tallies))

    def tree(edges):
        a = [set() for _ in range(5)]
        for x, y in edges:
            if y in a[x]:
                return False
            a[x].add(y)
            a[y].add(x)
        return acyclic(a, dict.fromkeys(range(5), 1))

    def rank(edges):
        comp = [{i} for i in range(5)]
        for x, y in edges:
            one = next(u for u in comp if x in u)
            two = next(u for u in comp if y in u)
            if one != two:
                comp.remove(two)
                one.update(two)
        return 5 - len(comp)

    ans = Counter()
    for _ in range(500):
        groups = [
            r.sample(list(combinations(range(5), 2)), r.randrange(1, 4))
            for _ in range(r.randint(1, 5))
        ]
        ok, witness = transversal(groups)
        assert ok == any(tree(choice) for choice in product(*groups))
        if ok:
            assert all(witness[i] in row for i, row in enumerate(groups))
            assert tree(witness.values())
        else:
            assert rank([e for i in witness for e in groups[i]]) < len(witness)
        ans[ok] += 1
    print("Checked choices and rank certificates", dict(ans))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
