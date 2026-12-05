"""Compare exhaustive one-round port replacements with marked dominating paths."""

from collections import Counter
from functools import cache
from itertools import combinations, product


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def path_sets(adj):
    seen = set()

    def walk(v, used):
        if (v, used) in seen:
            return
        seen.add((v, used))
        for w in members(adj[v] & ~used):
            walk(w, used | 1 << w)

    for v in range(len(adj)):
        walk(v, 1 << v)
    return {mask for v, mask in seen}


def traceable(adj):
    full = (1 << len(adj)) - 1

    @cache
    def visit(v, used):
        if used == full:
            return True
        return any(visit(w, used | 1 << w) for w in members(adj[v] & ~used))

    return any(visit(i, 1 << i) for i in range(len(adj)))


def check(n, edge_pairs):
    edges = list(map(tuple, edge_pairs))
    e = len(edges)
    N = 1 << e
    ports = [[] for v in range(n)]
    adj = [0] * n
    for j, (v, w) in enumerate(edges):
        ports[v].append(j)
        ports[w].append(j)
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    assert max(map(len, ports)) <= 3
    paths = sorted(path_sets(adj), key=int.bit_count, reverse=True)
    best = [n + 1] * N
    robust = best[:]
    examples = 0
    for mask in range(N):
        chosen = list(members(mask))
        affected = set(v for i in chosen for v in edges[i])
        if len(affected) != 2 * len(chosen):
            continue
        data = []
        for ys in product([0, 1], repeat=len(chosen)):
            labels = {}
            post = [0] * (n + len(chosen))
            offset = 0

            def link(i, j):
                post[i] |= 1 << j
                post[j] |= 1 << i

            for v in set(range(n)) - affected:
                for p in ports[v]:
                    labels[v, p] = offset
                offset += 1
            for i, y in zip(chosen, ys):
                a, b = edges[i]
                # Two outer slots at each endpoint, padded by boundary triangles.
                # Relative bijection varies with y. Center has no outer port.
                for v, rev in [(a, 0), (b, y)]:
                    for j, p in enumerate(x for x in ports[v] if x != i):
                        labels[v, p] = offset + (j ^ rev)
                link(offset, offset + 1)
                link(offset, offset + 2)
                link(offset + 1, offset + 2)
                offset += 3
            assert offset == len(post)
            for j, (v, w) in enumerate(edges):
                if not (mask >> j) & 1:
                    link(labels[v, j], labels[w, j])
            data.append(traceable(post))
            examples += 1
        if any(data):
            best[mask] = len(chosen)
        if all(data):
            robust[mask] = len(chosen)
    for i in range(e):
        for mask in range(N):
            if mask & (1 << i):
                j = mask ^ (1 << i)
                best[mask] = min(best[mask], best[j])
                robust[mask] = min(robust[mask], robust[j])
    values = Counter()
    for mask in range(N):
        side = [0] * n
        for i in members(mask):
            v, w = edges[i]
            side[v] |= 1 << w
            side[w] |= 1 << v
        expected = next(
            (
                n - p.bit_count()
                for p in paths
                if all(p & side[i] for i in range(n) if not p >> i & 1)
            ),
            n + 1,
        )
        assert best[mask] == robust[mask] == expected, (
            edges,
            mask,
            best[mask],
            robust[mask],
            expected,
        )
        values[expected if expected <= n else "none"] += 1
    return examples, values


cases = [
    ("claw", 4, [(0, j) for j in (1, 2, 3)]),
    (
        "subdivided claw",
        7,
        [(0, j) for j in (1, 2, 3)] + [(j, j + 3) for j in (1, 2, 3)],
    ),
    (
        "caterpillar",
        10,
        [(j, j + 1) for j in range(4)] + [(j, j + 5) for j in range(5)],
    ),
    ("triangle with leaves", 6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]),
    (
        "pendant square",
        8,
        [(i, (i + 1) % 4) for i in range(4)] + [(i, i + 4) for i in range(4)],
    ),
    (
        "two branching cycles",
        8,
        [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (1, 4), (0, 6), (3, 7)],
    ),
    (
        "prism",
        6,
        [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)],
    ),
]
for name, n, edges in cases:
    tests, count = check(n, edges)
    print(name, "port/matching assignments", tests, "candidate masks by optimum", count)
# Independently generated census through order five.
from itertools import permutations

for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    visited = set()
    totals = Counter()
    for raw in range(1 << len(pairs)):
        if raw in visited:
            continue
        edges = [pairs[i] for i in members(raw)]
        if max(sum(i in pair for pair in edges) for i in range(n)) > 3:
            continue
        reached = {0}
        for _ in range(n):
            reached.update(
                i for pair in edges if not reached.isdisjoint(pair) for i in pair
            )
        if len(reached) < n:
            continue
        for pi in permutations(range(n)):
            visited.add(
                sum(1 << pairs.index(tuple(sorted((pi[i], pi[j])))) for i, j in edges)
            )
        ct, values = check(n, edges)
        totals.update(types=1, assignments=ct, strict_masks=sum(values.values()))
    print(
        "connected subcubic order",
        n,
        "types",
        totals["types"],
        "assignments",
        totals["assignments"],
        "strict masks",
        totals["strict_masks"],
    )
