"""Exact open Euler-trail cost and direct Hamilton searches in tetrahedral four-clique expansions."""

from collections import Counter
from functools import cache
from itertools import combinations, pairwise, permutations


def connected(n, edges):
    reached = {0}
    for _ in range(n):
        reached.update(v for a, b in edges for u, v in ((a, b), (b, a)) if u in reached)
    return len(reached) == n


def euler(n, edges, start):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    stack = [start]
    reverse = []
    while stack:
        v = stack[-1]
        if not adj[v]:
            reverse.append(stack.pop())
            continue
        w = min(adj[v])
        adj[v].remove(w)
        adj[w].remove(v)
        stack.append(w)
    trail = reverse[::-1]
    assert len(trail) == len(edges) + 1 and set(trail) == set(range(n))
    assert {tuple(sorted(e)) for e in pairwise(trail)} == set(edges)
    return trail


def graph(n, edges, refined):
    # The four labels of each clique correspond to the four faces. Unused
    # labels are boundary contacts or contacts not taken by the Euler trail.
    neighbors = [
        sorted(j for j in range(n) if tuple(sorted((i, j))) in edges) for i in range(n)
    ]
    owner = {
        (i, j): ((i, neighbors[i].index(j)) if i in refined else (i, -1))
        for i in range(n)
        for j in neighbors[i]
    }
    nodes = [(i, j) for i in range(n) for j in (range(4) if i in refined else (-1,))]
    adj = {v: set() for v in nodes}
    for x, y in combinations(nodes, 2):
        if x[0] == y[0] or (
            owner.get((x[0], y[0])) == x and owner.get((y[0], x[0])) == y
        ):
            adj[x].add(y)
            adj[y].add(x)
    return adj, owner


def lift(n, edges, used, walk):
    degree = Counter(v for e in used for v in e)
    refined = {v for v in range(n) if degree[v] >= 3}
    if walk[0] == walk[-1]:
        refined.add(walk[0])
    adj, owner = graph(n, edges, refined)
    labels = [{(v, j) for j in range(4)} for v in range(n)]
    segments = []
    for i, v in enumerate(walk):
        if v not in refined:
            segments.append([(v, -1)])
            continue
        segment = []
        if i:
            segment.append(owner[v, walk[i - 1]])
        if i + 1 < len(walk):
            segment.append(owner[v, walk[i + 1]])
        for node in segment:
            labels[v].remove(node)
        segments.append(segment)
    for v in refined:
        i = walk.index(v)
        # Insert any remaining clique members before the first exit or
        # after its preceding entry. A free endpoint may move within K4.
        where = 0 if i == 0 else 1
        segments[i][where:where] = sorted(labels[v])
    path = [x for segment in segments for x in segment]
    assert len(path) == len(adj) and set(path) == set(adj)
    assert all(y in adj[x] for x, y in pairwise(path))
    return refined, path


def optimal(n, edges):
    if n == 1:
        return 0
    for size in range(n - 1, len(edges) + 1):
        for used in combinations(sorted(edges), size):
            degree = Counter(v for e in used for v in e)
            odd = [v for v in range(n) if degree[v] % 2]
            if len(odd) != 2 or not connected(n, used):
                continue
            walk = euler(n, used, odd[0])
            refined, _ = lift(n, edges, used, walk)
            assert len(refined) == size - n + 1
            return len(refined)
    return None


def has_path(masks):
    @cache
    def visit(x, unused):
        if not unused:
            return True
        candidates = masks[x] & unused
        # Every unseen node needs a neighbor in the residual route,
        # and only the final vertex may have just one.
        left = unused
        leaves = 0
        while left:
            bit = left & -left
            left -= bit
            d = (masks[bit.bit_length() - 1] & (unused | (1 << x))).bit_count()
            if not d:
                return False
            if d == 1:
                leaves += 1
                if leaves > 1:
                    return False
        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            if visit(bit.bit_length() - 1, unused - bit):
                return True
        return False

    return any(visit(i, ((1 << len(masks)) - 1) ^ (1 << i)) for i in range(len(masks)))


def direct(n, edges):
    for size in range(n + 1):
        for vertices in combinations(range(n), size):
            graph_adj, _ = graph(n, edges, set(vertices))
            nodes = list(graph_adj)
            adj = [{nodes.index(y) for y in graph_adj[x]} for x in nodes]
            masks = [sum(1 << j for j in row) for row in adj]

            if has_path(masks):
                return size
    return None


def small_types():
    ranks = Counter()
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        seen = set()
        for code in range(1 << len(pairs)):
            if code in seen:
                continue
            edges = {e for i, e in enumerate(pairs) if code >> i & 1}
            if not connected(n, edges):
                continue
            for perm in permutations(range(n)):
                seen.add(
                    sum(
                        1 << pairs.index(tuple(sorted((perm[a], perm[b]))))
                        for a, b in edges
                    )
                )
            computed = optimal(n, edges)
            assert computed == direct(n, edges)
            ranks[n] += 1
    assert list(ranks.values()) == [1, 1, 2, 6, 21]
    print(
        "Direct path search agrees on all 31 connected simple graph types through five vertices."
    )


def family(k, alternate=False):
    sites = list(range(0, k, 2 if alternate else 1))
    core = [frozenset((0, 1, 2 + i, 2 + (i + 1) % k)) for i in range(k)]
    cells = [*core]
    for i in sites:
        x, y = 2 + i, 2 + (i + 1) % k
        cells.extend(frozenset((z, x, y, 2 + k + i)) for z in (0, 1))
    edges = {
        (i, j)
        for i, j in combinations(range(len(cells)), 2)
        if len(cells[i] & cells[j]) == 3
    }
    expected = {tuple(sorted((i, (i + 1) % k))) for i in range(k)}
    for j, i in enumerate(sites):
        expected.update(combinations((i, k + 2 * j, k + 2 * j + 1), 2))
    assert edges == expected
    if alternate:
        assert k % 2 == 0
        degrees = Counter(v for e in edges for v in e)
        assert all(degrees[x] == 2 or degrees[y] == 2 for x, y in edges)
        used = edges - {(0, 1), (0, k)}
        expected_cost = len(sites) - 1
    else:
        used = edges - {(0, 1), (0, k), (1, k + 2)}
        expected_cost = len(sites) - 2
    walk = euler(len(cells), used, k)
    refined, path = lift(len(cells), edges, used, walk)
    assert len(refined) == expected_cost and len(path) == len(cells) + 3 * expected_cost
    if len(cells) <= 12:
        assert optimal(len(cells), edges) == expected_cost
        assert direct(len(cells), edges) == expected_cost
    # Recover the actual geometric star cell from its local graph label and
    # compare the tetrahedron order by its triangular face intersections.
    tets = []
    for i, j in path:
        if j < 0:
            tets.append(cells[i])
            continue
        faces = [
            cells[i] & cells[h]
            for h in range(len(cells))
            if len(cells[h] & cells[i]) == 3
        ]
        assert len(faces) == 4
        tets.append(faces[j] | {3 + 2 * k + i})
    assert len(tets) == len(set(tets)) and all(
        len(a & b) == 3 for a, b in pairwise(tets)
    )
    # An even tour with both final ends over a chosen vertex is a valid
    # path too, although it is dominated for unrestricted endpoints.
    for center in [0, k]:
        refined, _ = lift(len(cells), edges, edges, euler(len(cells), edges, center))
        assert len(refined) == len(sites) + int(center == k)
    return len(tets)


if __name__ == "__main__":
    small_types()
    for k in (3, 4, 8, 16):
        length = family(k)
        print(
            f"{k}-gonal fan with {k} pendant triangles: {k - 2} refinements, {length}-cell spanning path."
        )

    for r in (2, 3, 4, 8):
        print(
            f"Alternating {2 * r}-gon: cycle cost {r}, path cost {r - 1}, {family(2 * r, True)} path cells."
        )
