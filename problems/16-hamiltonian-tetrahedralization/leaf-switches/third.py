"""A join that must change visits on a third contour under the given support.

This standalone control uses integer orientations and edge-face intersections.
No other verification program is imported. Vertex 14 is the stacking point.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit('Run without -O or -OO.')

# The integer realization of the two nested cycles found in proof review.
POINTS = (
    (21080000, 21450000, 700000), (-17630000, 19830000, -860000),
    (-21830000, -22160000, -160000), (19990000, -22480000, -820000),
    (49600000, 1200000, 44040000), (32180000, 33800000, 44820000),
    (4880000, 52650000, 47980000), (-40270000, 40740000, 47000000),
    (-57420000, -1660000, 50740000), (-39690000, -49490000, 42160000),
    (6210000, -61460000, 43750000), (43220000, -31580000, 42910000),
    (1600000, 5150000, -20000000), (-6820000, -8710000, 60720000),
    (-536871, 4518338, -18051156),
)
F = (1, 2, 12)
BLUE = {0, 1, 2, 3, 13}


def triangle(*points):
    return tuple(sorted(points))


def sphere():
    out = set()
    for i in range(4):
        j = (i+1) % 4
        a, b, c = (4+(2*i+k) % 8 for k in (0, 1, 2))
        out.update([triangle(12, i, j), triangle(i, j, c), triangle(i, a, b),
                    triangle(i, b, c), triangle(13, a, b), triangle(13, b, c)])
    return out


@lru_cache(None)
def det(a, b, c, d):
    data = [tuple(x-y for x, y in zip(POINTS[i], POINTS[a])) for i in (b, c, d)]
    u, v, w = data
    return sum(u[i]*(v[i-2]*w[i-1] - v[i-1]*w[i-2]) for i in range(3))


def facets(n):
    return {face for face in combinations(range(n), 3)
            if len({det(*face, x) > 0 for x in range(n) if x not in face}) == 1}


def components(graph):
    remaining = set(graph)
    answer = []
    while remaining:
        queue = [remaining.pop()]
        for node in queue:
            queue.extend(graph[node] & remaining)
            remaining.difference_update(graph[node])
        answer.append(frozenset(queue))
    return answer


def graph(vertices, edges):
    adjacent = {x: set() for x in vertices}
    for x, y in edges:
        adjacent[x].add(y)
        adjacent[y].add(x)
    return adjacent


def sides(T):
    owners = defaultdict(list)
    for t in T:
        for side in combinations(t, 2):
            owners[side].append(t)
    assert len(T) == 24 and len(owners) == 36
    assert all(len(w) == 2 for w in owners.values())
    adj = graph(range(14), owners)
    assert all(len(adj[i] & adj[j]) == 2 for i, j in owners)
    assert len(adj[5]) == 4 and adj[0] & BLUE == {1, 3}
    return owners


def mixed(T, owners, blue):
    active = [pair for (x, y), pair in owners.items() if (x in blue) != (y in blue)]
    links = graph(T, active)
    return {t: N for t, N in links.items() if N}


def check_boundaries(T, owners):
    # Check all initial colorings, counting each up to global reversal.
    stats = Counter()
    for code in range(1 << 13):
        blue = {0} | {i for i in range(1, 14) if code & (1 << (i-1))}
        if any(set(t) <= blue or not set(t) & blue for t in T):
            continue
        contours = components(mixed(T, owners, blue))
        # Independently identify the color component along each side of
        # each contour by following the corners of that color.
        labels = []
        for color in (blue, set(range(14))-blue):
            adj = graph(color, [(u, v) for u, v in owners if u in color and v in color])
            blocks = components(adj)
            side = []
            for C in contours:
                vertices = set().union(*map(set, C)) & color
                containing, = [U for U in blocks if vertices <= U]
                side.append(containing)
            labels.append(side)
            for U in blocks:
                edges = sum(len(adj[v]) for v in U)//2
                assert side.count(U) == 2 - len(U) + edges
        adjacency = graph(set(labels[0]+labels[1]), zip(*labels))
        assert len(adjacency) == 1+len(contours)
        assert len(components(adjacency)) == 1
        assert sum(map(len, adjacency.values())) == 2*len(contours)
        stats[len(contours)] += 1
    assert stats == {1: 22, 2: 41, 3: 19, 4: 6, 5: 1}
    print('Mixed colorings by number of contours', sorted(stats.items()))


def check_join(T, owners):
    before = mixed(T, owners, BLUE)
    C = sorted(components(before), key=len)
    assert list(map(len, C)) == [4, 8, 12]
    other = C[1]
    assert {t for t in T if 13 in t} == other
    active = set().union(C[0], C[2])
    assert {t for t in T if 0 in t} <= active
    assert F in C[0] and 5 not in F
    top = [(0, 4, 5), (0, 5, 6)]
    left, right = [(4, 5, 13), (5, 6, 13)]
    support = {t for t in T if 0 in t} | {left, right}
    assert len(support) == 8
    after = mixed(T, owners, BLUE - {0})
    assert set(T) - set(after) == set(top)
    assert right in after[left] and {left, right} <= other
    after[left].remove(right)
    after[right].remove(left)
    for x in top:
        after[x] = set()
    route = [left] + top + [right]
    for a, b in zip(route, route[1:]):
        assert len(set(a) & set(b)) == 2
        after[a].add(b)
        after[b].add(a)
    assert all(len(N) == 2 for N in after.values())
    assert all(after[t] == before[t] for t in T-support)
    assert set(components(after)) == {frozenset(active-set(top)), other | set(top)}
    print('Original 4, 12 and 8. Joined 14. Third contour 10, all exterior contacts kept.')
    return other


def pierces(a, b, i, j, k):
    if det(i, j, k, a) * det(i, j, k, b) >= 0:
        return False
    signs = [det(a, b, u, v) for u, v in ((i, j), (j, k), (k, i))]
    return min(signs) > 0 or max(signs) < 0


def compatible(X, Y):
    for A, D in ((X, Y), (Y, X)):
        for i, j in combinations(A, 2):
            for face in combinations(D, 3):
                if i not in face and j not in face and pierces(i, j, *face):
                    return False
    return True


def shell(tets):
    counts = Counter(f for t in tets for f in combinations(t, 3))
    assert max(counts.values()) <= 2
    return {f for f, n in counts.items() if n == 1}


def marked_paths(tets):
    # A required path starts and ends at the owners of the two marks.
    order = sorted(tets)
    start, = [i for i, t in enumerate(order) if {1, 12, 14} <= set(t)]
    end, = [i for i, t in enumerate(order) if {2, 12, 14} <= set(t)]
    adjacency = [[j for j, u in enumerate(order) if len(set(t) & set(u)) == 3]
                 for t in order]

    @lru_cache(None)
    def extend(v, unused):
        if v == end:
            return int(not unused)
        return sum(extend(u, unused - {u}) for u in adjacency[v] if u in unused)

    return extend(start, frozenset(range(len(order))) - {start})


def fixed_order(T, other):
    initial = {(*t, 14) for t in T - {F}}
    star = {t for t in initial if 0 in t}
    fixed = initial-star
    omitted = {(*t, 14) for t in other}
    assert len(star) == 6 and len(fixed) == 17 and omitted <= fixed
    verts = sorted(set().union(*map(set, star)))
    assert len(verts) == 8 and len(shell(star)) == 12
    volume = sum(abs(det(*t)) for t in star)
    candidates = [t for t in combinations(verts, 4)
                  if abs(det(*t)) <= volume and all(compatible(t, u) for u in fixed)]
    assert len(candidates) == 17 and star <= set(candidates)
    costs = [abs(det(*t)) for t in candidates]
    conflicts = {(i, j) for i, j in combinations(range(len(candidates)), 2)
                 if not compatible(candidates[i], candidates[j])}
    results = Counter()
    for k in range(1, len(candidates)+1):
        for subset in combinations(range(len(candidates)), k):
            if sum(costs[i] for i in subset) != volume:
                continue
            if any(pair in conflicts for pair in combinations(subset, 2)):
                continue
            filling = {candidates[i] for i in subset}
            assert shell(filling) == shell(star)
            results[(k, marked_paths(filling | (fixed-omitted)))] += 1
    assert results == {(6, 0): 1, (7, 0): 2, (8, 0): 3, (9, 0): 1}
    print('Filling sizes and marked paths with third contour fixed', sorted(results.items()))


if __name__ == '__main__':
    T = sphere()
    assert sum(det(*I) != 0 for I in combinations(range(15), 4)) == comb(15, 4)
    assert facets(14) == T and facets(15) == T - {F} | {(*e, 14) for e in combinations(F, 2)}
    owners = sides(T)
    check_boundaries(T, owners)
    third = check_join(T, owners)
    fixed_order(T, third)
