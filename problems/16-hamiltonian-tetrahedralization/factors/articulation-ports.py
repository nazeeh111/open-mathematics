"""Check both marked ports in a rank-two window block after joint flat-ear peeling."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def bitset(labels):
    return sum(1 << v for v in labels)


def check(length, other, mark, counts):
    p, q, s, u, v = range(5)
    first = [u, *range(5, 5 + length - 1), v]
    second = [u, *range(5 + length - 1, 5 + length + other - 2), v]
    cells = [(p, q, s, u), (p, q, s, v)]
    for pole, rim in [(q, first), (s, second)]:
        cells += [(p, pole, a, b) for a, b in zip(rim, rim[1:])]
    occurrences = Counter(f for c in cells for f in combinations(sorted(c), 3))
    triangles = [f for f, n in occurrences.items() if n == 1]
    face_masks = list(map(bitset, triangles))
    sides = defaultdict(list)
    vertex = defaultdict(int)
    for i, tri in enumerate(triangles):
        for e in combinations(tri, 2):
            sides[e].append(i)
        for a in tri:
            vertex[a] |= 1 << i
    assert all(len(pair) == 2 for pair in sides.values())
    adj = [0] * len(triangles)
    for i, j in sides.values():
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    x, y = first[mark:mark + 2]
    caps = [triangles.index(tuple(sorted((pole, x, y)))) for pole in (p, q)]
    private = bitset(first[1:-1] + second[1:-1])
    deep = bitset(first[2:-2] + second[2:-2])
    axes = [bitset((p, q)), bitset((p, s))]
    window = bitset((q, s, u, v))
    cap_mask = bitset(caps)
    patches = []
    seen = set()

    def grow(nodes, corners):
        if nodes in seen:
            return
        seen.add(nodes)
        if corners & deep or any(corners & axis == axis for axis in axes):
            return
        if corners & window == window:
            return
        if any((vertex[a] & nodes).bit_count() > 1 for a in indices(corners & private)):
            return
        if nodes.bit_count() + 2 != corners.bit_count():
            return
        if any(not (nodes >> i & 1) and (f & ~corners) == 0
               for i, f in enumerate(face_masks)):
            return
        if nodes.bit_count() > 1 and not (nodes & cap_mask):
            patches.append((nodes, corners))
        frontier = 0
        for i in indices(nodes):
            frontier |= adj[i]
        for j in indices(frontier & ~nodes):
            grow(nodes | (1 << j), corners | face_masks[j])

    for i, f in enumerate(face_masks):
        grow(1 << i, f)

    def compatible(a, b):
        faces, vs = patches[a]
        otherfaces, other_vs = patches[b]
        common = vs & other_vs
        if faces & otherfaces or common.bit_count() > 2:
            return False
        if common.bit_count() < 2:
            return True
        ends = list(indices(common))
        pair = vertex[ends[0]] & vertex[ends[1]]
        return pair & faces and pair & otherfaces

    @lru_cache(None)
    def anchored(apex, removed):
        live = bitset(range(len(triangles))) & ~vertex[apex] & ~removed
        ends = []
        for cap in caps:
            start = cap
            if apex in triangles[cap]:
                edge = tuple(a for a in triangles[cap] if a != apex)
                start, = (z for z in sides[edge] if z != cap)
            if not live >> start & 1:
                return False
            ends.append(start)
        start, stop = ends

        @lru_cache(None)
        def visit(tip, left):
            if tip == stop:
                return not left
            residual = left | (1 << tip)
            for a in indices(left):
                if (adj[a] & residual).bit_count() < (1 if a == stop else 2):
                    return False
            return any(visit(a, left ^ (1 << a)) for a in indices(adj[tip] & left))

        return visit(start, live ^ (1 << start))

    def families(family, start):
        counts['families'] += 1
        for a in dict.fromkeys((x, y, p, q, s, *vertex)):
            removed = 0
            for j in family:
                faces, corners = patches[j]
                if corners >> a & 1:
                    removed |= faces
            if anchored(a, removed):
                break
        else:
            raise AssertionError((length, other, mark,
                                  [list(indices(patches[j][1])) for j in family]))
        for j in range(start, len(patches)):
            if all(compatible(j, k) for k in family):
                families((*family, j), j + 1)

    counts['marks'] += 1
    families((), 0)


if __name__ == '__main__':
    count = Counter()
    for length in range(1, 12):
        for other in range(1, 7):
            if length == other == 1:
                continue
            for mark in range(length):
                if mark > 5 or length - 1 - mark > 5:
                    continue
                check(length, other, mark, count)
    print(f"{count['marks']} marked length patterns, {count['families']} facet families")
