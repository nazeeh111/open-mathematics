"""Independent finite tests of the one-round formula for several paths.

The first comparison enumerates actual strict moves on small integer inputs.
The second allows arbitrary edge markings and both port identifications in an
abstract subcubic graph. It allows any disjoint triangles as reverse groups.
No assumption of geometric realizability is made in that comparison.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm

from local import disk, flip
from switches import key

INF = float("inf")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def cover_cost(n, edges):
    """Minimum disjoint path partition of each requested vertex subset."""
    neighbors = [0] * n
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    paths = [set() for _ in range(n)]

    @lru_cache(None)
    def walk(v, used):
        for i in bits(used):
            paths[i].add(used)
        for w in bits(neighbors[v] & ~used):
            walk(w, used | (1 << w))

    for v in range(n):
        walk(v, 1 << v)

    @lru_cache(None)
    def cost(mask):
        if not mask:
            return 0
        v = next(bits(mask))
        if mask in paths[v]:
            return 1
        return 1 + min(cost(mask ^ p) for p in paths[v] if p & mask == p)

    return cost


def at_most(values):
    values = list(values)
    for i in range(1, len(values)):
        values[i] = min(values[i], values[i - 1])
    return values


def formula(n, edges):
    """For each used set and each outside vertex list the possible marks."""
    cost = cover_cost(n, edges)
    rows = []
    for used in range(1, 1 << n):
        need = [0] * n
        for j, (a, b) in enumerate(edges):
            if used & (1 << b):
                need[a] |= 1 << j
            if used & (1 << a):
                need[b] |= 1 << j
        required = [need[i] for i in range(n) if not used & (1 << i)]
        if all(required):
            rows.append((cost(used), n - used.bit_count(), required))

    def for_marks(mask):
        best = [INF] * (n + 1)
        for paths, missed, req in rows:
            if missed < best[paths] and all(mask & choices for choices in req):
                best[paths] = missed
        return at_most(best)

    return for_marks


def finite_polygon(n, chords, insert=False):
    """Convex lifting by adding a hinge along each specified diagonal."""
    points = [(x, x * x) for x in range(n)]
    rows = [
        (x, y, 1 + sum(max(0, y - (a + b) * x + a * b) for a, b in chords)) for x, y in points
    ]
    if insert:
        # Place one degree-three site below the first ear.
        x, y, h = (Q(sum(t), 3) for t in zip(*rows[:3]))
        rows.append((x, y, h - Q(1, 100)))
    scale = lcm(*(h.numerator for _, _, h in rows))
    xyz = [(0, 0, 0)] + [tuple(Q(scale * v, h) for v in (x, y, 1)) for x, y, h in rows]
    assert all(v.denominator == 1 for t in xyz for v in t)
    return [tuple(map(int, t)) for t in xyz]


def dual(cells):
    return [
        (a, b)
        for a, b in combinations(range(len(cells)), 2)
        if len(set(cells[a]) & set(cells[b])) == 3
    ]


def real_case(points):
    d = disk(points, 0)
    old = [key(0, *t) for t in d.D]
    edges = dual(old)
    n = len(old)
    moves = []
    marks = 0
    for j, (u, v) in enumerate(edges):
        a, b = sorted((set(old[u]) & set(old[v])) - {0})
        if (a, b) in d.moves and d.moves[a, b][2]:
            marks |= 1 << j
            consumed = {old[u], old[v]}
            moves.append((consumed, flip(d, consumed, (0, a, b))))
    reverse = 0
    for x in d.inner:
        if len(d.N[x]) != 3:
            continue
        a, b, c = sorted(d.N[x])
        consumed = {t for t in old if x in t}
        new = {key(0, a, b, c), key(x, a, b, c)}
        # The inverse is strict and recovers precisely the old three cells.
        assert d.det(0, a, b, c) * d.det(x, a, b, c) < 0
        assert flip(d, new, (a, b, c)) == consumed
        moves.append((consumed, new))
        reverse += 1

    best = [INF] * (n + 1)
    count = 0
    for mask in range(1 << len(moves)):
        cells = set(old)
        for j in bits(mask):
            consumed, created = moves[j]
            if not consumed <= cells:
                break
            cells = (cells - consumed) | created
        else:
            count += 1
            k = len(cells)
            p = cover_cost(k, dual(sorted(cells)))((1 << k) - 1)
            if p <= n:
                best[p] = min(best[p], mask.bit_count())
    expected = formula(n, edges)(marks)
    assert at_most(best) == expected
    return count, reverse, expected[1:]


def all_groups(n, edges):
    """Partition old nodes into singletons, forward pairs and reverse triples."""
    choices = {v: [] for v in range(n)}
    groups = [(v,) for v in range(n)] + edges
    groups.extend(
        t for t in combinations(range(n), 3) if all(p in edges for p in combinations(t, 2))
    )
    for g in groups:
        choices[g[0]].append(g)

    def rec(left):
        if not left:
            yield ()
            return
        for g in choices[min(left)]:
            if set(g) <= left:
                for tail in rec(left - set(g)):
                    yield (g,) + tail

    yield from rec(set(range(n)))


def new_covers(groups, edges):
    """Both relative placements of the two exterior ports of a forward pair."""
    pairs = [g for g in groups if len(g) == 2]
    for signs in product((0, 1), repeat=len(pairs)):
        twist = dict(zip(pairs, signs))
        ports = {}
        result = []
        k = 0
        for g in groups:
            for v in g:
                external = [e for e in edges if v in e and not set(e) <= set(g)]
                for j, e in enumerate(external):
                    if len(g) == 2:
                        ports[v, e] = k + (j ^ (twist[g] if g[1] == v else 0))
                    else:
                        ports[v, e] = k
            size = {1: 1, 2: 3, 3: 2}[len(g)]
            result.extend(combinations(range(k, k + size), 2))
            k += size
        for e in edges:
            a, b = e
            if (a, e) in ports:
                result.append((ports[a, e], ports[b, e]))
        yield cover_cost(k, result)((1 << k) - 1)


def abstract_case(n, edges):
    m = len(edges)
    possible = [[INF] * (n + 1) for _ in range(1 << m)]
    robust = [[INF] * (n + 1) for _ in range(1 << m)]
    rounds = 0
    for groups in all_groups(n, edges):
        mask = sum(1 << edges.index(g) for g in groups if len(g) == 2)
        moves = sum(len(g) > 1 for g in groups)
        outcomes = list(new_covers(groups, edges))
        rounds += len(outcomes)
        # Allow any orientation and all abstract reverse moves for the lower
        # bound. Use only forward moves in the worst orientation for the upper.
        if min(outcomes) <= n:
            r = min(outcomes)
            possible[mask][r] = min(possible[mask][r], moves)
        if max(outcomes) <= n and moves == mask.bit_count():
            r = max(outcomes)
            robust[mask][r] = min(robust[mask][r], moves)
    expected = formula(n, edges)
    for mask in range(1 << m):
        for table in (possible, robust):
            for i in bits(mask):
                sub = table[mask ^ (1 << i)]
                table[mask] = [min(a, b) for a, b in zip(table[mask], sub)]
        assert at_most(possible[mask]) == expected(mask) == at_most(robust[mask]), (
            n,
            edges,
            mask,
        )
    return rounds


def graphs(n):
    pairs = list(combinations(range(n), 2))
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        edges = [pairs[i] for i in bits(mask)]
        if any(sum(v in e for e in edges) > 3 for v in range(n)):
            continue
        reached = {0}
        for _ in range(n):
            reached.update(v for e in edges if not reached.isdisjoint(e) for v in e)
        if len(reached) != n:
            continue
        for perm in permutations(range(n)):
            seen.add(sum(1 << pairs.index(key(perm[a], perm[b])) for a, b in edges))
        yield edges


def check_rounds(limit=5):
    chords = [(0, 2), (2, 4), (4, 0)]
    long = [(i, (i + 2) % 12) for i in range(0, 12, 2)] + [(0, 4), (4, 8), (8, 0)]
    total = 0
    for points in (
        finite_polygon(6, chords),
        finite_polygon(6, chords, True),
        finite_polygon(12, long),
    ):
        count, reverse, cost = real_case(points)
        total += count
        print(
            "Integer example:",
            len(points),
            "vertices,",
            reverse,
            "reverse options,",
            count,
            "rounds, optimum by path budget",
            cost,
        )
    assert total == 65 and cost[:4] == [INF, 2, 1, 0]
    types = assignments = marked = 0
    for n in range(1, limit + 1):
        for edges in graphs(n):
            assignments += abstract_case(n, edges)
            marked += 1 << len(edges)
            types += 1
    print(
        "Abstract graphs through order",
        limit,
        "types",
        types,
        "markings",
        marked,
        "round and port assignments",
        assignments,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_rounds(6)
