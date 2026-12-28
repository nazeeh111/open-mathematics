"""Exact tests for the prescribed-pair extension, no external packages."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random
from sys import setrecursionlimit

if not __debug__:
    raise RuntimeError("Run without -O so that all verification checks are active.")


def tube(rows, width=5):
    def r(i, j):
        return 1 + width * i + j % width

    t = []
    for j in range(width):
        t.append((0, r(0, j), r(0, j + 1)))
        for i in range(rows - 1):
            t.append((r(i, j + 1), r(i, j), r(i + 1, j)))
            t.append((r(i + 1, j), r(i + 1, j + 1), r(i, j + 1)))
        t.append((1 + width * rows, r(rows - 1, j + 1), r(rows - 1, j)))
    return t


def edges(t):
    a, b, c = t
    return ((a, b), (b, c), (c, a))


def check_sphere(t, *, five=True):
    """Read an oriented triangular sphere and recover its links.

    Each directed edge has one incident face. Link walks and Euler
    characteristic check that the connected surface is a sphere. By
    default we also exclude separating triangles and quadrangles.
    """
    owner = {}
    neighbors = defaultdict(set)
    for i, f in enumerate(t):
        assert len(set(f)) == 3
        for a, b in edges(f):
            assert (a, b) not in owner
            owner[a, b] = i
            neighbors[a].add(b)
    n = len(neighbors)
    assert all((b, a) in owner for a, b in owner)
    assert len(set(map(frozenset, t))) == len(t)
    assert set(neighbors) == set(range(n)) and len(t) == 2 * n - 4
    assert len(dist(neighbors, [0])) == n
    star = []
    for v in range(n):
        u = min(neighbors[v])
        seen = []
        while u not in seen:
            seen.append(u)
            (u,) = set(t[owner[v, u]]) - {v, u}
        assert u == seen[0] and set(seen) == neighbors[v]
        star.append([owner[v, u] for u in seen])
    if not five:
        return owner, star, neighbors
    # Every simple 3-cycle is facial and every 4-cycle has a chord.
    for u in range(n):
        assert len(neighbors[u]) >= 5
        for a, b in combinations(neighbors[u], 2):
            if b in neighbors[a]:
                assert u in t[owner[a, b]] or u in t[owner[b, a]]
            else:
                assert (neighbors[a] & neighbors[b]) - {u} <= neighbors[u]
    return owner, star, neighbors


def dist(neighbors, seeds):
    q = deque(seeds)
    result = {i: 0 for i in seeds}
    while q:
        v = q.popleft()
        for u in neighbors[v]:
            if u not in result:
                result[u] = result[v] + 1
                q.append(u)
    return result


def subdivide(t, k):
    points = {}
    result = []
    for a, b, c in t:

        def v(i, j, a=a, b=b, c=c):
            key = tuple(
                sorted((x, n) for x, n in [(a, k - i - j), (b, i), (c, j)] if n)
            )
            return points.setdefault(key, len(points))

        for i in range(k):
            for j in range(k - i):
                result.append((v(i, j), v(i + 1, j), v(i, j + 1)))
                if i + j + 1 < k:
                    result.append((v(i + 1, j), v(i + 1, j + 1), v(i, j + 1)))
    return result


def flip(t, a, b):
    owner = {e: i for i, f in enumerate(t) for e in edges(f)}
    i, j = owner[a, b], owner[b, a]
    (c,) = set(t[i]) - {a, b}
    (d,) = set(t[j]) - {a, b}
    assert (c, d) not in owner
    t[i] = (a, d, c)
    t[j] = (b, c, d)


def match(rows, count):
    """Bipartite matching by shortest augmenting paths."""
    assert len(rows) == count
    links = [-1] * count
    mate = [-1] * count
    while True:
        q = deque(i for i, v in enumerate(links) if v < 0)
        if not q:
            return links
        level = [-1] * count
        for i in q:
            level[i] = 0
        first = count + 1
        while q:
            i = q.popleft()
            if level[i] >= first:
                continue
            for v in rows[i]:
                j = mate[v]
                if j < 0:
                    first = level[i] + 1
                elif level[j] < 0:
                    level[j] = level[i] + 1
                    q.append(j)
        if first > count:
            return None

        def extend(i, level=level, first=first):
            lvl = level[i]
            level[i] = -1
            for v in rows[i]:
                j = mate[v]
                if (j < 0 and lvl + 1 == first) or (
                    j >= 0 and level[j] == lvl + 1 and extend(j)
                ):
                    mate[v] = i
                    links[i] = v
                    return True
            return False

        number = 0
        for i, v in enumerate(links):
            if v < 0 and level[i] == 0:
                number += extend(i)
        assert number


def solve(t, F, prescribed, palettes, info=None):
    owner, star, _ = info or check_sphere(t)
    x, y, z = t[F]
    G = owner[x, z]
    ans = {z: (F, G), **prescribed}
    blocked = {f for pair in ans.values() for f in pair}
    assert len(blocked) == 2 * len(ans)
    R = set(range(len(t))) - blocked
    items = sorted(R)
    rows = [[] for f in items]
    keys = {f: i for i, f in enumerate(items)}
    sites = []
    for v, L in enumerate(star):
        if v in t[F] or v in ans:
            continue
        slots = palettes[v]
        assert len(slots) == len(L)
        assert 2 * max(Counter(slots).values()) < len(L)
        assert all(a != b for a, b in zip(slots, slots[1:] + slots[:1]))
        colors = {name: len(sites) + j for j, name in enumerate(sorted(set(slots)))}
        sites.extend([v] * len(colors))
        rows.extend([list(colors.values()) for _ in range(len(colors) - 2)])
        for f, name in zip(L, slots):
            if f in R:
                rows[keys[f]].append(colors[name])
    links = match(rows, len(sites))
    if links is None:
        return None
    assert sorted(links) == list(range(len(sites)))
    assert all(slot in row for slot, row in zip(links, rows))
    for f, slot in zip(items, links):
        v = sites[slot]
        ans[v] = ans.get(v, ()) + (f,)
    assert len(ans) == len(star) - 2 and set(ans) == set(range(len(star))) - {x, y}
    assert sorted(f for pair in ans.values() for f in pair) == list(range(len(t)))
    for v, (f, g) in ans.items():
        L = star[v]
        a, b = L.index(f), L.index(g)
        if v in prescribed or v == z:
            assert abs(a - b) in (1, len(L) - 1)
        else:
            assert palettes[v][a] != palettes[v][b]
    return ans


def det2(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def det3(a, b, c, d):
    x, y, z = ([p[i] - a[i] for i in range(3)] for p in (b, c, d))
    return sum(
        x[i] * (y[(i + 1) % 3] * z[(i + 2) % 3] - y[(i + 2) % 3] * z[(i + 1) % 3])
        for i in range(3)
    )


def check_icosa():
    # The twelve homogeneous rows in site order.
    projected = [
        (0, 33, 0),
        (33, 0, 0),
        (-33, 0, 0),
        (-9, 14, 45),
        (0, 17, 48),
        (9, 14, 45),
        (0, 5, 45),
        (-9, 8, 48),
        (-3, 12, 53),
        (3, 12, 53),
        (9, 8, 48),
        (0, 9, 53),
    ]
    points = [
        tuple(Fraction(54 * w, 54 - z) for w in (x, y, z)) for x, y, z in projected
    ]
    p = (0, 0, -54)
    t = tube(2)
    owner, star, nbr = check_sphere(t)
    for i, (a, b, c) in enumerate(t):

        def d(q, a=a, b=b, c=c):
            return det3(points[a], points[b], points[c], q)

        signs = {d(points[j]) > 0 for j in range(len(points)) if j not in (a, b, c)}
        assert len(signs) == 1 and all(
            d(points[j]) != 0 for j in range(len(points)) if j not in (a, b, c)
        )
        assert d(p) != 0 and ((d(p) > 0) in signs) == (i != 0)
    F = 0
    G = owner[0, 2]
    assert G == 4 and t[G] == (0, 2, 3)

    def usable(a, b):
        i, j = owner[a, b], owner[b, a]
        if 0 in (i, j):
            return False
        (c,) = set(t[i]) - {a, b}
        (d,) = set(t[j]) - {a, b}
        return (
            det2(projected[c], projected[d], projected[a])
            * det2(projected[c], projected[d], projected[b])
            < 0
        )

    assert not any(usable(*e) for e in edges(t[G]))
    # Site 3 is strictly interior to both triangles in Figure 3.
    for tip in (7, 4):
        areas = [
            det2(projected[a], projected[b], projected[3])
            for a, b in edges((0, 2, tip))
        ]
        assert min(areas) > 0 or max(areas) < 0
    assert dist(nbr, t[F])[8] == 2
    pair = (owner[8, 3], owner[3, 8])
    assert set(pair) == {6, 9} and set(star[3]) - {F, G, *pair} == {5, 8}
    palettes = {v: list(range(len(s))) for v, s in enumerate(star)}
    # The printed witness works when all labels at site 3 are distinct.
    witness = [
        (0, 4),
        (5, 8),
        (12, 13),
        (16, 17),
        (1, 2),
        (3, 7),
        (6, 9),
        (10, 14),
        (18, 19),
        (11, 15),
    ]
    assert sorted(f for pair_ in witness for f in pair_) == list(range(20))
    assert all(set(duo) <= set(star[v]) for v, duo in enumerate(witness, 2))
    assert set(witness[6]) == set(pair)
    assert solve(t, F, {8: pair}, palettes) is not None
    palettes[3][star[3].index(8)] = palettes[3][star[3].index(5)]
    assert solve(t, F, {8: pair}, palettes) is None
    good = []
    for c in sorted(nbr[8]):
        trial = (owner[8, c], owner[c, 8])
        if solve(t, F, {8: trial}, palettes):
            good.append(c)
    assert good == [4, 7, 9, 11]
    print(
        "icosahedron: exact supports and stacking verified, G blocked, fixed 8-3 impossible, feasible other spokes",
        good,
    )


def check_large():
    t = tube(6)
    flip(t, 11, 12)
    flip(t, 14, 15)
    check_sphere(t)
    t = subdivide(t, 6)
    info = check_sphere(t)
    owner, star, nbr = info
    B = [v for v, s in enumerate(star) if len(s) > 6]
    assert len(star) == 1082 and len(t) == 2160
    assert Counter(map(len, star)) == {5: 16, 6: 1062, 7: 4}
    F = 0
    d = dist(nbr, t[F])
    separation = min(
        [d[v] for v in B] + [dist(nbr, [b])[c] for b, c in combinations(B, 2)]
    )
    assert separation == 6
    assert sorted(d[b] for b in B) == [11, 11, 17, 17]
    random = Random(29)
    tests = 0
    for trial in range(6):
        labels = {}
        for v, L in enumerate(star):
            if len(L) == 6:
                labels[v] = [0, 1, 2, 0, 1, 2]
            if len(L) == 5:
                k = random.randrange(5)
                labels[v] = [(0, 1, 0, 1, 2)[(j + k) % 5] for j in range(5)]
        pres = {}
        for b in B:
            w = random.choice(sorted(nbr[b]))
            pres[b] = owner[b, w], owner[w, b]
        result = solve(t, F, pres, labels, info)
        assert result is not None
        for v, (a, b) in result.items():
            L = star[v]
            s = abs(L.index(a) - L.index(b))
            assert min(s, len(L) - s) <= 2
        tests += 1
    print(
        "subdivision:",
        len(star),
        "sites,",
        len(t),
        "triangles,",
        len(B),
        "exceptional sites, minimum distance",
        f"{separation},",
        tests,
        "independently checked short assignments",
    )


def check_single():
    """Test Hall in the worst allowed palettes at every ordinary site.

    Pack the 18 free faces into a mask. At a site meeting exactly two
    requests we pay two only if they are consecutive. With three or
    more a second label is forced. Minima are simultaneous because
    the palettes are local. For each mask, count each possible removed
    prescription at the exceptional site outside this mask.
    """
    t = tube(2)
    faces, star, _ = check_sphere(t)
    F = 0
    G = faces[0, 2]
    free = sorted(set(range(len(t))) - {F, G})
    bit = {f: 1 << i for i, f in enumerate(free)}
    rotations = [[bit.get(f, 0) for f in star[v]] for v in range(3, 12)]
    masks = [sum(row) for row in rotations]
    minima = []
    for row in rotations:
        cost = {0: 0}
        for size in range(1, 6):
            for subset in combinations([f for f in row if f], size):
                cost[sum(subset)] = min(size, 2)
        for i, f in enumerate(row):
            if f and row[i - 2]:
                cost[f + row[i - 2]] = 1
        minima.append(cost)
    prescriptions = sum(mask.bit_count() for mask in masks)
    count = 0
    least = len(t)
    for chosen in range(1 << len(free)):
        values = [cost[mask & chosen] for cost, mask in zip(minima, masks)]
        slack = sum(values) - chosen.bit_count()
        for mask, contribution in zip(masks, values):
            ways = (mask & ~chosen).bit_count()
            if ways:
                least = min(least, slack - contribution + int(bool(mask & chosen)))
                count += ways
    assert prescriptions == 44 and count == 44 * 2**17 and least == 0
    print("single face:", count, "worst-palette inequalities, minimum slack", least)


def check_thresholds():
    """Run all spoke choices with both distance bounds attained."""
    t = tube(9, width=10)
    owner, star, nbr = info = check_sphere(t)
    F = 0
    B = [31, 36, 91]  # v(4,0), v(4,5), and the bottom cap
    assert [dist(nbr, t[F])[b] for b in B] == [3, 4, 9]
    assert [dist(nbr, [a])[b] for a, b in combinations(B, 2)] == [5, 6, 6]
    base = {
        5: [0, 1, 0, 1, 2],
        6: [0, 1, 2, 0, 1, 2],
        10: [0, 1, 0, 2, 0, 3, 0, 4, 5, 6],
    }
    labels = {v: base[len(L)] for v, L in enumerate(star)}
    counts = []
    for marks in (B, B[:2]):
        count = 0
        for neighbors in product(*(sorted(nbr[v]) for v in marks)):
            fixed = {v: (owner[v, w], owner[w, v]) for v, w in zip(marks, neighbors)}
            result = solve(t, F, fixed, labels, info)
            assert result is not None and all(
                result[v] == pair for v, pair in fixed.items()
            )
            count += 1
        counts.append(count)
    assert counts == [360, 36]
    print("thresholds: all 360 triples of spokes and 36 pairs with a fourfold label")


if __name__ == "__main__":
    setrecursionlimit(100000)
    check_icosa()
    check_single()
    check_thresholds()
    check_large()
