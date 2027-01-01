"""Exact sphere and traversal checks for the three-arm family.

All labels and all disk routings except PUNCTURE are taken from
open-mathematics 81338b27, problem 16, pentagons/patch.json.
D is the 41-triangle patch from catalogue record 792 of nonham44m4.pc.
Adaptation of Brendan D. McKay’s CC BY 4.0 data, obtained by taking the
spherical dual and deleting triangles 15, 24, 33. See the README for links.
No graph data, external solvers, or network calls are needed at runtime.
"""
from collections import Counter, defaultdict
from itertools import combinations, pairwise

from check import Block, I, O, Sphere, cyclic

LETTERS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqr'
TRIPLES = """
ABC ADB CBE ACF AGD BDH BIE CEJ CJF AFG DGK
DKH BHL BMI EIN JEN FJO GFO GPK HKQ LHQ BLM
IMR IRN JNS JSO GOT GUP KPQ LQV MLV MVR NRW
SNW TOS GTU PUV PVQ RVW SWX TSX UTX UXV VXW
""".split()
D = {j: tuple(map(LETTERS.index, t)) for j, t in zip(LETTERS, TRIPLES, strict=True)
     if j not in 'PYh'}
RIM = [13, 22, 18, 9, 4]
SIDES = [frozenset(e) for e in cyclic(RIM)]
ROUTES = [
    ('nrqpoiajbkldeVMUTcSKLFBEJRQZ', 'HIDACGNWfmgXO'),
    ('gXWfmrnoiZ', 'HCABEJDIQRajpqkbSKLFMUTcldeVNGO'),
    ('gXWfmrn', 'HCABEKSbjaRJDIQZiopqklcTLFMUdeVNGO'),
    ('gXWNVMFBADJEKLTUdefmrqklcSbjpon', 'ZiaRQIHCGO'),
    ('gXOGNWfmrqpjbkldeVMUTcSKLFBEJRaion', 'ZQIDACH'),
]
PUNCTURE = ('ZQIH', 'OGCADJRaionrmfedlkqpjbScTUMVNWXg')
PATCHES = [
    (0, 1, 2, 3, 4), (5, 6, 7, 8, 9), (10, 1, 0, 5, 6),
    (11, 4, 3, 12, 13), (11, 9, 8, 14, 15), (11, 4, 0, 5, 9),
    (16, 13, 12, 3, 17), (18, 15, 14, 8, 19), (11, 13, 16, 18, 15),
    (10, 17, 3, 2, 1), (10, 19, 8, 7, 6), (10, 17, 16, 18, 19),
]
TERMINAL = [None, 0, 3, 4, 0, 4, 3, 1, 0, 1, 0, 4]
THROUGH = [None, 3, 4, 4, None, 1, 3, 4, 0, 1, 4, 3]


def local():
    for r, paths in enumerate(ROUTES + [PUNCTURE]):
        active = {j for j, t in D.items() if r != 5 or 3 not in t}
        assert Counter(''.join(paths)) == Counter(active)
        for path in paths:
            assert all(len(set(D[x]) & set(D[y])) == 2 for x, y in pairwise(path))
        order = ''.join(str(next(i for i, e in enumerate(SIDES) if e <= set(D[j])))
                        for path in paths for j in (path[0], path[-1]))
        assert order == ('1234', '0234', '0134', '0124', '0123', '2340')[r]
    edges = Counter(frozenset(e) for tri in D.values() for e in cyclic(tri))
    assert len(edges) == 64 and set(edges.values()) == {1, 2}
    assert {e for e in edges if edges[e] == 1} == set(SIDES)
    deg = Counter(v for e in edges for v in e)
    assert [deg[i] for i in RIM] == [4, 5, 5, 5, 5]
    assert all(d in (5, 8) for i, d in deg.items() if i not in RIM)
    skel = Counter(frozenset(e) for row in PATCHES for e in cyclic(row))
    assert len(skel) == 30 and set(skel.values()) == {2}
    black = Counter(row[j] for row in PATCHES for j in (1, 4))
    assert len(black) == 8 and set(black.values()) == {3}
    assert len(set(black) - set(PATCHES[0])) == 6
    assert all(len(e & set(black)) <= 1 for e in skel)


def build_arm(sizes, i, hole):
    """Return local triangles, selected internal adjacencies and radial requests."""
    blocks = [Block(5, 5, 3 * s, 3 * s + 1) for s in sizes]
    f, edges, stubs, broad, free = [], [], [], [], []
    index = None
    rows = THROUGH if i == hole else TERMINAL
    for d in range(1, 12):
        phi = dict(zip(RIM, PATCHES[d], strict=True))
        for j in range(24):
            if j not in phi:
                phi[j] = 20 + 19 * (d - 1) + len(phi) - 5
        where = {}
        for j, t in D.items():
            where[j] = len(f)
            f.append(tuple(phi[x] for x in t))
        if rows[d] is None:
            index = phi[3]
            paths = PUNCTURE
        else:
            paths = ROUTES[rows[d]]
        for path in paths:
            edges.extend((where[x], where[y]) for x, y in pairwise(path))
            for j in (path[0], path[-1]):
                (side,) = [e for e in SIDES if e <= set(D[j])]
                if i != hole and d == 4 and side == SIDES[3]:
                    free.append(where[j])
                else:
                    stubs.append((where[j], frozenset(phi[t] for t in side)))
    assert len(f) == 451
    t = Sphere(5)
    t.a = [1, 2, 3, 4, 0]
    t.serial = 229
    if i == hole:
        t.add((0, 2, 0, 1, 2), [(I(0), I(1)), (O(0), O(1)), (I(2), I(3))])
        for j, b in enumerate(blocks):
            t.insert(b, b.even(0 if j else 2, int(j + 1 < len(blocks))),
                     rotation=4 if j else 2)
        t.alternate(0, 0)
    else:
        t.add((0, 2, 0, 1, 2), [(I(0), I(1)), (I(2), I(3)), (O(2), I(4))])
        for j, b in enumerate(blocks):
            a, z, cuts = b.odd()
            assert (a, z) == (4, 0)
            t.insert(b, cuts, rotation=4 if j else 2)
        t.alternate(0, -1 if i == (hole + 1) % 3 else 0, 1)
    offset = len(f) - 5
    f.extend(t.f[5:])
    for j in range(1, len(t.layers)):
        cyc, loc = t.layers[j], t.lookup[j]
        remove = {(loc[x], loc[y]) for x, y in t.cuts[j]}
        assert remove <= set(cyclic(cyc))
        for a, z in cyclic(cyc):
            if (a, z) not in remove:
                edges.append((a + offset, z + offset))
        for (label, _), z in loc.items():
            tri = t.f[z]
            side = frozenset(tri[:2] if label == 'I' else tri[1:])
            if any(z in e for e in remove):
                stubs.append((z + offset, side))
            if j < len(t.layers) - 1 and (j - 2) % 3 in (0, 1) and label == 'O':
                broad.append((j, side))
    # Core vertex numbers are 0 for the center, 1..3 for X_i, 4..6 for A_i.
    nxt = (i + 1) % 3
    phi = dict(zip(t.a, [4 + nxt, 1 + nxt, 0, 1 + i, 4 + i], strict=True))
    private = t.serial - 5
    assert private == 234 + sum(2 * b.m + 5 for b in blocks)
    phi.update((j, 7 + i * private + j) for j in range(private))
    assert len(phi) == t.serial

    def labels(side):
        return frozenset(phi[v] for v in side)

    return ([tuple(phi[y] for y in tri) for tri in f], edges,
            [(x, labels(e)) for x, e in stubs],
            [(j, labels(e)) for j, e in broad], free, phi.get(index))


def check_surface(f):
    """Connected oriented sphere with simple links, no separating triangles or squares."""
    inc = defaultdict(list)
    nbr = defaultdict(set)
    link = defaultdict(lambda: defaultdict(set))
    for i, tri in enumerate(f):
        a, b, c = tri
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            inc[frozenset((x, y))].append((i, x < y))
            nbr[x].add(y)
            nbr[y].add(x)
            link[z][x].add(y)
            link[z][y].add(x)
    assert len(nbr) - len(inc) + len(f) == 2
    assert all(len(p) == 2 for p in inc.values())
    use = {}
    stack = [(0, 0)]
    for i, orient in stack:
        if i in use:
            assert use[i] == orient
            continue
        use[i] = orient
        for e in cyclic(f[i]):
            (a, u), (b, v) = inc[frozenset(e)]
            stack.append((a ^ b ^ i, orient ^ u ^ v ^ 1))
    assert len(use) == len(f)
    triangles = set(map(frozenset, f))
    assert len(triangles) == len(f)
    for x, N in nbr.items():
        assert len(N) >= 5 and set(link[x]) == N
        seen, todo = set(), [min(N)]
        for y in todo:
            if y not in seen:
                seen.add(y)
                assert len(link[x][y]) == 2
                todo.extend(link[x][y])
        assert seen == N
        for y in N:
            common = N & nbr[y]
            assert len(common) == 2
            assert all(frozenset((x, y, z)) in triangles for z in common)
        for y, z in combinations(N, 2):
            if z not in nbr[y]:
                assert (nbr[y] & nbr[z]) - {x} <= N
    return {e: {i for i, _ in p} for e, p in inc.items()}, len(nbr)


def verify(sizes, hole, export=False):
    f, requests, planned, wide, free = [(4, 5, 6)], [], [], {}, []
    apex = None
    for i in range(3):
        a, links, stubs, rims, ends, x = build_arm(sizes, i, hole)
        t = len(f)
        f.extend(a)
        planned.extend((p + t, q + t) for p, q in links)
        requests.extend((p + t, e) for p, e in stubs)
        wide.update((e, (i, j)) for j, e in rims)
        free.extend(p + t for p in ends)
        if x is not None:
            assert apex is None
            apex = x
    assert len(free) == 2 and apex is not None
    inc, n = check_surface(f)
    assert n == 709 + sum(36 * s + 81 for s in sizes)
    assert len(wide) == 6 * sum(6 * s + 11 for s in sizes)
    wanted = {j for j, tri in enumerate(f) if apex not in tri}
    assert len(wanted) == len(f) - 5
    use = defaultdict(set)
    for a, e in requests:
        assert a in inc[e]
        b, = inc[e] - {a}
        planned.append((a, b))
    for a, b in planned:
        assert a in wanted and b in wanted
        assert len(set(f[a]) & set(f[b])) == 2
        use[a].add(b)
        use[b].add(a)
    assert set(use) == wanted
    assert all(len(use[x]) == 2 - int(x in free) for x in wanted)
    order, seen, node = [], set(), free[0]
    while node is not None:
        assert node not in seen
        order.append(node)
        seen.add(node)
        follow = use[node] - seen
        assert len(follow) <= 1
        node = next(iter(follow), None)
    assert seen == wanted and order[-1] == free[1]
    counts = Counter()
    for a, b in pairwise(order):
        e = frozenset(f[a]) & frozenset(f[b])
        assert len(e) == 2 and inc[e] == {a, b}
        if e in wide:
            counts[wide[e]] += 1
    result = tuple(counts[i, j + 3 * d] for i in range(3)
                   for d in range(len(sizes)) for j in (2, 3))
    assert all(counts[i, j + 3 * d] == (4 if i == hole else 2 * s + 1)
               for i in range(3) for d, s in enumerate(sizes) for j in (2, 3))
    assert max(result) == 2 * max(sizes) + 1
    assert sum(result) == sum(8 * s + 12 for s in sizes)
    if export:
        return f, apex, order, wide
    return n, len(order), result


if __name__ == '__main__':
    local()
    for sizes in ((2,), (3,), (8,), (30,), (2, 3, 5), (9, 2, 4, 6)):
        for hole in range(3):
            n, cells, loads = verify(sizes, hole)
            print(f'{n} sites, apex in arm {hole}, {cells} cells, loads {loads}')
