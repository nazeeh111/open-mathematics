"""Sharp exchange counts for the binary-tree examples.

The upper bound uses two-colorings of a disk and a free spoke at each interior site.
The negative test below also performs direct path search on every mesh
obtained by one strict exchange from the indicated cone. It tests only
the indicated cone and its neighbors.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, pairwise

from branching import (ALL, APEX, LEAF, OPEN, block, geometry, images, join,
                       key, sides, transfer)


POINTS = (
    (-321, -119, 471), (173, 0, 173),
    (-381, 277, 471), (108, 418, 471), (-26, 104, 453), (118, 60, 329),
    (117, 58, 328), (-114, -111, 340), (-8, -113, 200), (-174, -126, 215),
    (0, 0, 0), (130, 400, 421), (103, 254, 450), (103, 239, 444),
    (166, 4, 192), (32, -45, 297), (28, -50, 292), (37, -115, 121),
)
SIDES = defaultdict(list)
for k, face in enumerate(LEAF):
    for e in sides(face):
        SIDES[e].append(k)
INNER = {e: frozenset(pair) for e, pair in SIDES.items() if len(pair) == 2}
ADJACENT = set(INNER.values())
SPOKES = {v: [e for e in SIDES if v in e] for v in set().union(*LEAF) - set(OPEN)}


def alternatives():
    """Find the request for each usable local cover with at most two gaps."""
    bit = {v: 1 << i for i, v in enumerate(sorted(set().union(*LEAF)))}
    marks = {key((x, OPEN[(i + 1) % 5])): (0, i) for i, x in enumerate(OPEN)}
    face_bits = [sum(bit[x] for x in t) for t in LEAF]
    edges = []
    for (u, v), pair in SIDES.items():
        a = pair[0]
        b = pair[1] if len(pair) == 2 else marks[u, v]
        edges.append((bit[u], bit[v], a, b))
    raw = defaultdict(set)
    for m in range(0, 1 << len(bit), 2):
        missing = []
        for i, z in enumerate(face_bits):
            if (m & z) in (0, z):
                missing.append(i)
                if len(missing) > 2:
                    break
        gap = frozenset(missing)
        if len(gap) > 2 or gap in ADJACENT:
            continue
        links = [(i, j) for u, v, i, j in edges if bool(m & u) != bool(m & v)]
        ends = sorted(j[1] for i, j in links if isinstance(j, tuple))
        value = join(links, ends, (), len(LEAF) - len(gap))
        if value is not None:
            word, _ = value
            raw[word].add(gap)
    assert set(raw) == ALL
    return {w: [g for g in alts if not any(a < g for a in alts)]
            for w, alts in raw.items()}


# Singletons are separate alternatives. A pair is one simultaneous alternative.
# For each member of a pair, the listed singletons together with that member
# touch every spoke of the corresponding site.
WITNESSES = [
    ("02 0234", (2, 3, 7), (), (4,)),
    ("0124", (3, 6, 7), (), (4,)),
    ("0312 0413", (2, 6, 8), (), (4,)),
    ("1423", (3, 6, 8), (), (4,)),
    ("24", (6, 7, 11), (), (5,)),
    ("03", (7, 8), (2, 13), (4, 13)),
    ("13", (2, 6, 14, 18), (8, 26), (4, 0)),
    ("14", (11, 12), (6, 17), (5, 14)),
]


def upper():
    rows = alternatives()
    raw = {w for w, alts in rows.items() if frozenset() in alts}
    assert len(raw) == 10
    single = set(raw)
    done = set(raw)
    for words, singles, pair, sites in WITNESSES:
        assert len(sites) == (2 if pair else 1)
        for w in words.split():
            assert w not in done
            assert all(frozenset([i]) in rows[w] for i in singles)
            if pair:
                assert frozenset(pair) in rows[w] and frozenset(pair) not in ADJACENT
            else:
                single.add(w)
            done.add(w)
        for j, v in enumerate(sites):
            available = set(singles) | ({pair[j]} if pair else set())
            assert len(SPOKES[v]) >= 5
            assert all(INNER[e] & available for e in SPOKES[v])
    assert done == ALL and ALL - single == {"03", "13", "14"}
    assert images(raw) == {frozenset(raw)}
    # One child suffices for every orientation. No other cell has to change.
    for left in images(single):
        assert transfer(left, raw) == transfer(raw, left) == ALL
    print("Leaf guarantees with zero, one or two exchanges", len(raw), len(single), len(done))
    print("Single-exchange child, choices of orientation and side", 2*len(images(single)))
    return rows["03"]


def check_cells(cells, det, volume):
    assert len(cells) == len(set(cells))
    assert set().union(*cells) == set(range(18))
    assert all(len(c) == 4 for c in cells)
    vols = [abs(det(*c)) for c in cells]
    assert min(vols) > 0 and sum(vols) == volume
    inc = defaultdict(list)
    for c in cells:
        for v in c:
            inc[key(c - {v})].append(v)
    assert {t for t in inc if len(inc[t]) == 1} == set(map(key, block()))
    for t, vs in inc.items():
        if len(vs) != 1:
            u, v = vs
            assert det(*t, u) * det(*t, v) < 0


def passage(cells):
    """Decide 03 directly by dynamic programming on the unused cells."""
    def owner(i):
        contact = {APEX, OPEN[i], OPEN[(i + 1) % 5]}
        u, = (j for j, t in enumerate(cells) if contact <= t)
        return u

    start, end = owner(0), owner(3)
    adj = [[j for j, other in enumerate(cells) if len(t & other) == 3] for t in cells]

    @cache
    def travel(i, unused):
        if i == end:
            return () if unused == 0 else None
        for j in adj[i]:
            if (unused >> j) & 1:
                rest = travel(j, unused ^ (1 << j))
                if rest is not None:
                    return (j, *rest)
        return None

    order = travel(start, ((1 << len(cells)) - 1) ^ (1 << start))
    travel.cache_clear()
    if order is not None:
        order = start, *order
        assert set(order) == set(range(len(cells)))
        assert len(order) == len(cells) and order[-1] == end
        assert all(len(cells[i] & cells[j]) == 3 for i, j in pairwise(order))
    return order


def lower(alts):
    """Check general position, the exact set of flips, and the two bounds."""
    det, volume = geometry(POINTS, list(block()))
    assert min(abs(det(*t)) for t in combinations(range(18), 4)) == 28
    # The only interior edges are apex-to-interior spokes, all of valence >= 5.
    assert min(map(len, SPOKES.values())) == 5
    original = [frozenset((APEX, *t)) for t in LEAF]
    exchanges = {}
    for (a, b), pair in INNER.items():
        i, j = sorted(pair)
        c, = original[i] - original[j]
        d, = original[j] - original[i]
        assert det(APEX, a, b, c) * det(APEX, a, b, d) < 0
        z = [det(c, d, x, y) for x, y in [(APEX, a), (a, b), (b, APEX)]]
        if min(z) > 0 or max(z) < 0:
            exchanges[pair] = [frozenset((c, d, u, v))
                               for u, v in combinations((APEX, a, b), 2)]

    def mesh(*moves):
        used = set().union(*moves)
        assert len(used) == 2*len(moves)
        cells = [t for i, t in enumerate(original) if i not in used]
        cells += [t for move in moves for t in exchanges[move]]
        check_cells(cells, det, volume)
        return cells

    assert len(INNER) == 38 and len(exchanges) == 15
    singletons = {next(iter(s)) for s in alts if len(s) == 1}
    assert singletons == {1, 7, 8, 11, 16, 19, 20, 26}
    assert len([e for e in INNER.values() if e & singletons]) == 19
    assert not any(e & singletons for e in exchanges)
    assert passage(mesh()) is None
    for move in exchanges:
        assert passage(mesh(move)) is None
    for a, b in combinations(exchanges, 2):
        if not a & b and passage(mesh(a, b)) is not None:
            print("03 requires two exchanges. Initial cone and", len(exchanges),
                  "neighbors excluded. Successful changes", key(a), key(b))
            print("Six times volume", volume)
            return
    raise AssertionError("No witness for two disjoint exchanges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    lower(upper())
