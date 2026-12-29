"""Independent face, path, orientation and support checks for the examples."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

import graft as g
import regular


def triples(t):
    return combinations(t, 3)


def links(t):
    return combinations(t, 2)


def matching_table(adj):
    """Reproduce every entry in the seven-row proof by unused edges."""
    assert len(adj) == 17
    letters = "0123456789ABCDEFG"
    assert [i for i, s in enumerate(adj) if len(s) == 2] == [7, 13, 16]
    assert all(2 <= len(s) <= 3 for s in adj)

    def enumerate_unused(left):
        if not left:
            yield []
            return
        i = min(left)
        for j in sorted(left & adj[i]):
            for tail in enumerate_unused(left - {i, j}):
                yield [(i, j)] + tail

    table = []
    for unused in enumerate_unused(set(range(17)) - {7}):
        kept = [set(a) for a in adj]
        for i, j in unused:
            kept[i].remove(j)
            kept[j].remove(i)
        assert [i for i, s in enumerate(kept) if len(s) == 1] == [13, 16]
        assert all(1 <= len(s) <= 2 for s in kept)
        left = set(range(17)) - {13}
        at = 13
        while at != 16:
            at, = kept[at] & left
            left.remove(at)
        assert left
        cycle = [min(left)]
        left.remove(cycle[0])
        while left:
            cycle.append(min(kept[cycle[-1]] & left))
            left.remove(cycle[-1])
        assert cycle[0] in kept[cycle[-1]]
        code = " ".join(letters[i] + letters[j] for i, j in unused)
        table.append((code, "".join(letters[i] for i in cycle)))
    assert table == [
        ("01 23 45 6A 89 BC DE FG", "0BA912EF"),
        ("01 23 4D 56 89 AB CG EF", "3458"),
        ("01 2E 38 4D 56 9A BC FG", "1234589"),
        ("0B 12 38 4D 56 9A CG EF", "67CBA"),
        ("0B 19 23 4D 58 6A CG EF", "34567CBA98"),
        ("0F 12 34 56 89 AB CG DE", "019A67CB"),
        ("0F 19 2E 38 4D 56 AB CG", "01234589A67CB"),
    ]
    print("All seven unused matchings and leftover cycles checked")


def routes():
    """Enumerate increasing links, then search the labeled graph directly."""
    triangles = g.UP + g.LOW
    sides = {e for t in triangles for e in links(t)}
    assert all((i, i+1) in sides for i in range(9))

    def grow(prefix):
        v = prefix[-1]
        if v == 9:
            yield prefix
        for w in range(v+1, 10):
            if (v, w) in sides:
                yield from grow(prefix + [w])

    n = len(triangles)
    stats = Counter()
    for route in grow([0]):
        path = list(zip(route, route[1:]))
        adj = [set() for _ in range(n+len(path))]

        def connect(i, j):
            adj[i].add(j)
            adj[j].add(i)

        for e in sides:
            owners = [i for i, t in enumerate(triangles) if set(e) <= set(t)]
            assert 1 <= len(owners) <= 2
            if e in path:
                x = n+path.index(e)
                for i in owners:
                    connect(x, i)
            elif len(owners) == 2:
                connect(*owners)
        for i in range(n, len(adj)-1):
            connect(i, i+1)

        if route == [0, 1, 2, 3, 9]:
            matching_table(adj)
        elif path[-1] == (8, 9):
            assert all(len(adj[i]) == 2 and len(adj)-1 in adj[i] for i in (7, 12))
        else:
            assert route == [0, 9]

        @lru_cache(maxsize=None)
        def count(v, left):
            if v == len(adj)-1:
                return int(not left)
            return sum(count(w, left-{w}) for w in adj[v] & left)

        assert not count(n, frozenset(range(len(adj)))-{n})
        stats[len(path)] += 1
    assert [stats[n] for n in range(1, 10)] == [1, 1, 1, 2, 4, 4, 3, 2, 1]
    print("Through paths absent on all 19 links. Counts by length", sorted(stats.items()))


def one_block():
    """Recover signs directly on one block, with no large parameters."""
    f = [i*i for i in range(10)]
    y = list(map(g.local, range(10)))
    r = {e: F(g.delta(y, *e), g.delta(f, *e)) for e in triples(range(10))}
    assert min(x for x in r.values() if x > 0) > 3000
    assert max(x for x in r.values() if x <= 0) < -20
    assert all(0 < abs(y[i-1]-2*y[i]+y[i+1]) < 3*10**6 for i in range(1, 9))
    assert all(r[t] > 1 for t in g.UP) and all(r[t] < 0 for t in g.LOW)
    for T in (g.UP, g.LOW):
        for t in T:
            i, j, k = t
            for u in T:
                if (u[0], u[2]) in [(i, j), (j, k)]:
                    assert abs(r[u])-abs(r[t]) > 100
    for t in ((0, 1, 2), (1, 2, 3), (2, 3, 9)):
        assert r[t] > 0
    P = {i: (1, i, f[i], y[i]) for i in range(10)}
    assert all(g.det(P, t) for t in combinations(range(10), 4))
    print("One block, all 120 ratios and 210 four-site determinants checked")


def support(P, k, flat):
    T = g.triangles(k)
    roots = list(range(0, 36*k+1, 36))
    for t in T:
        extra = (set(roots) if flat and set(t) <= set(roots) else set())
        sign = set()
        for u in set(P) - set(t):
            value = g.det(P, t+(u,))
            if u in extra:
                assert not value
            else:
                assert value
                sign.add(value > 0)
        assert len(sign) == 1
    edges = Counter(e for t in T for e in links(t))
    assert set(edges.values()) == {2}
    assert all((i, i+1) in edges for i in range(36*k))

    # Compare every finite direction pair at the poles.
    signs = set()
    for i, j in links(range(36*k+1)):
        v = g.det(P, (g.A, g.B, i, j))
        assert v
        signs.add(v > 0)
    assert len(signs) == 1

    # The rows at the poles are the two basis vectors in the Y,Z slots.
    # The last two determinants of a triple reduce to opposite signed
    # second differences after division by the common positive scale.
    f, _ = g.heights(k)
    scale = P[0][0]
    assert all(P[i][0] == scale and P[i][1] == i*scale and
               P[i][2]+P[i][3] == scale*f[i] for i in range(36*k+1))
    assert all(g.delta(f, i-1, i, i+1) > 0 for i in range(1, 36*k))
    y = [P[i][2] for i in range(36*k+1)]
    if k <= 4:
        for t in triples(range(36*k+1)):
            d = g.delta(y, *t)
            assert d*(d-scale*g.delta(f, *t)) > 0


def incidence(P, T, cells):
    """Signed boundary test. All local changes are also checked by circuits."""
    owners = defaultdict(list)
    for c in cells:
        assert len(set(c)) == 4 and tuple(sorted(c)) == c
        sign = g.det(P, c)
        assert sign
        for j in range(4):
            owners[c[:j]+c[j+1:]].append((-1)**j * sign)
    assert set(t for t, L in owners.items() if len(L) == 1) == set(T)
    for t, L in owners.items():
        if len(L) == 2:
            assert L[0]*L[1] < 0
        else:
            assert len(L) == 1
            # The fourth vertex is on the hull's interior side of this face.
            q = next(g.det(P, (i,)+t) for i in P if i not in t and g.det(P, (i,)+t))
            assert q*L[0] > 0


def all_subsets(P, k, T, original, pairs):
    """Reconstruct the full cube in the small examples, including unused flips."""
    groups = []
    for j in range(k):
        start = 36*j
        marked = set()
        for i in range(4):
            marked.update(g.shifted(t, start + 9*i) for t in g.UP + g.LOW)
        marked.update(g.shifted(t, start) for t in
                      ((0, 9, 18), (18, 27, 36), (0, 18, 36)))
        assert len(marked) == 55 and marked <= set(T)
        groups.append(marked)
    for mask in range(1 << k):
        cells = original.copy()
        flipped = {j for j in range(k) if (mask >> j) & 1}
        for j in flipped:
            t, u = pairs[j]
            cells.remove(t)
            cells.remove(u)
            cells.update(g.change(P, t, u))
        incidence(P, T, cells)
        missed = [t for t in cells if t[0] >= 0]
        assert len(missed) == len(flipped)
        exposed = {e for t in missed for e in triples(t)}
        assert {j for j, faces in enumerate(groups) if faces & exposed} == flipped


def negative_tests():
    """Deliberate errors to check that the replay rejects broken inputs."""
    P = g.rows(4, True)
    boundary = g.triangles(4)
    cells = g.full(4)
    broken = dict(P)
    broken[1] = P[2]
    for test in (lambda: support(broken, 4, True),
                 lambda: incidence(P, boundary, cells - {g.leaf()[0]}),
                 lambda: g.change(P, g.leaf()[0], g.leaf()[8])):
        try:
            test()
        except AssertionError:
            continue
        raise AssertionError("corrupt input accepted")
    print("Rejected a repeated site, a missing cell and a spurious exchange")


def run(k, flat):
    P = g.rows(k, flat)
    T = g.triangles(k)
    support(P, k, flat)
    original = g.full(k)
    incidence(P, T, original)
    all_pairs = regular.verify(k, flat, P)
    if k <= 5:
        all_subsets(P, k, T, original, all_pairs)
    legal = {frozenset(m) for m in all_pairs}
    counts = []
    for h in range(k-1):
        cover, moves = g.paths(P, k, h)
        assert len(moves) == h and all(frozenset(m) in legal for m in moves)
        cells = original.copy()
        for left, right in moves:
            cells.remove(left)
            cells.remove(right)
            cells.update(g.change(P, left, right))
        assert len(cells) == 92*k-1+h and sum(min(t) >= 0 for t in cells) == h
        incidence(P, T, cells)
        assert len(cover) == g.optimum(k, h)
        assert Counter(t for seq in cover for t in seq) == Counter(cells)
        for seq in cover:
            assert seq
            assert all(len(set(t) & set(u)) == 3 for t, u in zip(seq, seq[1:]))
        counts.append(len(cover))
    print("groups", k, "flat", flat, "vertices", len(P),
          "original cells", len(original), "paths by budget", counts, flush=True)


if __name__ == "__main__":
    one_block()
    routes()
    negative_tests()
    for gsize in (4, 5, 7, 8):
        for polygonal in (False, True):
            run(gsize, polygonal)
