"""Exact obstruction to the unchanged X table after a whole inner-disk repair."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations

# Spatial vertices are (x,y,1)/(250+h).  q is the origin.
DATA = (
    (170, 15, -105),
    (112, 59, -188),
    (112, 34, -200),
    (106, 25, -171),
    (71, 11, -87),
    (139, 29, -198),
    (38, 156, -57),
    (65, 110, -157),
    (23, 16, -73),
    (0, 0, 0),
    (200, 0, 0),
    (0, 200, 0),
)
N = tuple(range(12))
X, p, q = 5, 11, 12
v = {i: (a, b, 1, 250 + h) for i, (a, b, h) in enumerate(DATA)}
v[q] = (0, 0, 0, 1)


@cache
def det(t):
    rows = [v[i] for i in t]
    a, b, c, d = rows
    return sum(
        (-1) ** sum(i > j for i, j in combinations(u, 2))
        * a[u[0]]
        * b[u[1]]
        * c[u[2]]
        * d[u[3]]
        for u in permutations(range(4))
    )


def hull(vertices):
    out = set()
    for f in combinations(vertices, 3):
        vals = [det(f + (u,)) for u in vertices if u not in f]
        assert 0 not in vals, (f, vals)
        if min(vals) > 0 or max(vals) < 0:
            out.add(frozenset(f))
    return out


def sphere():
    expected = set()
    for j in range(5):
        r, s = j, (j + 1) % 5
        a, b = 6 + r, 6 + s
        expected.update(map(frozenset, [(X, r, s), (a, r, s), (a, b, s), (p, a, b)]))
    assert hull(N) == expected
    assert all(sum(i in t for t in expected) == 5 for i in N)
    F = frozenset((p, 9, 10))
    assert hull((*N, q)) == (expected - {F}) | {
        frozenset((q, *e)) for e in combinations(F, 2)
    }
    triangles = expected - {F, frozenset((4, 9, 10))}
    ring = set()
    outside = set()
    for t in triangles:
        (ring if X in t else outside).add(t | {q})
    assert len(ring) == 5 and len(outside) == 13
    return ring, outside


def signed(cell):
    t = sorted(cell)
    s = 1 if det(tuple(t)) > 0 else -1
    return {(cell - {u}, s * (-1) ** j) for j, u in enumerate(t)}


def candidates(original):
    """Every genuine filling uses the same oriented boundary.

    Require one occurrence per oriented face at most. Only one choice is
    made for the next unmatched oriented face, with all its owners tried.
    """
    sites = set().union(*original)
    parts = {frozenset(c): signed(frozenset(c)) for c in combinations(sites, 4)}
    byface = defaultdict(set)
    for t, F in parts.items():
        for pair in F:
            byface[pair].add(t)
    boundary = Counter()
    for t in original:
        for f, s in parts[t]:
            boundary[f] += s
    target = {(f, s) for f, s in boundary.items() if s}
    forbidden = {(f, -s) for f, s in target}
    results = set()

    def visit(required, used, chosen):
        if not required:
            results.add(frozenset(chosen))
            return
        options = [byface[pair] for pair in required]
        for t in min(options, key=len):
            if parts[t] & (forbidden | used):
                continue
            next_required = (required - parts[t]) | {
                (f, -s) for f, s in parts[t] - required
            }
            visit(next_required, used | parts[t], chosen | {t})

    visit(target, set(), set())
    return results


def profile(mesh):
    """All one- or two-path covers of the four labelled contacts."""
    cells = sorted(tuple(sorted(c)) for c in mesh)
    contacts = [(q, p, 10), (q, p, 9), (q, 4, 10), (q, 4, 9)]
    owners = []
    for f in contacts:
        (i,) = [j for j, c in enumerate(cells) if set(f) <= set(c)]
        owners.append(i)
    adj = [[j for j, b in enumerate(cells) if len(set(a) & set(b)) == 3] for a in cells]

    @cache
    def route(vertex, goal, mask):
        if vertex == goal:
            return mask == 0
        return any(
            route(x, goal, mask ^ (1 << x)) for x in adj[vertex] if mask >> x & 1
        )

    mask = (1 << len(cells)) - 1
    table = set()
    for i, j in combinations(range(4), 2):
        if route(owners[i], owners[j], mask ^ (1 << owners[i])):
            table.add(f"{i}{j}")

    def split(i, j, k, l):
        a, b, c, d = [owners[t] for t in (i, j, k, l)]

        def first(u, rest):
            if u == b:
                return rest >> c & 1 and route(c, d, rest ^ (1 << c))
            return any(
                first(x, rest ^ (1 << x))
                for x in adj[u]
                if rest >> x & 1 and x != c and x != d
            )

        return a not in (c, d) and first(a, mask ^ (1 << a))

    for w in ["0123", "0213", "0312"]:
        if split(*map(int, w)):
            table.add(w)
    return table


def neighbors(mesh):
    """Strict 2->3 flips. Tips pierce the common face by the alternating signs."""
    for a, b in combinations(mesh, 2):
        if len(a & b) != 3:
            continue
        five = sorted(a | b)
        minors = [
            (-1) ** j * det(tuple(u for u in five if u != t))
            for j, t in enumerate(five)
        ]
        tips = a ^ b
        if any(
            (minors[i] > 0) != (minors[five.index(next(iter(tips)))] > 0)
            for i, t in enumerate(five)
            if t in tips
        ):
            continue
        if any(
            (minors[i] > 0) == (minors[five.index(next(iter(tips)))] > 0)
            for i, t in enumerate(five)
            if t not in tips
        ):
            continue
        new = {(a | b) - {u} for u in a & b}
        yield (mesh - {a, b}) | new, (a, b)


def main():
    if not __debug__:
        raise RuntimeError("Run Python without optimization.")
    ring, outer = sphere()
    cand = candidates(ring)
    print("central signed candidates", len(cand))
    assert len(cand) == 4
    # The direct candidates give a superset sufficient for the negative.
    # Verify every one independently by a path of strict circuit flips.
    alphabet = sorted(set().union(*ring))
    moves = []
    for five in combinations(alphabet, 5):
        pos, neg = set(), set()
        for j, t in enumerate(five):
            face = tuple(u for u in five if u != t)
            (pos if (-1) ** j * det(face) > 0 else neg).add(frozenset(face))
        assert sorted((len(pos), len(neg))) == [2, 3]
        moves.extend([(pos, neg), (neg, pos)])
    reachable = [frozenset(ring)]
    for m in reachable:
        for a, b in moves:
            if a <= m and m.isdisjoint(b):
                z = (m - a) | b
                if z not in reachable:
                    reachable.append(z)
    assert set(reachable) == cand
    table = set()
    supplied = set()
    for m in cand:
        r = profile(m | outer)
        table |= r
        supplied.add((len(m), frozenset(r)))
        print("central cells", len(m), "profile", sorted(r))
    assert supplied == {
        (k, frozenset(v.split()))
        for k, v in [
            (5, "02 03 12 13 0213"),
            (6, "02 23 0123 0213"),
            (6, "02 03 12 13 23 0213"),
            (7, "03 13 23 0123 0213"),
        ]
    }
    print("union", sorted(table))
    assert table == {"02", "03", "12", "13", "23", "0123", "0213"}
    print("first off-region example")
    for m, (a, b) in neighbors(ring | outer):
        if a & b == {q, 2, 3} and (a in ring) != (b in ring) and "01" in profile(m):
            print(sorted(a), sorted(b))
            break
    else:
        raise AssertionError("no one-flip repair")


if __name__ == "__main__":
    main()
