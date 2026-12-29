"""Check the cost and direction of flips within internal groups. Python 3.10+."""

from ast import literal_eval
from itertools import combinations, pairwise

from exact import Geometry, read, surface

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

A, B, U, V, P, F = 0, 4, 1, 2, 26, 17
G = (90, -98, 109, -97, 109, -109, 89, -112, 99)
X = (U, *range(27, 36), V)


def instance():
    pts = literal_eval(read("coord-3.txt"))
    assert len(pts) == 27 and pts[P] == (0, 0, 20000)
    T, _ = surface()
    assert T[0] == {A, U, V} and T[2] == {B, U, V}
    m = 10**6
    q = [tuple(m * m * v for v in t) for t in pts]
    for i, h in enumerate(G, 1):
        q.append(
            tuple(
                ((10 - i) * u + i * v) * (m * m // 10)
                + m * i * (10 - i) * (u - p)
                + h * (u - a)
                for u, v, p, a in zip(pts[U], pts[V], pts[P], pts[A])
            )
        )
    geo = Geometry(q)
    ids = set(range(36))
    assert all(geo.det(*w) for w in combinations(ids, 4))
    faces = set(T) - {T[0], T[2]}
    faces.update(frozenset((s, u, v)) for s in (A, B) for u, v in pairwise(X))
    assert len(faces) == 66 and set().union(*faces) == ids - {P}
    for t in faces:
        (side,) = {geo.det(*t, i) > 0 for i in ids - t - {P}}
        assert ((geo.det(*t, P) > 0) != side) == (t == T[F])
    for s in (A, B):
        assert len({geo.det(P, i, j, s) > 0 for i, j in combinations(X, 2)}) == 1
    return geo


def circuits(geo, vertices):
    """One ordered pair of complementary fillings for each set of five sites."""
    for w in combinations(vertices, 5):
        parts = [set(), set()]
        for i in range(5):
            t = w[:i] + w[i + 1 :]
            parts[(-1) ** i * geo.det(*t) > 0].add(frozenset(t))
        u, v = sorted(parts, key=len)
        assert len(u) == 2 and len(v) == 3
        yield frozenset(u), frozenset(v)


def simulates(mesh, left, right):
    """Use four Hamiltonian paths and a pair of separate row paths."""
    cells = tuple(mesh)
    neighbors = [{i for i, t in enumerate(cells) if len(t & u) == 3} for u in cells]

    def owner(row, x):
        (i,) = (i for i, t in enumerate(cells) if {P, row, x} <= t)
        return i

    a, c = owner(A, left), owner(A, right)
    b, d = owner(B, left), owner(B, right)
    if {a, c} & {b, d}:
        return False

    def span(first, last, join=False):
        # To test two paths, concatenate them by a required directed step c -> b.
        links = [set(row) for row in neighbors]
        if join:
            links[c].add(b)
            links[b].add(c)

        def extend(i, unused):
            if i == last:
                return not unused
            choices = links[i] & unused
            if join:
                if i == c:
                    choices &= {b}
                else:
                    choices.discard(b)
            if len(unused) > 1:
                choices.discard(last)
            for j in choices:
                # If skipped, j would need two distinct neighbors still unused.
                if j != last and len(links[j] & unused) < 2:
                    return extend(j, unused - {j})
            return any(extend(j, unused - {j}) for j in choices)

        return extend(first, set(range(len(cells))) - {first})

    return span(a, d, True) and all(span(u, v) for u in (a, c) for v in (b, d))


def census(geo, chain, inverses, limit=None):
    cells = frozenset(
        frozenset((P, r, i, j)) for r in (A, B) for i, j in pairwise(chain)
    )
    moves = list(circuits(geo, (P, A, B, *chain)))
    if inverses:
        moves += [(y, x) for x, y in moves]
    seen = set()
    layer = {cells}
    levels = []
    while layer:
        wins = sum(simulates(m, chain[0], chain[-1]) for m in layer)
        levels.append((len(layer), wins))
        if wins or limit is not None and len(levels) > limit:
            break
        seen.update(layer)
        layer = {
            (m - x) | y for m in layer for x, y in moves if x <= m and m.isdisjoint(y)
        } - seen
    return levels


def main():
    geo = instance()
    # Every smaller internal even group extends to the whole eight-column interior.
    both = census(geo, X[1:10], True, 4)
    forward = census(geo, X[1:10], False, 6)
    assert both == [(1, 0), (7, 0), (28, 0), (85, 0), (228, 10)]
    assert forward == [(1, 0), (7, 0), (21, 0), (43, 0), (75, 0), (114, 0), (158, 1)]
    print("Interior, both directions", both)
    print("Interior, forward only", forward)

    # Forward search on four columns continues until no new state exists.
    for i in range(1, 6):
        chain = X[i : i + 5]
        both = census(geo, chain, True, 4)
        forward = census(geo, chain, False)
        first = i in (1, 3, 4)
        assert both == [
            (1, 0),
            (3, 0),
            (6, 0),
            (9 if first else 10, 0),
            (15 if first else 18, 2),
        ]
        sizes = [1, 3, 3, 3, 2, 2, 1] if first else [1, 3, 3, 4, 3, 2]
        assert forward == [(s, 0) for s in sizes]
        print("Four columns from site", i, both, forward)


if __name__ == "__main__":
    main()
