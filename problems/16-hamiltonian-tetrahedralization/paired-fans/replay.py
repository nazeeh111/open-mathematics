"""Independent checks of the paths and tetrahedra from pairs.py.

Run beside pairs.py with ordinary Python 3.10+ and assertions enabled.
Optional integer argument is the largest number of sides to enumerate.
"""
from collections import Counter
from itertools import combinations
from random import Random
from sys import argv
from pairs import construct, steps

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def check(m, matching, boundary=False):
    order = construct(m, matching, boundary=boundary)
    n = m + int(boundary)
    rim = set(range(n))
    poles = {-1, -2}
    cells = {x for x in order if isinstance(x, frozenset)}
    assert len(set(order)) == len(order) == len(cells) + len(matching)
    assert set(order) - cells == set(range(len(matching)))
    assert cells and all(len(c) == 4 and c <= rim | poles for c in cells)
    sides = [frozenset((i, (i+1) % n)) for i in range(m)]
    ports = [d | {p} for d in sides for p in (-1, -2)]
    expected = set(ports)
    if boundary:
        expected.update(frozenset(poles | {i}) for i in (0, m))
    counts = Counter(t - {i} for t in cells for i in t)
    assert {F for F, k in counts.items() if k == 1} == expected
    assert set(counts.values()) <= {1, 2}

    # Recognize the allowable axial fan or a common polygon triangulation.
    if all(poles <= t for t in cells):
        assert cells == {e | poles for e in sides}
    else:
        normal = cells.copy()
        if boundary:
            normal.remove(frozenset(poles | {0, m}))
        assert len(normal) == 2*(n-2)
        assert all(len(t & poles) == 1 for t in normal)
        triangles = {t - poles for t in normal}
        assert len(triangles) == n-2
        edges = set(tuple(e) for t in triangles for e in combinations(sorted(t), 2))
        assert len(edges) == 2*n-3
        for a, b in edges:
            for c, d in edges:
                assert not (a < c < b < d)

    for u, v in zip(order, order[1:]):
        if u in cells and v in cells:
            assert len(u & v) == 3
        else:
            assert (u in cells) != (v in cells)
    for i, pair in enumerate(matching):
        j = order.index(i)
        left = order[j-1] if j else None
        right = order[j+1] if j+1 < len(order) else None
        assert any((left is None or ports[x] <= left)
                   and (right is None or ports[y] <= right)
                   for x, y in [pair, pair[::-1]])
    return order


def all_matchings(items):
    if not items:
        yield ()
        return
    for rest in all_matchings(items[1:]):
        yield rest
    for j in range(1, len(items)):
        for rest in all_matchings(items[1:j]+items[j+1:]):
            yield ((items[0], items[j]),) + rest


def replay(n):
    for m in range(1, n+1):
        count = 0
        for q in all_matchings(tuple(range(2*m))):
            if m >= 3:
                check(m, q)
            check(m, q, True)
            count += 1
        print(m, "sides,", count, "partial matchings", flush=True)
    rng = Random(2916)
    for m in (7, 12, 19, 43, 74, 121):
        for _ in range(50):
            slots = list(range(2*m))
            rng.shuffle(slots)
            active = slots[:2*rng.randrange(m+1)]
            matching = list(zip(active[::2], active[1::2]))
            for boundary in (False, True):
                check(m, matching, boundary)
        print(m, "sides, 50 larger tests in both geometries", flush=True)
    print("branches", sorted(steps.items()))


if __name__ == "__main__":
    replay(int(argv[1]) if len(argv) > 1 else 5)
