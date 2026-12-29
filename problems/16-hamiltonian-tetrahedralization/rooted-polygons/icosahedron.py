"""Exact supports, projected flips and dual paths for the small examples.

Run python3 -B icosahedron.py with Python 3.10 or newer.
All input triples give planar coordinates followed by height before the
projective map. Labels in the program start at zero.
"""

from fractions import Fraction
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Use Python without -O. The replay needs assertions.")


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def volume(points, face, j):
    a, b, c = (points[i] for i in face)
    return dot(cross(minus(b, a), minus(c, a)), minus(points[j], a))


def support(points, face):
    signs = [volume(points, face, j) for j in range(len(points)) if j not in face]
    assert any(signs)
    if min(signs) >= 0 or max(signs) <= 0:
        assert 0 not in signs  # A supporting triple spans a simplicial facet.
        return True
    return False


def area(raw, i, j, k):
    return cross(minus(raw[j], raw[i]), minus(raw[k], raw[i]))[2]


def edges(face):
    return set(combinations(sorted(face), 2))


def verify(raw, scale, faces, rim):
    """Check strict supports before and after stacking and return free edges."""
    n = len(raw)
    assert max(t[2] for t in raw) < scale
    points = [tuple(Fraction(scale * v, scale - t[2]) for v in t) for t in raw]
    stacked = points + [(0, 0, -scale)]
    outside = (faces - {rim}) | {frozenset((*e, n)) for e in edges(rim)}
    for hull, expected in ((points, faces), (stacked, outside)):
        actual = {frozenset(f) for f in combinations(range(len(hull)), 3)
                  if support(hull, f)}
        assert actual == expected
    for f in faces:
        j = next(i for i in range(n) if i not in f)
        sign = volume(stacked, f, n) * volume(stacked, f, j)
        assert sign != 0 and (sign < 0) == (f == rim)
    for t, v in zip(raw, points):
        assert tuple(scale * a / (scale + v[2]) for a in v[:2]) == t[:2]
    sides = set.union(*(edges(f) for f in faces))
    free = set()
    for i, j in sides - edges(rim):
        a, b = [next(iter(f - {i, j})) for f in faces if {i, j} <= f]
        assert area(raw, i, j, a) * area(raw, i, j, b) < 0
        if area(raw, a, b, i) * area(raw, a, b, j) < 0:
            free.add((i, j))
    return sides, free


def all_turns(rim, faces, cycles):
    """Each Hamiltonian dual cycle cuts at the rim to the required cone path."""
    turns = set()
    for order in cycles:
        assert set(order) == faces and len(order) == len(faces) and order[0] == rim
        assert all(len(a & b) == 2 for a, b in zip(order, order[1:] + order[:1]))
        turns.add(frozenset((order[1] & rim, order[-1] & rim)))
    assert turns == {frozenset(map(frozenset, pair)) for pair in combinations(edges(rim), 2)}


def icosahedron():
    rim = frozenset((0, 4, 10))
    faces = set()
    for i in range(5):
        j = (i + 1) % 5
        faces.update(map(frozenset, [
            (10, i, j), (i, i + 5, j), (j, i + 5, j + 5), (11, j + 5, i + 5),
        ]))
    sides, free = verify(icosahedron_raw, 54, faces, rim)
    assert len(sides) == 30 and all(sum(v in e for e in sides) == 5 for v in range(12))
    assert {frozenset(f) for f in combinations(range(12), 3) if edges(f) <= sides} == faces
    assert len(free) == 18 and free == {e for e in sides if rim.isdisjoint(e)}
    reach = {1}
    for _ in range(9):
        reach.update(*(set(e) for e in free if not reach.isdisjoint(e)))
    assert reach == set(range(12)) - rim
    bad = {f for f in faces if not edges(f) & free}
    assert bad == {t for t in faces if len(t & rim) >= 2} and len(bad) == 4
    print("Icosahedron verified. The 18 free edges connect the nine degree-five "
          "interior sites and miss the rim.")


def octahedron(i, j, k):
    # A, B, C, x, y, z are numbered 0, 1, 2, 3, 4, 5 in that order.
    raw = [(0, 0, 0), (70, 0, 0), (0, 70, 0),
           (20 + 2*i, 10 - 6*i, 1), (40 + 4*j, 20 + 2*j, 1),
           (10 - 6*k, 40 + 4*k, 1)]
    rim = frozenset((0, 1, 2))
    opposite = ((0, 4), (1, 5), (2, 3))
    faces = {frozenset(t) for t in product(*opposite)}
    sides, free = verify(raw, 2, faces, rim)
    assert sides == set(combinations(range(6), 2)) - set(opposite)
    for t in range(3):
        x = 3 + t
        y = 3 + (t + 1) % 3
        z = 3 + (t + 2) % 3
        s = (i, j, k)[t]
        assert (t, x) not in free
        assert (((t + 1) % 3, x) in free) == (s < 0)
        assert (tuple(sorted((x, z))) in free) == (s > 0)
        if s == 0:
            assert dot(minus(raw[t], raw[x]), minus(raw[y], raw[x])) < 0
    alignments = {t for t in combinations(range(6), 3) if not area(raw, *t)}
    assert alignments == {t for t, s in zip([(0, 3, 4), (1, 4, 5), (2, 3, 5)], (i, j, k))
                          if s == 0}
    bad = {t for t in faces if not edges(t) & free}
    unseen = bad.copy()
    components = 0
    while unseen:
        components += 1
        queue = [unseen.pop()]
        for a in queue:
            reached = {b for b in unseen if len(a & b) == 2}
            unseen -= reached
            queue.extend(reached)
    dual_edges = sum(len(a & b) == 2 for a, b in combinations(bad, 2))
    rank = dual_edges - len(bad) + components
    if not free:
        gray = ("000", "001", "011", "010", "110", "111", "101", "100")
        cycles = [[frozenset(pair[int(b)] for pair, b in zip(order, word))
                   for word in gray] for order in permutations(opposite)]
        all_turns(rim, faces, cycles)
    else:
        assert rank <= len(alignments)
        assert 2 * len(bad) + components <= 9 + len(alignments) + rank
    if (i, j, k) == (0, -1, -1):
        polygon = [(0, 1, 2), (0, 1, 3), (1, 3, 4), (3, 4, 5)]
        assert set(map(frozenset, polygon)) == bad
        assert (0, 5) in sides - set.union(*(edges(t) for t in polygon))
    labels = "ABCxyz"
    named_free = {frozenset(labels[v] for v in e) for e in free}
    return named_free, (len(alignments), len(bad), components, rank)


def ray(m):
    """Triangular rim with exactly m interior sites on a ray from C."""
    r = m + 1
    raw = [(0, 0, 0), (2*r, 0, 0), (r, r, 0)]
    raw += [(r, r-i, i*(r-i)) for i in range(1, r)]
    rim = frozenset((0, 1, 2))
    last = frozenset((0, 1, m+2))
    rows = [(frozenset((0, i+1, i+2)), frozenset((1, i+1, i+2)))
            for i in range(1, r)]
    left, right = map(list, zip(*rows))
    faces = {rim, last, *left, *right}
    _, free = verify(raw, r*r+1, faces, rim)
    assert not free
    cycles = [[rim, *left, last, *reversed(right)]]
    for turn in (0, 1):
        path = [rim, last]
        for index, pair in enumerate(reversed(rows)):
            path.extend(pair if index % 2 == turn else reversed(pair))
        cycles.append(path)
    all_turns(rim, faces, cycles)


icosahedron_raw = [
    (-33, 0, 0), (-9, 14, 45), (0, 17, 48), (9, 14, 45), (33, 0, 0),
    (-9, 8, 48), (-3, 12, 53), (3, 12, 53), (9, 8, 48), (0, 5, 45),
    (0, 33, 0), (0, 9, 53),
]
icosahedron()
octahedra = {params: octahedron(*params) for params in product((-1, 0, 1), repeat=3)}
print("All 27 octahedral projections, including the cube turns, verified.")
for m in range(1, 9):
    ray(m)
print("Every contact pair verified for the ray drawings with 1 to 8 interior sites.")
