"""Exact threshold for the minimum number of lost cone tetrahedra. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Rotation record 36070 of order 48, opened at node 17. Site 26 is p.
Q = (
    (1703, 8044, -8734),
    (2574, 8527, -11800),
    (1737, 6256, -8772),
    (2327, 9356, -10768),
    (5141, 10846, -20000),
    (838, 6769, -5266),
    (1225, 9063, -6485),
    (0, 0, 0),
    (1767, 10044, -7981),
    (10000, 0, 0),
    (0, 10000, 0),
    (1784, 10305, -7303),
    (8544, 3100, -4506),
    (2402, 10419, -9476),
    (4413, 9468, -11307),
    (6871, 4286, -2997),
    (5288, 5358, -1613),
    (1359, 10246, -5392),
    (2753, 10472, -10739),
    (1207, 10173, -4301),
    (5591, 6385, -5327),
    (4136, 7018, -2989),
    (1247, 10220, -4803),
    (1947, 10342, -7607),
    (2219, 10379, -8558),
    (3327, 8353, -4572),
)
F, p = 17, 26


def sphere(rows):
    (data,) = (
        list(map(int, s.split()))[2:] for s in rows if s.split()[:2] == ["36070", "48"]
    )
    assert len(data) == 3 * 48
    G = [data[i : i + 3] for i in range(0, len(data), 3)]
    site = {}
    for i, row in enumerate(G):
        for j in row:
            if (i, j) in site:
                continue
            x = len(set(site.values()))
            a, b = i, j
            while (a, b) not in site:
                site[a, b] = x
                a, b = b, G[b][(G[b].index(a) + 1) % 3]
            assert (a, b) == (i, j)
    T = [tuple(sorted(site[i, j] for j in row)) for i, row in enumerate(G)]
    assert set(site.values()) == set(range(p)) and len(set(T)) == 48
    for i, t in enumerate(T):
        assert {j for j, u in enumerate(T) if len(set(t) & set(u)) == 2} == set(G[i])
    return T


def det(P, t):
    """Six times the oriented volume, in vertex order t."""
    (x, y, z), (a, b, c), (d, e, f), (u, v, w) = (P[i] for i in t)
    return (
        ((a - x) * (e - y) - (b - y) * (d - x)) * (w - z)
        + ((b - y) * (f - z) - (c - z) * (e - y)) * (u - x)
        + ((c - z) * (d - x) - (a - x) * (f - z)) * (v - y)
    )


def geometry(T, vol):
    for i, t in enumerate(T):
        (s,) = {vol((*t, j)) > 0 for j in range(p) if j not in t}
        assert (vol((*t, p)) > 0) == (s ^ (i == F))


def skin(cells):
    count = Counter(f for t in cells for f in combinations(t, 3))
    return {f: n for f, n in count.items() if n != 2}


def replacements(cavity, old, det):
    """All nonoriginal cell sets passing the necessary incidence and volume tests."""
    vertices = sorted(set().union(*cavity))
    boundary = skin(cavity)
    pool = [t for t in combinations(vertices, 4) if t not in old]
    vol = [abs(det(t)) for t in pool]

    def extend(start, remaining, chosen):
        if remaining == 0:
            if skin(chosen) == boundary:
                yield chosen
            return
        for i in range(start, len(pool)):
            if vol[i] <= remaining:
                yield from extend(i + 1, remaining - vol[i], chosen + (pool[i],))

    yield from extend(0, sum(abs(det(t)) for t in cavity), ())


def hamilton(N, a, b):
    if a == b:
        return False
    target = 1 << b

    def extend(i, left):
        if left == target:
            return bool(N[i] & target)
        if not N[b] & left:
            return False
        choices = N[i] & left & ~target
        scan = choices
        while scan:
            v = scan & -scan
            j = v.bit_length() - 1
            # A nonterminal with fewer than two future neighbors must follow i.
            if (N[j] & left).bit_count() < 2:
                return extend(j, left ^ v)
            scan ^= v
        while choices:
            v = choices & -choices
            if extend(v.bit_length() - 1, left ^ v):
                return True
            choices ^= v
        return False

    return extend(a, ((1 << len(N)) - 1) ^ (1 << a))


@cache
def turns(mesh, marks):
    """Build the dual from shared triangles and count supported contact pairs."""
    N = [0] * len(mesh)
    owner = {}
    for i, t in enumerate(mesh):
        for f in combinations(t, 3):
            if f in owner:
                j = owner[f]
                N[i] |= 1 << j
                N[j] |= 1 << i
            else:
                owner[f] = i
    ends = [owner[f] for f in marks]
    return sum(hamilton(N, a, b) for a, b in combinations(ends, 2))


def flip(mesh, a, b, vol):
    assert a in mesh and b in mesh
    u, v, w = sorted(set(a) & set(b))
    (x,) = set(a) - set(b)
    (y,) = set(b) - set(a)
    assert vol((u, v, w, x)) * vol((u, v, w, y)) < 0
    cells = ((x, y, u, v), (x, y, v, w), (x, y, w, u))
    # The line through x,y meets the relative interior of uvw.
    signs = [vol(t) for t in cells]
    assert min(signs) > 0 or max(signs) < 0
    return tuple(t for t in mesh if t not in (a, b)) + tuple(
        tuple(sorted(t)) for t in cells
    )


def census(old, marks, vol, size):
    counts = [0] * 4
    cavities = 0
    for C in combinations(old, size):
        # Connectivity criterion for at most three old cells.
        if sum(len(set(a) & set(b)) == 3 for a, b in combinations(C, 2)) < size - 1:
            continue
        cavities += 1
        outside = tuple(t for t in old if t not in C)
        for R in replacements(C, old, vol):
            counts[turns(outside + R, marks)] += 1
    print(
        f"At {vol.__name__} endpoint, {cavities} cavities of size {size} give {counts}",
        flush=True,
    )
    return cavities, counts


def verify(triangles):
    """Use zero-based triangle order and the dart-walk site numbering."""
    T = [tuple(sorted(t)) for t in triangles]
    assert len(T) == len(set(T)) == 48 and T[F] == (7, 9, 10)
    A = Q + ((1000, 1874, 1),)
    B = Q + ((1000, 1875, 1),)

    def left(t):
        return det(A, t)

    def right(t):
        return det(B, t)

    geometry(T, left)
    geometry(T, right)
    cross = {}
    for t in combinations(range(p + 1), 4):
        a, b = left(t), right(t)
        assert a and b
        if a * b < 0:
            cross[t] = Fraction(a, a - b)
    assert cross == {(7, 12, 15, p): Fraction(1634296, 2677179)}
    print("Only sign change", cross, flush=True)
    marks = tuple(e + (p,) for e in combinations(T[F], 2))
    cone = [t + (p,) for t in T]
    old = tuple(t for i, t in enumerate(cone) if i != F)
    assert not set(old).intersection(cross) and turns(old, marks) == 0
    assert census(old, marks, left, 2) == (69, [0, 11, 30, 0])
    assert census(old, marks, left, 3) == (135, [0, 6, 52, 0])
    assert census(old, marks, right, 2) == (69, [0, 11, 30, 0])
    assert census(old, marks, right, 3) == (135, [0, 6, 52, 1])
    # At the transition the proposed second flip of the
    # three-loss path would introduce a zero-volume cell.
    tau = cross[7, 12, 15, p]
    points = Q + ((1000, 1874 + tau, 1),)

    def wall(t):
        return det(points, t)

    partial = flip(old, cone[11], cone[16], wall)
    a, b = (7, 9, 12, p), cone[21]
    assert a in partial and b in partial
    assert wall((7, 12, 15, p)) == 0
    for r, s in ((a, b), (b, a)):
        try:
            flip(partial, r, s, wall)
        except AssertionError:
            continue
        raise AssertionError("Accepted a degenerate flip at the threshold")
    print("The flat flip was rejected in both orders.")
    four = flip(old, cone[0], cone[1], left)
    four = flip(four, cone[19], cone[25], left)
    assert not set(four).intersection(cross)
    assert len(set(old) - set(four)) == 4 and turns(four, marks) == 3
    three = flip(old, cone[11], cone[16], right)
    three = flip(three, (7, 9, 12, p), cone[21], right)
    assert len(set(old) - set(three)) == 3 and turns(three, marks) == 3
    print("Both positive witnesses support all three pairs.")


if __name__ == "__main__":
    if len(argv) != 2:
        raise SystemExit("Run python3 old_loss.py path/to/ladders/catalogue.txt")
    verify(sphere(Path(argv[1]).read_text(encoding="ascii").splitlines()))
