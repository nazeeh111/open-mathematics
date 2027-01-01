"""A five-connected example with four blue triangles and four quadrilateral facets."""

from itertools import combinations, pairwise
from math import comb


def turn(v, i, z):
    x, y = v
    for _ in range(i):
        x, y = -y, x
    return x, y, z


def construct():
    P = {"p": (0, 0, 102), "h": (0, 0, -60)}
    green = [(21, 4), (18, 12), (12, 18), (4, 21)]
    red = [(21, 0), (19, 8), (15, 15), (8, 19)]
    S = []
    for i in range(4):
        x, y = f"x{i}", f"y{i}"
        P[x] = turn((7, 4), i, -40)
        P[y] = turn((4, 7), i, -40)

        def r(j, i=i):
            return f"r{(4 * i + j) % 16}"

        def g(j, i=i):
            return f"g{(4 * i + j) % 16}"

        for j in range(4):
            P[r(j)] = turn(red[j], i, 0)
            P[g(j)] = turn(green[j], i, 45)
            S.extend(
                [
                    ("p", g(j), g(j + 1)),
                    (g(j), g(j + 1), r(j + 1)),
                    (g(j), r(j), r(j + 1)),
                    (x if j < 2 else y, r(j), r(j + 1)),
                ]
            )
        S.extend([(x, y, r(2)), ("h", x, r(0)), ("h", y, r(4)), ("h", x, y)])
    return P, S


def determinant(a, b, c, d):
    u, v, w = [[v - x for v, x in zip(p, a)] for p in (b, c, d)]
    return sum(u[i] * (v[i - 2] * w[i - 1] - v[i - 1] * w[i - 2]) for i in range(3))


def hull(P):
    faces = set()
    for a, b, c in combinations(P.values(), 3):
        # Compute the supporting form once for all other points.
        x, y, z = [q - t for q, t in zip(b, a)]
        u, v, w = [q - t for q, t in zip(c, a)]
        l, m, n = y * w - z * v, z * u - x * w, x * v - y * u
        h = l * a[0] + m * a[1] + n * a[2]
        values = {k: l * s + m * t + n * r - h for k, (s, t, r) in P.items()}
        assert any(values.values())
        if min(values.values()) < 0 < max(values.values()):
            continue
        faces.add(frozenset(k for k, val in values.items() if val == 0))
    return faces


def check_connectivity(V, edges):
    bit = {v: 1 << j for j, v in enumerate(V)}
    near = [sum(bit[z] for z in V if {z, v} in edges) for v in V]
    deletions = 0
    for gone in combinations(bit.values(), 4):
        all_left = (1 << len(V)) - 1 - sum(gone)
        found = queue = all_left & -all_left
        while queue:
            t = queue & -queue
            nxt = near[t.bit_length() - 1] & all_left & ~found
            queue = (queue ^ t) | nxt
            found |= nxt
        assert found == all_left
        deletions += 1
    assert deletions == comb(len(V), 4)
    print("All four-vertex deletions", deletions)


def check():
    P, S = construct()
    F = hull(P)
    quads = {
        frozenset(("h", f"x{i}", f"r{4 * i}", f"y{(i - 1) % 4}")) for i in range(4)
    }
    plain = {frozenset(t) for i, t in enumerate(S) if i % 20 not in (17, 18)}
    assert len(P) == 42 and len(plain) == 72 and F == plain | quads
    edges = {f & g for f, g in combinations(F, 2) if len(f & g) == 2}
    assert len(edges) == 116 and set.union(*(set(e) for e in edges)) == set(P)
    assert all(frozenset(("h", f"r{4 * i}")) not in edges for i in range(4))
    check_connectivity(P, edges)

    def near(v, graph):
        return set().union(*(f for f in graph if v in f))

    for u in P:
        first = near(u, F)
        rest = set(P) - set().union(*(near(v, F) for v in first))
        assert any(t <= rest for t in plain)
    blue = set(P) - set().union(*(near(v, edges) for v in near("p", F)))
    assert blue == {"h"} | {f"{a}{i}" for i in range(4) for a in "xy"}
    triangles = [("h", f"x{i}", f"y{i}") for i in range(4)]
    assert {e for e in edges if e <= blue} == {
        frozenset(e) for t in triangles for e in combinations(t, 2)
    }
    order = [
        0,
        4,
        5,
        10,
        9,
        8,
        12,
        13,
        14,
        15,
        11,
        16,
        19,
        17,
        78,
        75,
        71,
        70,
        69,
        74,
        73,
        72,
        68,
        64,
        65,
        66,
        67,
        76,
        79,
        77,
        63,
        62,
        61,
        60,
        52,
        53,
        54,
        49,
        48,
        44,
        40,
        32,
        28,
        24,
        20,
        21,
        22,
        23,
        27,
        26,
        25,
        30,
        29,
        34,
        33,
        42,
        41,
        46,
        45,
        50,
        51,
        55,
        58,
        59,
        56,
        47,
        43,
        57,
        38,
        35,
        31,
        36,
        39,
        37,
        18,
    ]
    cells = {i: frozenset(("r1", *t)) for i, t in enumerate(S) if "r1" not in t}
    assert all(len(f) == 3 for f in F if "r1" in f)
    assert len(order) == len(cells) == 75 and set(order) == set(cells)
    assert all(len(cells[i] & cells[j]) == 3 for i, j in pairwise(order))
    volumes = [abs(determinant(*(P[v] for v in t))) for t in cells.values()]
    assert min(volumes) > 0
    # The origin is interior on the segment ph, whose ends have no common facet.
    V = sum(abs(determinant((0, 0, 0), *(P[v] for v in t))) for t in S)
    assert V == sum(volumes)
    print("Cells", len(cells), "sixfold volume", V, "minimum", min(volumes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
