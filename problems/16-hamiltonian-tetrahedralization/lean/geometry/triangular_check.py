"""Independent rational check of the marked triangular-opening example.

The coordinates are stored in fourths. Integer determinants give exact
facet and volume tests. A separating affine functional certifies each
pair of cells, with equality only at the common vertices.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd

scale = 4
point = {
    "p": (0, 0, 0), "a": (4, 0, 0), "b": (0, 4, 0), "c": (0, 0, 4),
    "x": (4, 1, 8), "y": (8, 8, 8),
}


def det4(labels):
    a, b, c, d = (point[j] for j in labels)
    u, v, w = ([x - y for x, y in zip(t, a)] for t in (b, c, d))
    return sum(u[i] * (v[i - 2] * w[i - 1] - v[i - 1] * w[i - 2]) for i in range(3))


def facets(vertices):
    result = set()
    for face in combinations(vertices, 3):
        values = {j: det4((*face, j)) for j in vertices}
        if min(values.values()) < 0 < max(values.values()):
            continue
        tight = sorted(j for j, v in values.items() if v == 0)
        assert len(tight) == 3, (face, tight)
        result.add("".join(tight))
    return result


def screen(site):
    p = point[site]
    return tuple(Fraction(z, sum(p)) for z in p)


def blend(a, b, i, j):
    return tuple((i * x + j * y) / (i + j) for x, y in zip(screen(a), screen(b)))


def dot(n, p):
    return sum(a * b for a, b in zip(n, p))


def witness(u, v, normals):
    common = set(u) & set(v)
    assert common
    first = min(common)
    for n in normals:
        h = dot(n, point[first])
        if (all(dot(n, point[k]) == h for k in common) and
                all(dot(n, point[k]) < h for k in set(u) - common) and
                all(dot(n, point[k]) > h for k in set(v) - common)):
            return n, h
    raise AssertionError(("No separating witness", u, v))


def check():
    q = facets("abcxy")
    assert q == {"abc", "acx", "axy", "aby", "bcy", "cxy"}
    w = facets(point)
    assert w == q - {"abc"} | {"abp", "acp", "bcp"}
    print("Facets before stacking", sorted(q))
    print("Facets after stacking", sorted(w))

    tour = ("abc", "acx", "axy", "aby", "bcy", "abc")
    assert len(set(tour)) == len(tour) - 1 and tour[0] == tour[-1]
    assert q - set(tour) == {"cxy"}
    assert [set(u) & set(v) for u, v in zip(tour, tour[1:])] == list(map(set, ("ac", "ax", "ay", "by", "bc")))
    cross = blend("c", "y", 1, 3)
    assert cross == blend("b", "x", 3, 13)
    assert all(point["p"][i] + 2 * point["y"][i] + 4 * point["c"][i] ==
               3 * point["b"][i] + 4 * point["x"][i] for i in range(3))
    print("Projected crossing", tuple(map(str, cross)))

    before = ("pacx", "paxy", "paby", "pbcy", "pcxy")
    after = ("pacx", "paxy", "paby", "pybx", "ycbx", "pcbx")
    total = sum(abs(det4("p" + f)) for f in w if "p" not in f)
    normals = sorted((v for v in product(range(-18, 19), repeat=3) if gcd(*v) == 1),
                     key=lambda v: sum(abs(x) for x in v))
    for name, cells in (("original", before), ("changed", after)):
        dets = [abs(det4(cell)) for cell in cells]
        assert min(dets) > 0 and sum(dets) == total
        pairs = [witness(u, v, normals) for u, v in combinations(cells, 2)]
        print(name, len(cells), "cells,", len(pairs), "strict separating planes, volume",
              Fraction(total, 6 * scale**3))
    assert set("pac") <= set(after[0]) and set("pbc") <= set(after[-1])
    assert [set(u) & set(v) for u, v in zip(after, after[1:])] == list(map(set, ("pax", "pay", "pby", "ybx", "cbx")))
    print("Verified marked order", " ".join(after))


if __name__ == "__main__":
    check()
