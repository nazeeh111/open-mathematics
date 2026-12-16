"""Audit all examples from the paper directly on the specified vertices.

Adapted from the independent affine-circuit test in ../pendant/audit.py.
Coordinates are the triples (X,Y,h) in the paper. Each token in a cycle
is a tetrahedron in traversal order. The first and last are also adjacent.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

def cases():
    loan = dict(z=(-1, 0, 1), x=(0, -1, 0), w=(1, 0, 1),
                u=(Fraction(1, 32), Fraction(-5, 4), Fraction(1, 8)),
                g=(0, 3, 0), y=(-2, 3, 3), r=(2, 3, 3),
                s=(3, -5, 11), t=(-3, -5, 11))
    yield ("borrowed triangle", loan,
           "zxu xwu zxg xwg zgy wgr wrs wus ust zut zyt",
           "pzxw pxuz pzsu zsut pzst pzyt pzyw zxyw zxyg xwyg pygw pwgr pwrs pwus pxwu")
    for name, height in [("tripod", 1), ("flat hexagon", 0), ("pendant", 1)]:
        r = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
        points = {}
        factor = 12 if name == "pendant" else 8
        for i, label in enumerate("abcdef"):
            x, y = r[i]
            u, v = r[(i + 1) % 6]
            points[label] = 10*x, 10*y, (i % 2)*height
            points[label.upper()] = factor*(x + u), factor*(y + v), 40
        if name == "pendant":
            points.update(Y=(42, 0, 52), v=(28, 0, 16))
            yield (name, points,
                   "abc ace cde aef aAb ABb bBc BCc cCd CDd dDe DEe eEf EFf fFa aAv avF vAY vYF",
                   "pafe pade adce padc pacb bpaF bpFY bvFY bvaF bvaA bvAY "
                   "bpAY pABb pbBc pBCc pcCd pCDd pdDe pDEe peEf pEFf pfFa")
            continue
        yield (name, points,
               "abc ace cde aef aAb ABb bBc BCc cCd CDd dDe DEe eEf EFf fFa FAa",
               "fApa fAae fApe dApe dApc dAce eAac cAab cApb pABb pbBc pBCc "
               "pcCd pCDd pdDe pDEe peEf pEFf pfFa pFAa")


def minus(p, q):
    return tuple(a-b for a, b in zip(p, q))


def cross(a, b):
    return tuple(a[j-2]*b[j-1] - a[j-1]*b[j-2] for j in range(3))


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def check(name, sites, disk, order):
    # Convert from the display coordinates before any spatial test.
    pt = {"p": (Fraction(0),)*3}
    for key, (x, y, h) in sites.items():
        assert h > -1
        pt[key] = tuple(Fraction(a, h+1) for a in (x, y, 1))
    V = frozenset(pt)
    assert len(V) == len(set(pt.values()))

    @cache
    def normal(a, b, c):
        z = cross(minus(pt[b], pt[a]), minus(pt[c], pt[a]))
        assert any(z)
        return z

    @cache
    def vol(a, b, c, d):
        return dot(normal(a, b, c), minus(pt[d], pt[a]))

    def facets(vertices):
        result = set()
        for t in combinations(sorted(vertices), 3):
            values = {x: vol(*t, x) for x in vertices}
            assert any(values.values())
            if min(values.values()) == 0 or max(values.values()) == 0:
                result.add(frozenset(v for v in vertices if values[v] == 0))
        return result

    boundary = facets(V)
    disk = list(map(frozenset, disk.split()))
    base = {f for f in boundary if "p" not in f}
    assert all(any(t <= f for f in base) for t in disk)
    assert all(sum(t <= f for t in disk) == len(f) - 2 for f in base)
    edges = {u & v for u, v in combinations(boundary, 2) if len(u & v) == 2}
    assert all(sum(v in e for e in edges) >= 3 for v in V)
    assert len(V)-len(edges)+len(boundary) == 2
    inner = V - frozenset().union(*(f for f in boundary if "p" in f))
    expected = 'zxwu' if 'x' in sites else 'abcdefv' if 'v' in sites else 'abcdef'
    assert inner == frozenset(expected)

    def turn(a, b, c):
        u, v = minus(sites[b], sites[a]), minus(sites[c], sites[a])
        return u[0]*v[1] - v[0]*u[1]

    def strict(word):
        return all(turn(word[i-2], word[i-1], word[i]) > 0 for i in range(len(word)))

    if "x" in sites:
        assert frozenset("pygr") in boundary
        assert turn("z", "x", "w") > 0 > turn("x", "w", "u")
        assert strict("zxwgy") and strict("ztsu")
        assert frozenset("gxz") in base and frozenset("gxw") in base
        # At an intersection the three oriented volumes giving
        # barycentric coordinates on xgy must have a common weak sign.
        values = [vol(*q) for q in ("zwxg", "zwgy", "zwyx")]
        assert min(values) < 0 < max(values)
    elif name == "pendant":
        assert strict("baFYA") and strict("abcdef")
        assert sum("v" in e for e in edges) == 4
        assert all(frozenset("v"+s) in edges for s in "aAYF")
        assert turn("f", "a", "A") < 0
    else:
        assert all(strict("abcdef"[:i+1] + "ABCDEF"[i] + "abcdef"[i+1:])
                   for i in range(6))
        red = [t for t in disk if t <= inner]
        deg = sorted(sum(len(t & u) == 2 for u in red) for t in red)
        assert deg == [1, 1, 1, 3]
        if name == "tripod":
            assert all(t in base for t in red)
        else:
            assert inner in base

    # A fan at one vertex of each supporting polygon gives the hull
    # volume by averaging the volumes of cones from all vertices.
    hull = Fraction(0)
    for f in boundary:
        a = min(f)
        rim = [e for e in edges if e <= f]
        assert len(rim) == len(f) and all(sum(x in e for e in rim) == 2 for x in f)
        for e in rim:
            if a not in e:
                b, c = sorted(e)
                hull += sum(abs(vol(a, b, c, z)) for z in V)/len(V)

    # Opposite parts of an affine circuit witness a nonfacial intersection.
    circuits = []
    for n in [4, 5]:
        for u in combinations(sorted(V), n):
            if n == 4:
                if vol(*u):
                    continue
                tip = next(j for j in V if vol(*u[:3], j))
                last = (tip,)
            else:
                last = ()
            minors = [(-1)**i * vol(*u[:i], *u[i+1:], *last) for i in range(n)]
            if 0 in minors:
                assert n == 5
                continue
            left = frozenset(v for v, k in zip(u, minors) if k > 0)
            right = frozenset(u) - left
            assert min(len(left), len(right)) >= 2
            circuits.append((left, right))

    def mesh(cells):
        assert len(set(cells)) == len(cells)
        assert frozenset().union(*cells) == V
        for a in cells:
            assert len(a) == 4 and vol(*sorted(a))
        for a, b in combinations(cells, 2):
            assert not any((l <= a and r <= b) or (l <= b and r <= a) for l, r in circuits), (name, a, b)
        assert sum(abs(vol(*sorted(t))) for t in cells) == hull
        count = Counter(frozenset(f) for t in cells for f in combinations(t, 3))
        for t, k in count.items():
            assert k == (1 if any(t <= f for f in boundary) else 2)
        assert sum(k == 1 for k in count.values()) == 2*len(V)-4
        return count

    mesh([t | {"p"} for t in disk])
    cells = list(map(frozenset, order.split()))
    count = mesh(cells)
    joins = [a & b for a, b in zip(cells, cells[1:] + cells[:1])]
    assert all(len(j) == 3 and count[j] == 2 for j in joins)
    assert len(joins) == len(set(joins))
    print(name, len(cells), "cells,", len(joins), "contacts, six-volume", hull)
    return len(cells)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    assert sum(check(*case) for case in cases()) == 77
