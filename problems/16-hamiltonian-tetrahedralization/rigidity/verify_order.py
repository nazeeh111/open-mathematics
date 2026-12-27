"""Check an exported mesh using only its rational points and ordered cells.

This standalone replay is for the two sample assemblies. It accepts only
triangular and quadrilateral facets, with each vertex on at least one
triangular facet. See README.md for the signed boundary argument.
"""
from collections import defaultdict
from itertools import pairwise
import json
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("enable assertions")


def primitive(row):
    divisor = gcd(*row)
    assert divisor > 0
    return tuple(x // divisor for x in row)


def plane(p, q, r):
    """Cofactors of the top row over the three given homogeneous rows."""
    def minor(i, j, k):
        return (p[i]*(q[j]*r[k] - q[k]*r[j]) - p[j]*(q[i]*r[k] - q[k]*r[i])
                + p[k]*(q[i]*r[j] - q[j]*r[i]))
    return primitive((minor(1, 2, 3), -minor(0, 2, 3),
                      minor(0, 1, 3), -minor(0, 1, 2)))


def value(normal, site):
    a, b, c, d = normal
    x, y, z, w = site
    return a*x + b*y + c*z + d*w


def check(data):
    points = data["points"]
    path = data["path"]
    assert points and path
    assert all(len(p) == 4 and all(type(x) is int for x in p) and p[3] > 0 for p in points)
    rows = [primitive(p) for p in points]
    n = len(rows)
    assert len(set(rows)) == n
    assert all(len(t) == 4 and len(set(t)) == 4 and
               all(type(v) is int and 0 <= v < n for v in t) for t in path)
    cells = [frozenset(t) for t in path]
    assert len(set(cells)) == len(cells)
    assert all(len(t & u) == 3 for t, u in pairwise(cells))

    owners = defaultdict(list)
    for t in cells:
        for i in t:
            owners[tuple(sorted(t - {i}))].append(i)

    # Check every shared triangle before the more expensive hull tests.
    exterior = {}
    for face, tips in owners.items():
        assert len(tips) in (1, 2)
        form = plane(*(rows[i] for i in face))
        test = value(form, rows[tips[0]])
        assert test != 0, ("zero volume", face, tips)
        if len(tips) == 2:
            assert test * value(form, rows[tips[1]]) < 0, ("fold", face)
        else:
            exterior[face] = form if test > 0 else tuple(-x for x in form)
    assert len(exterior) == 2*n - 4

    # Evaluate each oriented boundary plane on every point.
    supported = defaultdict(list)
    strict = set()
    for f, (a, b, c, d) in exterior.items():
        zeros = set()
        for i, (x, y, z, w) in enumerate(rows):
            h = a*x + b*y + c*z + d*w
            assert h >= 0, ("unsupported", f, i)
            if h == 0:
                zeros.add(i)
        assert zeros.issuperset(f) and len(zeros) in (3, 4)
        if len(zeros) == 3:
            strict.update(zeros)
        supported[frozenset(zeros)].append(f)
    # Every label is extreme. A pair on a quadrilateral must use a diagonal.
    assert strict == set(range(n))
    quads = 0
    for face, parts in supported.items():
        assert len(parts) == len(face)-2
        if len(face) == 3:
            continue
        quads += 1
        f, g = map(set, parts)
        i, j = f & g
        k, = f - g
        l, = g - f
        tip, = owners[tuple(sorted(f))]
        section = plane(rows[i], rows[j], rows[tip])
        assert value(section, rows[k])*value(section, rows[l]) < 0
    return n, len(supported), quads, len(cells), len(exterior)*n


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: python3 verify_order.py mesh.json [mesh.json ...]")
    for filename in sys.argv[1:]:
        result = check(json.loads(Path(filename).read_bytes()))
        print(filename, "vertices, facets, quadrilaterals, tetrahedra, support tests",
              *result, flush=True)
