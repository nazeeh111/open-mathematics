"""Exact check on the final cells, including pairs at coplanar vertices.

Each point is given by a positive homogeneous integer row (x, y, z, w).
Use Geometry's circuit test from the polygonal attachment computation.
"""

import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from attachments.check import Geometry


def rows_at_origin(rows, pole=-1):
    """Clear denominators separately in each projective row (X,Y,1,h)."""
    assert pole not in rows
    out = {pole: (0, 0, 0, 1)}
    for i, (x, y, h) in rows.items():
        f = lcm(x.denominator, y.denominator, h.denominator)
        out[i] = tuple(int(c * f) for c in (x, y, 1, h))
    return out


def check_solid(points, cells):
    """Check all pairwise intersections and coverage. Return maximal facets."""
    G = Geometry(points)
    order = list(map(frozenset, cells))
    assert len(set(order)) == len(order) and all(len(c) == 4 for c in order)
    assert set().union(*order) == set(points)
    sides = defaultdict(list)
    for c in order:
        for tip in c:
            f = c - {tip}
            v = G.det(*sorted(f), tip)
            assert v
            sides[f].append(v)
    boundary = [f for f, tips in sides.items() if len(tips) == 1]
    assert all(len(t) == 1 or (len(t) == 2 and t[0] * t[1] < 0) for t in sides.values())
    supports = Counter(G.support(f) for f in boundary)
    assert None not in supports
    assert len(boundary) == 2 * len(points) - 4
    assert all(n == len(s) - 2 for s, n in supports.items())
    for x in points:
        containing = [set(s) for s in supports if x in s]
        assert containing and set.intersection(*containing) == {x}
    # Extremality excludes collinear triples. Dependencies among four or
    # five vertices now suffice, including those on flat quadrilaterals.
    for a, b in combinations(order, 2):
        assert G.compatible(a, b), (a, b)
    first = next(iter(points))
    assert sum(map(G.vol, order)) == sum(G.vol((*f, first)) for f in boundary)
    G.circuit.cache_clear()
    return set(supports)
