"""Verify the quadrilateral family on exact input points.

With argument m (even, at least four), reconstruct every supporting
plane and verify every entry in the three displayed path orders. Without
arguments test m=4,6,10. Larger values are valid but the plane enumeration
uses O(m^4) determinant tests.
"""

from fractions import Fraction as Q
from itertools import combinations
import sys

from sharp import lift, volume


def verify(m):
    assert m >= 4 and m % 2 == 0
    n = m-2
    sites = dict(A=(0, 24, 100), B=(-12, -12, 100), C=(12, -12, 100),
                 L=(-3, 3, 1), R=(3, 3, 1), V=(0, 4, Q(3, 2)),
                 S=(0, -6, 1), U=(0, 1, 0))
    pts = {k: lift(*map(Q, a)) for k, a in sites.items()}
    pts['p'] = (Q(0),)*3
    for i in range(n+1):
        u = -1 + Q(2*i, n)
        pts[i] = lift(u, Q(0), (u*u-1)/100)

    facets = set()
    for a, b, c in combinations(pts, 3):
        signs = {z: volume(pts[a], pts[b], pts[c], pt)
                 for z, pt in pts.items()}
        assert min(signs.values()) < max(signs.values())
        if min(signs.values()) == 0 or max(signs.values()) == 0:
            facets.add(frozenset(z for z, v in signs.items() if v == 0))

    tri = lambda letters, *rest: frozenset([*letters, *rest])
    rim = {tri(t) for t in ('pAB', 'pBC', 'pCA')}
    flat = tri('ULVR')
    top = [tri('U', i, i+1) for i in range(n)]
    bottom = [tri('S', i, i+1) for i in reversed(range(n))]
    corners = {tri(t, i) for t, i in (('UL', 0), ('LS', 0), ('UR', n), ('RS', n))}
    outer = {tri(t) for t in 'LAB SBC RAC LSB LVA RVA RSC'.split()}
    assert facets == rim | {flat} | set(top+bottom) | corners | outer
    assert set().union(*facets) == set(pts)

    disk = (facets-rim-{flat}) | {tri('ULV'), tri('URV')}
    cells = {t | {'p'} for t in disk}
    assert len(cells) == 2*m+9
    assert all(volume(*(pts[v] for v in t)) for t in cells)
    adj = {k: set().union(*(t for t in disk if k in t))-{k}
           for k in pts if k != 'p'}
    green = set('ABC')
    exposed = set().union(*(adj[i] for i in green))-green
    buried = set(adj)-green-exposed
    assert exposed == set('LVRS') and buried == {'U', *range(n+1)}
    assert len(adj['U']) == m+2
    for i in range(n+1):
        assert len(adj[i]) == 4 and adj[i] & exposed

    def triangles(names):
        return [tri(t) for t in names.split()]

    first = (triangles('LAB LSB SBC RSC') + [tri('RS', n)] + bottom
             + [tri('LS', 0), tri('UL', 0)] + top + [tri('UR', n)]
             + triangles('URV ULV LVA RVA RAC'))
    second = (triangles('LAB LVA ULV') + [tri('UL', 0)] + top
              + [tri('UR', n)] + triangles('URV RVA RAC RSC')
              + [tri('RS', n)] + bottom + [tri('LS', 0)] + triangles('LSB SBC'))
    reflect = dict(zip('LRBC', 'RLCB'))
    reflect.update({i: n-i for i in range(n+1)})
    third = [frozenset(reflect.get(v, v) for v in f) for f in second]
    pairs = set()
    for path in (first, second, third):
        order = [t | {'p'} for t in path]
        assert set(order) == cells and len(order) == len(cells)
        for a, b in zip(order, order[1:]):
            assert len(a & b) == 3
        ends = frozenset(f for f in rim if f <= order[0] or f <= order[-1])
        assert len(ends) == 2
        pairs.add(ends)
    assert len(pairs) == 3
    print('m', m, 'vertices', len(pts), 'facets', len(facets),
          'cells', len(cells), 'pairs', len(pairs), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for size in list(map(int, sys.argv[1:])) or [4, 6, 10]:
        verify(size)
