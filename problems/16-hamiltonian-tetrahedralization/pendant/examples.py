"""Construct the fixed rational examples in pendant-cycles.tex."""

from itertools import combinations
from pathlib import Path
import argparse
import json


def orientation(a, b, c, d):
    i, j, k, l = a
    m, n, o, p = b
    q, r, s, t = c
    u, v, w, x = d
    return ((i*n-j*m)*(s*x-t*w) - (i*o-k*m)*(r*x-t*v) + (i*p-l*m)*(r*w-s*v)
            + (j*o-k*n)*(q*x-t*u) - (j*p-l*n)*(q*w-s*u) + (k*p-l*o)*(q*v-r*u))


def key(s):
    return ''.join(sorted(s))


def vertices(red, green, host):
    # Positive affine chart z+w=1. Projection from p gives the first
    # two entries of the old rows (those with w=1).
    return dict(p=[0, 0, 1, 0], **{i: [x, y, 0, 1] for i, (x, y) in red.items()},
                **{i: [x, y, z, 1] for i, (x, y, z) in green.items()}, **host)


def construct():
    red = dict(x=[0, 0], y=[-2, 0], z=[0, 2])
    green = dict(C=[0, -3, 6], D=[-6, 3, 6], G=[4, 3, 6])
    examples = {}

    def add(name, red, green, path, q=None):
        points = vertices(red, green, {} if q is None else {'q': [*q, 1]})
        assert all(r[2]+r[3] > 0 for r in points.values())
        cells = list(map(key, path.split()))
        contacts = [] if q is None else ['CGq', 'Gpq']
        assert len(set(cells)) == len(cells)
        for a, b in zip(cells, cells[1:]):
            assert len(set(a) & set(b)) == 3, (name, a, b)
        if contacts:
            assert set(contacts[0]) <= set(cells[0])
            assert set(contacts[1]) <= set(cells[-1])
        else:
            assert len(set(cells[0]) & set(cells[-1])) == 3
        for t in cells:
            assert len(set(t)) == 4 and orientation(*(points[i] for i in t))
        examples[name] = dict(points=points, apex='p', inner=list(red),
                              order=cells, contacts=contacts)

    add('aligned', red, green, 'pzGC xzGC xyzC pyzC pyCD pyzD pzDG')
    for label, site, block in [
        ('two diagonals', [3, 0, 6], 'pzGC pGVC xGVC xzGC'),
        ('p facet', [2, 0, 4], 'pzGC zGVC xzGV xzVC'),
        ('x facet', [3, 0, 9], 'pzGV pzVC zGVC xzGC')
    ]:
        add(label, red, dict(green, V=site), block+' xyzC pyzC pyCD pyzD pzDG')

    add('quadrilateral', dict(x=[-1, 3], y=[1, 3], w=[2, 0], z=[-2, 0]),
        dict(C=[0, 6, 2], D=[4, 2, 2], E=[0, -4, 2], G=[-4, 2, 2]),
        'pzGC xzGC xyzC pyzC pyCD pyzD wyzD pwzD pwDE pwzE pzEG')

    # The two lower contacts in Figure 3 are xzC and wyC.
    add('pentagon', dict(x=[-1, 3], y=[1, 3], w=[2, 0], v=[0, -2], z=[-2, 0]),
        dict(C=[0, 6, 2], D=[4, 2, 2], E=[3, -3, 2], F=[-3, -3, 2], G=[-4, 2, 2]),
        'pzGC xzGC Cxzv pCzv pCvw Cxvw Cxwy ywCD pwCD pwDE pwvE pvEF pvzF pzFG')

    # Attach the same cell qpCG through the unused label pC.
    add('ordinary join', red, green,
        'qxGC qxzG qzDG qyzD qxyz qxyC qyCD qpCD qpDG', q=(2, -4, 48))
    add('partial flat join', red, dict(green, I=[-3, -1, 6]),
        'qxGC qxzG qzDG qyzD qxyz qxyC qyCI qyID qpID qpDG', q=(3, -5, 48))
    add('full flat join', red, green,
        'qxGC qxpC pxyC pyCD pyDx xyzD pzDx pzDG pxzG qxpG', q=(1, -4, 48))

    for name, data in examples.items():
        # Record each supporting vertex set, grouping coplanar triangles.
        points = data['points']
        facets = set()
        for f in combinations(points, 3):
            sign = {i: orientation(*(points[j] for j in f), points[i]) for i in points}
            if min(sign.values()) == 0 or max(sign.values()) == 0:
                facets.add(key(i for i in points if not sign[i]))
        data['facets'] = sorted(facets)
        orbit = set().union(*(set(f) for f in facets if 'p' in f))
        assert set(points)-orbit == set(data['inner']), (name, facets)
        assert key(data['inner']) in facets
        if 'q' in points:
            assert 'CGq' in facets and 'Gpq' in facets
        print(name, len(points), len(data['order']), sorted(f for f in facets if len(f) > 3))
    return examples


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    f = Path(__file__).with_name('examples.json')
    raw = json.dumps(construct(), indent=2) + '\n'
    if parser.parse_args().write:
        f.write_text(raw)
    else:
        assert f.read_text() == raw
