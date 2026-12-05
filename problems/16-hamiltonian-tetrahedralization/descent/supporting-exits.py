"""Compare minimizing facet supports with exact segment/triangle crossings."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
facets = run_path(str(ROOT / "two_facets.py"))["facets"]
fixture = run_path(str(ROOT / "transversals/search/verify.py"))
orient = fixture["orient"]


def coefficients(points, k, z, r, s, x):
    def det(a, b, c):
        return orient(points[k], points[a], points[b], points[c])

    den = det(z, r, s)
    return tuple(Fraction(d, den) for d in [det(x, r, s), det(z, x, s), det(z, r, x)])


def check(points):
    faces = set(facets(points))
    assert all(len(f) == 3 for f in faces)
    stats = Counter()
    for k in range(len(points)):
        rows = []
        for f in faces:
            if k in f:
                r, s = sorted(f - {k})
                (g,) = (g for g in faces if g != f and {r, s} <= g)
                (x,) = g - {r, s}
                rows.append((r, s, x))
        for z in range(len(points)):
            if z == k:
                continue
            # Signed distance to G, zero on G and one at k, equals 1-L_i.
            def slack(row):
                tri = [points[v] for v in row]
                return Fraction(orient(*tri, points[z]), orient(*tri, points[k]))
            m = max(map(slack, rows))
            if m == 0:
                stats['all incident'] += 1
                continue
            for r, s, x in rows:
                if slack((r,s,x)) != m:
                    continue
                t, u, v = coefficients(points, k, z, r, s, x)
                assert t > 0 and u >= 0 and v >= 0 and u+v > 0 and t+u+v > 1
                if u > 0 and v > 0:
                    stats['strict'] += 1
                else:
                    # The entire star of the crossed radial edge has four cells.
                    aligned = r if v == 0 else s
                    cells = {g | {z} for g in faces if aligned in g and z not in g}
                    assert len(cells) == 4 and all({k,x} & c for c in cells)
                    stats['aligned'] += 1
    return dict(stats)


def cap_control():
    local = run_path(str(ROOT / "factors/octahedral-port-flip.py"))
    order = local["LABELS"]
    expected = {frozenset(order.index(v) for v in f) for f in local["boundary"]()}
    standard = [(100,0,0),(0,100,0),(0,0,100),(-100,0,0),(0,-100,0),(0,0,-100)]
    symmetric = standard + [(-40,40,40),(40,-40,40),(40,40,-40),(-40,-40,-40)]
    skew = [(10400,2800,2700),(-4600,9100,2200),(-500,2200,13500),
            (-13200,3700,-2000),(-400,-4900,3800),(4300,3400,-14200),
            (-6742,6359,2686),(4013,-1011,4454),(226,6203,-5630),(904,-1703,-2816)]
    swap = dict(zip(order, "bacBACyxzk"))
    reflected = [skew[order.index(swap[v])] for v in order]
    examples = [(symmetric, [False,False,True]), (skew, [True,False,False]),
                (reflected, [False,True,False])]
    for j, (pts, pattern) in enumerate(examples):
        assert set(facets(pts)) == expected
        if j == 0:
            assert orient(*(pts[order.index(v)] for v in "cAyk")) == 0
        valid = []
        for x, edge in [("a","BC"),("b","AC"),("c","AB")]:
            coeff = coefficients(pts, *(order.index(s) for s in ("k","z",*edge,x)))
            valid.append(min(coeff) > 0 and sum(coeff) > 1)
        assert valid == pattern
    print("Stacked octahedral caps: each of the three axes is the sole strict candidate on one realization.")


if __name__ == "__main__":
    octa = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    assert check(octa) == {'aligned': 48, 'all incident': 6}
    icosa = fixture["POINTS"]
    assert all(orient(*(icosa[i] for i in four)) for four in combinations(range(12), 4))
    result = check(icosa)
    assert result == {'strict': 132}
    print("Regular octahedron: 48 aligned minimizing rows and six opposite-pole exceptions.")
    print("Perturbed integer icosahedron: strict minimizing flips for all 132 ordered pairs.")
    cap_control()
