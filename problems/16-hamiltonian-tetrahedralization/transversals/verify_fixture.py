"""Read the distributed rational fixture and independently check its 80-cell cycle."""
from fractions import Fraction
import gzip
import json
from math import lcm
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent


def main():
    with gzip.open(HERE/'cluster50.json.gz', 'rt') as f:
        fixture = json.load(f)
    anchors = json.loads((HERE/'anchors.json').read_text())
    original = anchors['vertices']
    points = [tuple(map(Fraction, row)) for row in fixture['vertices']]
    assert list(map(list, points[:18])) == original
    b = 2+max(abs(x) for row in original for x in row)
    r = Fraction(1, 2**50*b**15)
    eps = r**2/(16*(4*b+1))
    assert Fraction(fixture['radius']) == r and Fraction(fixture['epsilon']) == eps
    assert len(points) == 50 and len(fixture['cycle']) == 80
    facets = set(map(frozenset,fixture['facets']))
    caps = [frozenset((i,18+2*i,19+2*i)) for i in range(16)]
    assert caps == list(map(frozenset,fixture['caps'])) and all(c in facets for c in caps)
    for i,cap in enumerate(caps):
        assert all(sum(abs(x-y) for x,y in zip(points[j],points[i])) < eps for j in cap)
    scale = lcm(*(x.denominator for row in points for x in row))
    integers = [[int(scale*x) for x in row] for row in points]
    check = run_path(str(HERE.parent/'hard-search'/'verify.py'))['check']
    stats = check(integers,fixture['facets'],fixture['cycle'],cycle=True)
    print(f"{stats['tetrahedra']} cells, {stats['pairwise_intersections']} pairwise intersections, "
          f"exact hull volume and cycle closure checked")


if __name__ == '__main__':
    main()
