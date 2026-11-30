"""Construct and check a minimum-seam-loss Hamiltonian path, using integer geometry."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hard-search"))
from verify import check


PAIR = [(0,1,2,3), (0,1,3,5), (0,3,5,7), (0,5,6,7), (0,4,5,6),
        (0,4,6,8), (0,2,4,8), (2,3,4,8), (0,2,3,8), (0,3,7,8), (0,6,7,8)]


def geometry(m):
    if m < 1:
        raise ValueError("expected at least one octahedron")
    points, facets = [], []
    height = 0
    scale = 16**m
    for j in range(m + 1):
        radius = (-1)**j * (scale // 4**j)
        points.extend([(radius, 0, height), (0, radius, height), (-radius, -radius, height)])
        if j < m:
            for i in range(3):
                others = [a for a in range(3) if a != i]
                for first, second in [(3*j, 3*j+3), (3*j+3, 3*j)]:
                    facets.append((first+i, second+others[0], second+others[1]))
            height += scale // 16**j
    bottom, top = len(points), len(points)+1
    points.extend([(0,0,-1), (0,0,height+1)])
    for start, pole in [(0, bottom), (3*m, top)]:
        facets.extend((pole, a, b) for a,b in combinations(range(start,start+3),2))

    return points, facets


def ordered_cells(m):
    bottom = 3*(m+1)
    top = bottom+1
    path = [(bottom,0,1,2)]
    for j in range(0, m-1, 2):
        path.extend(tuple(3*j+i for i in cell) for cell in PAIR)
    if m % 2 == 0:
        path.append((3*m,3*m+1,3*m+2,top))
    else:
        a,b,c,u,v,w = range(3*(m-1),3*(m+1))
        path.extend([(a,u,b,c),(a,u,c,v),(a,top,u,v),
                     (a,top,v,w),(a,top,w,u),(a,u,w,b)])
    return path


def chain(m):
    points, facets = geometry(m)
    path = ordered_cells(m)
    report = check(points, facets, path)
    counts = Counter(tuple(sorted(f)) for cell in path for f in combinations(cell,3))
    missing = [j for j in range(m+1) if counts[tuple(range(3*j,3*j+3))] == 0]
    assert missing == list(range(1,m+1,2))
    return report, missing


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", nargs="*", type=int, default=[1,2,3,8,9])
    for m in parser.parse_args().lengths:
        report, missing = chain(m)
        print(f"{m} octahedra, {report['tetrahedra']} cells, omitted rings {missing}")
