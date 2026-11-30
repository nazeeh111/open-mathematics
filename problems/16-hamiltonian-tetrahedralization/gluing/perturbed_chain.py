"""Verify the tradeoff between omitted sections and collapsing cells at every budget."""
import argparse
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sys

from octahedral_chain import PAIR, check, geometry, ordered_cells

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "specialization"))
from specialize import displacement, families, integer_coordinates


def singleton(points, start, flats):
    for cells in families(points[start:start+6]):
        if len(cells) != 5:
            continue
        for path in permutations(map(frozenset, cells)):
            if not {0,1,2} <= path[0] or not {3,4,5} <= path[-1]:
                continue
            if all(len(a & b) == 3 for a,b in zip(path,path[1:])):
                labels = [tuple(sorted(start+i for i in c)) for c in path]
                if sum(c in flats for c in labels) == 1:
                    return labels
    raise ValueError("missing prescribed five-cell route")


def run(m):
    points, facets = geometry(m)
    _, moved, flats = displacement([tuple(map(Fraction,p)) for p in points])
    coords = integer_coordinates(moved)
    singles = [singleton(coords, 3*j, flats) for j in range(m)]
    bottom, top = len(coords)-2, len(coords)-1
    for budget in range((m+1)//2+1):
        if 2*budget > m:
            path = ordered_cells(m)
        else:
            path = [(bottom,0,1,2)]
            for j in range(0, 2*budget, 2):
                path.extend(tuple(3*j+i for i in c) for c in PAIR)
            for block in singles[2*budget:]:
                path.extend(block)
            path.append((3*m,3*m+1,3*m+2,top))
        check(coords, facets, path)
        faces = {tuple(sorted(f)) for c in path for f in combinations(c,3)}
        omitted = sum(tuple(range(3*j,3*j+3)) not in faces for j in range(m+1))
        flat = sum(tuple(sorted(c)) in flats for c in path)
        assert omitted == budget and flat == max(0,m-2*budget)
        print(f"m={m} omitted={omitted} collapsing={flat} cells={len(path)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", nargs="*", type=int, default=[1,2,3,4,5])
    for length in parser.parse_args().lengths:
        run(length)
