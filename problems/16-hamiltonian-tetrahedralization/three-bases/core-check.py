"""Exact-coordinate checks for the one-facet interior of an apex disk."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root), str(root / "simple")]
from check import validate
from cone import disk_at, incidence
from trail_reduce import solve
from two_facets import facets as supporting_facets, walk_cycle


def read_disk(points, target, apex=0):
    sets = supporting_facets(points)
    assert set.union(*(set(f) for f in sets)) == set(range(len(points)))
    assert frozenset(target) in sets
    polygons = [walk_cycle(sorted(f), lambda a, b: any(
        g != f and {a, b} <= g for g in sets)) for f in sets]
    owners, incident = incidence(polygons)
    disk, rim_edges, rim, _ = disk_at(polygons, owners, incident, apex)
    interior = set(incident) - rim - {apex}
    assert interior and interior <= set(target) and apex not in target
    chords = {side for side in owners if set(side) <= rim} - set(rim_edges)
    return polygons, incident, disk, rim, interior, chords


def several_runs():
    # The even-numbered corners 2,4 of the base square remain on the rim.
    # The two pairs at height 4 put its corners 1,3 strictly inside the disk.
    points = [(0, 0, 8), (4, 4, 0), (-4, 4, 0), (-4, -4, 0), (4, -4, 0),
              (3, 4, 4), (4, 3, 4), (-3, -4, 4), (-4, -3, 4)]
    base = (1, 2, 3, 4)
    polygons, incident, _, rim, interior, chords = read_disk(points, base)
    assert min(map(len, incident.values())) == 4
    assert not chords and set(base) & rim == {2, 4} and interior == {1, 3}
    assert sum(a in interior and b in rim for a, b in zip(base, base[1:] + base[:1])) == 2
    groups = [(1, 2, 5), (1, 5, 6), (1, 4, 6), (1, 3, 4),
              (3, 4, 7), (3, 7, 8), (2, 3, 8), (1, 2, 3)]
    cells = [(0, *tri) for tri in groups]
    assert len(set(cells[0]) & set(cells[-1])) == 3
    count = validate(polygons, {"apex": 0, "tetrahedra": cells}, points)
    print(f"Two separate interior runs on the square, {count}-cell Hamiltonian cone cycle")


def hanging_sectors():
    # Add three points just beyond three successive upper facets of an octahedron.
    points = [(0, 0, 300), (0, 0, -300), (300, 0, 0), (0, 300, 0),
              (-300, 0, 0), (0, -300, 0), (101, 101, 101), (-101, 101, 101),
              (-101, -101, 101)]
    polygons, _, disk, _, interior, chords = read_disk(points, (1, 2, 3))
    assert interior == {1} and chords == {(2, 3), (3, 4), (4, 5)}
    assert all(len(f) == 3 for f in disk)
    degrees = Counter()
    for i, j in combinations(range(len(disk)), 2):
        if len(set(disk[i]) & set(disk[j])) == 2:
            degrees[i] += 1
            degrees[j] += 1
    assert sum(degrees[i] == 1 for i in range(len(disk))) == 3
    assert solve(polygons, 0)["spanning_trail"] is False

    # Restore each added upper vertex across its triangular section. The
    # replacement orders retain the two contacts along the original octahedron ring.
    cells = []
    for a, b, tip in [(2, 3, 6), (3, 4, 7), (4, 5, 8)]:
        cells.extend([(1, tip, 0, a), (1, tip, a, b), (1, tip, 0, b)])
    cells.append((1, 0, 5, 2))
    assert len(set(cells[0]) & set(cells[-1])) == 3
    count = validate(polygons, {"apex": 1, "tetrahedra": cells}, points)
    print(f"Three hanging leaves exclude apex 0, restored {count}-cell cycle from apex 1")


if __name__ == "__main__":
    several_runs()
    hanging_sectors()
