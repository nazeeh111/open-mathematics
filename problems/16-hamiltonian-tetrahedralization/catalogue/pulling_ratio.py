"""Verify the surfaces, explicit paths, and counts in the pulling-ratio family."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

from seed_repair import ORDER
from seven_family import QUAD, seed
from verify import check


def simplex(*labels):
    return frozenset(labels)


def faces(simplex, size):
    return (frozenset(face) for face in combinations(simplex, size))


def path_check(order, cells):
    check(len(order) == len(set(order)) and set(order) == cells, "path coverage")
    check(all(len(a & b) == 3 for a,b in zip(order, order[1:])), "path transition")


def mesh_check(cells, surface):
    incidence = Counter(face for cell in cells for face in faces(cell, 3))
    check(all(len(cell) == 4 for cell in cells), "degenerate abstract tetrahedron")
    check(set(incidence.values()) <= {1, 2}, "triangle incidence")
    check({face for face,n in incidence.items() if n == 1} == surface, "mesh boundary")


def component_sizes(cells):
    owners = defaultdict(list)
    for cell in cells:
        for face in faces(cell, 3):
            owners[face].append(cell)
    neighbors = defaultdict(set)
    for row in owners.values():
        if len(row) == 2:
            a,b = row
            neighbors[a].add(b)
            neighbors[b].add(a)
    remaining = set(cells)
    sizes = []
    while remaining:
        queue = [remaining.pop()]
        for v in queue:
            new = neighbors[v] & remaining
            queue.extend(new)
            remaining -= new
        sizes.append(len(queue))
    return sorted(sizes)


def pulling(cells, apex):
    return {f | {apex} for f in cells if apex not in f}


def verify(facets, m, length):
    check(m >= 2 and m % 2 == 0 and length >= 0 and length % 2 == 0,
          "expected even m >= 2 and even L >= 0")
    old = list(map(frozenset, facets))
    next_id = 23 + m - 2
    rim = [1, 3, *range(23, next_id), 6]
    surface = {f for j,f in enumerate(old) if j not in QUAD}
    sectors = []
    cones = []
    for a,b in zip(rim, rim[1:]):
        z = next_id
        chain = [a, *range(z+1, z+1+length), b]
        next_id += 1+length
        left, right = simplex(0,z,a), simplex(0,z,b)
        zrow = [simplex(z,s,t) for s,t in zip(chain, chain[1:])]
        r7 = [simplex(7,s,t) for s,t in zip(chain, chain[1:])]
        surface.update([left, right, *zrow, *r7])
        sectors.append((left, right, zrow, r7))
        cones.extend(f | {7} for f in (left, *zrow, right))
    n = 21+2*m+m*length
    check(set.union(*(set(f) for f in surface)) == set(range(n)), "vertex labels")
    side_counts = Counter(e for f in surface for e in faces(f, 2))
    check(len(surface) == 2*n-4 and set(side_counts.values()) == {2}, "surface incidence")
    degree = Counter(v for e in side_counts for v in e)
    other_degree = max(d for v,d in degree.items() if v != 7)
    check(other_degree <= max(3+length, 3+2*m, 9), "non-apex degree bound")
    check(n-1-degree[7] == 7+m, "pulling edge count at 7")
    mesh7 = pulling(surface, 7)
    mesh_check(mesh7, surface)
    cut = {old[i] | {7} for i in (12, 23)}
    check(cut <= mesh7 and len(mesh7) == n+m+4, "minimum cone size or cut labels")
    sizes = component_sizes(mesh7-cut)
    check(len(sizes) == 4, "two-cell cut no longer obstructs a spanning path")

    # In the repaired mesh, the old consecutive sectors based at 1 and 4
    # are replaced by the complete sequence of sector cones.
    repaired = []
    for item in ORDER:
        if item == 1:
            repaired.extend(cones)
        elif item != 4:
            repaired.append(old[item] | {7} if isinstance(item, int) else frozenset(item))
    old_center = {old[j] | {7} for j in range(len(old)) if 10 in old[j] and 7 not in old[j]}
    new_center = {frozenset(item) for item in ORDER if isinstance(item, tuple)}
    cells = mesh7 - old_center | new_center
    mesh_check(cells, surface)
    path_check(repaired, cells)
    check(len(cells) == n+m+5, "repaired mesh size")

    # Expand the pull-4 seed path (seven_edges.py) within the four replaced
    # facets. The prefix ends on side 0--1. The final sector connects the two
    # rows, and the return along the 7-row ends on side 7--1.
    path = []
    for left, right, zrow, _ in reversed(sectors[:-1]):
        path.extend([right, *reversed(zrow), left])
    path.extend(old[i] for i in (0,3,8,14,21,16,15,9))
    left, right, zrow, r7 = sectors[-1]
    path.extend([right, left, *zrow, *reversed(r7)])
    for _, _, _, r7 in reversed(sectors[:-1]):
        path.extend(reversed(r7))
    path.extend(old[i] for i in (11,17,18,23,27,22,26,30,35,29,34,39,40,41,
                                 36,31,32,37,38,33,28,25,24))
    cells4 = pulling(surface, 4)
    mesh_check(cells4, surface)
    path_check([f | {4} for f in path], cells4)
    print(f"m={m}, L={length}, vertices={n}, degrees(7,other maximum)="
          f"({degree[7]},{other_degree}), pull7={len(mesh7)}, cut={sizes}, "
          f"repaired={len(cells)}, pull4={len(cells4)}")


if __name__ == "__main__":
    facets = seed(Path(sys.argv[1]))
    for m, length in ((2,40), (4,48), (6,56)):
        check(length > 4*(m+7), "fixture growth bound")
        verify(facets, m, length)
