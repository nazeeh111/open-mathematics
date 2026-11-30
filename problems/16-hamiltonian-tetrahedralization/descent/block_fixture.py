"""Verify a five-piece branched decomposition and its assembled dual cycle."""
import json
import sys
from itertools import combinations
from pathlib import Path
from runpy import run_path

PROBLEM = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROBLEM / 'gluing'))
from assemble import splice
from family import stack

geometry = run_path(str(PROBLEM / 'hard-instance/generate.py'))
check = run_path(str(PROBLEM / 'hard-search/verify.py'))['check']


def bipyramid(p, q, rim):
    edges = list(zip(rim, rim[1:] + rim[:1]))
    facets = {frozenset((a, b, t)) for a, b in edges for t in (p, q)}
    axial = [frozenset((a, b, p, q)) for a, b in edges]
    # Both rim fans start at an endpoint of the marked edge rim[0] rim[1].
    loops = [axial]
    for r in (rim, rim[1:] + rim[:1]):
        triangles = [(r[0], a, b) for a, b in zip(r[1:], r[2:])]
        loops.append([frozenset((*f, p)) for f in triangles] +
                     [frozenset((*f, q)) for f in reversed(triangles)])
    return facets, axial, loops


def tetrahedron(seam, tip):
    cell = frozenset((*seam, tip))
    return {cell - {v} for v in cell}, [cell], []


def main():
    rims = [[2, 3, 4, 5, 6], [2, 3, 8, 9], [4, 5, 11, 12, 13, 14]]
    pieces = [
        ((), bipyramid(0, 1, rims[0])),
        ((0, 2, 3), bipyramid(0, 7, rims[1])),
        ((1, 4, 5), bipyramid(1, 10, rims[2])),
        ((0, 5, 6), tetrahedron((0, 5, 6), 15)),
        ((7, 8, 9), tetrahedron((7, 8, 9), 16)),
    ]
    hull, cycle, initial = set(), [], []
    for cap, (faces, cells, loops) in pieces:
        seam = frozenset(cap)
        if not seam:
            cycle = cells.copy()
        elif loops:
            assert hull & faces == {seam}
            options = [splice(cycle, loop, seam, True) for loop in loops]
            cycle = next(option for option in options if option)
        else:
            assert hull & faces == {seam}
            tip, = cells[0] - seam
            stack(cycle, seam, tip)
        hull ^= faces
        initial.extend(cells)
    faces = sorted(tuple(sorted(f)) for f in hull)
    edges = geometry['incidence'](faces)
    xy = geometry['barycentric_embedding'](faces, edges)
    xyz = geometry['lift'](faces, edges, xy)
    for digits in range(2, 51):
        points = [[round(v * 10**digits) for v in row] for row in xyz]
        if geometry['supports'](points, faces):
            break
    else:
        raise ValueError("rounding failed strict convexity")

    def orient(vertices):
        return geometry['orient'](*(points[i] for i in vertices))

    assert all(any(orient(quad) for quad in combinations(rim, 4)) for rim in rims)
    boundary_edges = set(edges)
    per_cell = [len(set(combinations(sorted(t), 2)) - boundary_edges) for t in initial]
    assert max(per_cell) == 1

    # Check each initial component on its own hull. Strict separation when
    # adjoining each new piece certifies the intersections between pieces.
    previous = set()
    total_volume = 0
    for cap, (local_faces, cells, loops) in pieces:
        labels = sorted(set.union(set(), *cells))
        local = {v: i for i, v in enumerate(labels)}
        def renumber(rows):
            return [[local[v] for v in row] for row in rows]
        for loop in loops or [cells]:
            stats = check([points[v] for v in labels], renumber(local_faces),
                          renumber(loop), cycle=bool(loops))
        total_volume += stats['six_times_volume']
        if cap:
            a = [orient((*cap, v)) for v in previous - set(cap)]
            b = [orient((*cap, v)) for v in set(labels) - set(cap)]
            assert max(a) < 0 < min(b) or max(b) < 0 < min(a)
        previous.update(labels)

    result = check(points, faces, cycle, cycle=True)
    assert total_volume == result['six_times_volume']
    print(json.dumps(dict(result, skew_rim_lengths=[len(rim) for rim in rims],
                          initial_cells=len(initial), max_initial_interior_edges=max(per_cell)),
                     sort_keys=True))


if __name__ == '__main__':
    main()
