"""Exact realizations, independently checked contacts and one non-cone repair."""
from itertools import combinations, pairwise, permutations
from pathlib import Path
from runpy import run_path

from check import det, validate
from check_girth import double_at_face, ordered_hull
from cone import incidence, perimeter
from girth import girth_bound
from marked import marked, triangle_free

oracle = run_path(str(Path(__file__).resolve().parents[1] / 'obstruction/enumerate.py'))


def check_order(points, faces, cells, apex, start, finish):
    assert set(start) | {apex} <= cells[0] and set(finish) | {apex} <= cells[-1]
    assert len(set(cells)) == len(cells) and all(len(a & b) == 3 for a, b in pairwise(cells))
    assert set().union(*cells) == set(range(len(points)))
    volume = sum(abs(det(points[0], points[f[0]], points[i], points[j]))
                 for f in faces for i, j in pairwise(f[1:]))
    volumes = [abs(det(*(points[i] for i in c))) for c in cells]
    assert min(volumes) > 0 and sum(volumes) == volume
    tets, compatible, _, _ = oracle['complex_data'](points)
    ids = [tets.index(tuple(sorted(t))) for t in cells]
    assert all(j in compatible[i] for i, j in combinations(ids, 2))


def contacts(points, base, expected):
    faces = ordered_hull(points)
    p = len(points) - 1
    disk = [frozenset(f) for f in faces if p not in f]
    assert all(len(f) == 3 for f in disk)
    assert {frozenset(f) for f in faces if p in f} == {
        frozenset((*e, p)) for e in perimeter(base)}
    ok = 0
    for e, f in combinations(perimeter(base), 2):
        result = marked(faces, p, e, f)
        # Independent enumeration of the only possible cone bases.
        exists = any(set(e) <= row[0] and set(f) <= row[-1] and
                     all(len(a & b) == 2 for a, b in pairwise(row))
                     for row in permutations(disk))
        assert exists == (result is not None)
        if exists:
            ok += 1
            validate(faces, result, points)
            check_order(points, faces, list(map(frozenset, result['tetrahedra'])), p, e, f)
    for e in perimeter(base):
        result = marked(faces, p, e)
        validate(faces, result, points)
        assert set(e) <= set(result['tetrahedra'][0])
    assert ok == expected
    print(len(base), 'rim vertices,', ok, 'feasible cone pairs')
    return faces


def bands():
    ring = [(3, 4), (-3, 4), (-4, 3), (-4, -3),
            (-3, -4), (3, -4), (4, -3), (4, 3)]
    points = [(x*r, y*r, z) for z, r in enumerate((2, 3, 2)) for x, y in ring]
    faces = ordered_hull(points)
    for repeat in range(2):
        owners, incident = incidence(faces)
        assert girth_bound(owners) == 4 and max(map(len, incident.values())) == 4
        result = triangle_free(faces)
        assert len(incident[result['apex']]) == 3
        print(len(points), 'vertices,', validate(faces, result, points), 'tetrahedra')
        if repeat == 0:
            i = next(i for i, face in enumerate(faces) if len(face) == 8)
            points, faces = double_at_face(points, [faces[i]] + faces[:i] + faces[i+1:])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions are required')
    octa = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (-2, 0, 0), (0, -2, 0), (0, 0, -2)]
    contacts(octa + [(1, 1, 1)], [0, 1, 2], 3)
    rim = [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0)]
    contacts(rim + [(0, 0, 2), (0, 0, -2)], list(range(4)), 4)
    example = rim + [(1, 1, 1), (-1, -1, 1), (0, 0, -2)]
    faces = contacts(example, list(range(4)), 4)
    assert marked(faces, 6, (0, 1), (1, 2)) is None
    repair = [frozenset(map(int, s)) for s in '0136 0134 1345 1235 1236'.split()]
    check_order(example, faces, repair, 6, (0, 1), (1, 2))
    print('Five-cell repair verified')
    bands()
