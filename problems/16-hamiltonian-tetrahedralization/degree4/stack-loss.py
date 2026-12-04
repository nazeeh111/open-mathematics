"""Reproduce the degree-three loss of all successful pulling apices."""
import argparse
from itertools import combinations, pairwise, permutations
import json
from math import gcd
from pathlib import Path

from deletion84 import SOURCE, find_path, hull_after, make_sphere

# Old apex to kill, original face to stack on, whether to stack a second time.
STEPS = [
    (30, (24,26,30), False), (38, (35,38,42), False),
    (58, (55,58,62), False), (78, (75,78,82), False),
    (34, (27,32,34), True), (39, (35,37,39), True),
    (54, (47,52,54), True), (59, (55,57,59), True),
    (74, (67,72,74), True), (79, (75,77,79), True),
]


def census(sectors, patches):
    faces = set().union(*map(set, sectors))
    result = {}
    for apex in sorted(set.union(set(), *map(set, faces))):
        path = find_path(sectors, patches, apex)
        if path:
            target = {f for f in faces if apex not in f}
            assert set(path) == target and len(path) == len(target)
            assert all(len(f & g) == 2 for f, g in pairwise(path))
            result[apex] = path
    return result


def expand(sectors, patches, face, tip):
    box = next(box for box in sectors if face in box)
    guard = next(guard for guard in patches if face in guard)
    new = [frozenset((*edge, tip)) for edge in combinations(sorted(face), 2)]
    box.remove(face)
    box.extend(new)
    guard.remove(face)
    guard.update(new)


def reduced(values):
    divisor = gcd(*values)
    return tuple(v // divisor for v in values)


def plane(a, b, c):
    u = [a[3] * b[i] - b[3] * a[i] for i in range(3)]
    v = [a[3] * c[i] - c[3] * a[i] for i in range(3)]
    n = [u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3] for i in range(3)]
    return reduced([a[3] * w for w in n] + [-sum(n[i] * a[i] for i in range(3))])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def geometric_tip(points, sectors, face):
    # Homogeneous integer coordinates (X,Y,Z,W), representing (X/W,Y/W,Z/W).
    constraints = []
    for corners in (f for box in sectors for f in box):
        coeff = plane(*(points[i] for i in sorted(corners)))
        witness = next(v for i, v in points.items() if i not in corners)
        if dot(coeff, witness) < 0:
            coeff = tuple(-k for k in coeff)
        if corners == face:
            coeff = tuple(-k for k in coeff)
            # Outward coefficient sign of the first nonzero moment-curve term.
            orientation = next(1 if c > 0 else -1 for c in coeff[:3] if c)
        constraints.append(coeff)

    a, b, c = (points[i] for i in sorted(face))
    weights = [b[3]*c[3], a[3]*c[3], a[3]*b[3]]
    center = reduced([sum(w*p[i] for w,p in zip(weights,(a,b,c)))
                      for i in range(3)] + [3*a[3]*b[3]*c[3]])
    scale = 1
    while True:
        scale *= 2
        h = scale**3
        candidate = reduced([center[i]*h + orientation*center[3]*scale**(2-i)
                             for i in range(3)] + [center[3]*h])
        if all(dot(coeff, candidate) > 0 for coeff in constraints):
            if all(dot(plane(*triple), candidate) for triple in combinations(points.values(), 3)):
                return candidate


def repair(old_path, apex, cap, tip):
    cells = [f | {apex} for f in old_path]
    owner, = [i for i, cell in enumerate(cells) if cap <= cell]
    opposite, = cells[owner] - cap
    new = [frozenset((*edge, tip, opposite)) for edge in combinations(sorted(cap), 2)]
    # The neighboring cells prescribe at most two distinct contact triangles.
    for order in permutations(new):
        path = cells[:owner] + list(order) + cells[owner+1:]
        if all(len(a & b) == 3 for a, b in pairwise(path)):
            assert len(set(path)) == len(cells) + 2
            return path, opposite
    raise AssertionError('one-flip path restoration failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coordinates', type=Path,
                        help='also construct the exact general-position realization and save JSON')
    args = parser.parse_args()
    data = json.loads((SOURCE / 'polytope.json').read_text())
    original = data['vertices']
    facets, blocks = make_sphere()
    hull, added = hull_after(original, facets, 6)
    sectors = [[frozenset(f) for f in facets[41*j:41*(j+1)] if 6 not in f] for j in range(4)]
    sectors[0].extend(map(frozenset, added))
    assert set().union(*map(set, sectors)) == set(map(frozenset, hull))
    patches = [set(map(frozenset, block)) for block in blocks]
    points = {i: (*p, 1) for i, p in enumerate(original) if i != 6}
    current = set(census(sectors, patches))
    assert current == {q for q, _, _ in STEPS}

    eligible = []
    for b, box in enumerate(sectors):
        for face in box:
            if not current & face:
                continue
            sub = [list(part) for part in sectors]
            sub[b].remove(face)
            if not find_path(sub, patches, -1):
                eligible.append(face)
    assert len(eligible) == 10
    assert current & set().union(*eligible) == {30,38,58,78}
    tip = 83
    for q, original_face, double in STEPS:
        face = frozenset(original_face)
        assert (face in eligible) != double
        for first in ([True, False] if double else [True]):
            tip += 1
            if not first:
                face = (face - {q}) | {tip-1}
            if args.coordinates:
                points[tip] = geometric_tip(points, sectors, face)
            if tip == 99:
                final_path, opposite = repair(observed[98], 98, face, tip)
            expand(sectors, patches, face, tip)
            if first:
                current.remove(q)
                if double:
                    current.add(tip)
            else:
                current.remove(tip-1)
            observed = census(sectors, patches)
            assert set(observed) == current
            print('stack', tip, 'on', sorted(face), 'successful apices', sorted(current))
    assert tip == 99 and not current
    print('one-flip mesh:', len(final_path), 'cells, new edge', sorted((99, opposite)))
    if args.coordinates:
        cap = frozenset((75,77,98))
        a,b,c = sorted(cap)
        signs = [dot(plane(points[99], points[opposite], points[i]), points[j])
                 for i,j in ((a,b),(b,c),(c,a))]
        assert min(signs) > 0 or max(signs) < 0
        faces = sorted(sorted(face) for box in sectors for face in box)
        sides = {}
        for cell in final_path:
            for opposite in cell:
                f = tuple(sorted(cell - {opposite}))
                side = dot(plane(*(points[i] for i in f)), points[opposite])
                assert side
                sides.setdefault(f, []).append(side)
        assert {f for f, vals in sides.items() if len(vals) == 1} == set(map(tuple, faces))
        assert all(len(vals) == 1 or (len(vals) == 2 and vals[0]*vals[1] < 0)
                   for vals in sides.values())
        args.coordinates.write_text(json.dumps({'homogeneous_points':points, 'facets':faces,
                                               'one_flip_cell_path':[sorted(t) for t in final_path]}) + '\n')


if __name__ == '__main__':
    main()
