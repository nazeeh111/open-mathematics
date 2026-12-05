"""Audit a prescribed facet-complement path collapsed onto each rim corner."""
import argparse
from collections import Counter
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, pairwise
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location('stack_revival', HERE/'stack-revival.py')
sr = module_from_spec(spec)
spec.loader.exec_module(sr)


def intact_runs(walk, apex, removed=()):
    runs, run = [], []
    for f in walk:
        if apex in f or f in removed:
            if run:
                runs.append(run)
                run = []
        else:
            run.append(f | {apex})
    if run:
        runs.append(run)
    return runs


def splice(pieces):
    ends = [(p[0], p[-1]) for p in pieces]
    next_piece = [[[2*j+direction for j, other in enumerate(ends) if j != i
                    for direction, target in enumerate(other) if len(cell & target) == 3]
                   for cell in pair] for i, pair in enumerate(ends)]

    @cache
    def visit(mark, left):
        if not left:
            return True
        i, direction = divmod(mark, 2)
        return any(visit(target, left ^ (1 << (target // 2)))
                   for target in next_piece[i][1-direction] if (left >> (target // 2)) & 1)
    return any(visit(mark, ((1 << len(ends))-1) ^ (1 << (mark // 2)))
               for mark in range(2*len(ends)))


def legal_flips(apex, faces, points):
    sides = {}
    for f in faces:
        if apex not in f:
            for edge in combinations(sorted(f), 2):
                sides.setdefault(edge, []).append(f)
    choices = []
    for (a,b), cells in sides.items():
        if len(cells) != 2:
            continue
        f,g = cells
        i, = f-{a,b}
        j, = g-{a,b}
        seam_edges = ((apex,a), (a,b), (b,apex))
        signs = [sr.stack_loss.dot(sr.stack_loss.plane(points[i],points[j],points[k]),points[l])
                 for k,l in seam_edges]
        if min(signs) > 0 or max(signs) < 0:
            choices.append(((f,g), [frozenset((i,j,*e)) for e in seam_edges]))
    return choices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coordinates', type=Path, help='JSON from stack-loss.py --coordinates')
    args = parser.parse_args()
    p = json.loads((sr.SOURCE/'polytope.json').read_text())['vertices']
    original, blocks = sr.make_sphere()
    hull, added = sr.hull_after(p,original,6)
    sectors = [[frozenset(f) for f in original[41*j:41*(j+1)] if 6 not in f] for j in range(4)]
    sectors[0].extend(map(frozenset, added))
    guards = [set(map(frozenset,b)) for b in blocks]
    faces = set(map(frozenset,hull))
    steps = []
    v = 83
    for apex, labels, double in sr.stack_loss.STEPS:
        f = frozenset(labels)
        v += 1
        sr.stack(faces,f,v)
        steps.append((f,v))
        if double:
            g = (f-{apex}) | {v}
            v += 1
            sr.stack(faces,g,v)
            steps.append((g,v))
    if args.coordinates:
        data = json.loads(args.coordinates.read_text())
        assert set(map(frozenset,data['facets'])) == faces
        points = {int(k): t for k,t in data['homogeneous_points'].items()}
    all_edges = {frozenset(e) for t in faces for e in combinations(t,2)}

    @cache
    def flips(v):
        return legal_flips(v,faces,points)

    totals, best, two = Counter(), Counter(), set()
    tests = ready = 0
    for j,box in enumerate(sectors):
        for f in box:
            if f not in faces:
                continue
            sub = [list(part) for part in sectors]
            sub[j].remove(f)
            w = sr.find_path(sub, guards, -1)
            if not w:
                continue
            for g, vertex in steps:
                sr.lift(w,g,vertex)
            sr.check_path(w,faces-{f})
            remaining = all_edges - {a & b for a,b in pairwise(w)}
            local = []
            for v in sorted(f):
                k = sum(v in edge and not edge<=f for edge in remaining)
                e = int(v in w[0])+int(v in w[-1])
                count = len(intact_runs(w,v))
                assert count == 2+k-e
                totals[count] += 1
                local.append(count)
                if count == 2:
                    two.add(v)
                if args.coordinates:
                    choices = flips(v)
                    tests += len(choices)
                    ready += any(splice(intact_runs(w,v,old)+[[tet] for tet in added_cells])
                                 for old,added_cells in choices)
            best[min(local)] += 1
    assert totals == {2:48,3:66,4:26,5:19} and best == {2:36,3:17} and len(two) == 33
    print('Corner path counts', dict(sorted(totals.items())), 'facet minima', dict(best))
    print('33 distinct corner apices with true minimum cover two.')
    if args.coordinates:
        assert ready == 0
        print(tests, 'legal strict flip instances; 0 of 159 prescribed traces repaired.')


if __name__ == '__main__':
    main()
