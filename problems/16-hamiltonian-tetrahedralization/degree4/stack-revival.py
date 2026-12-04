"""Replay 53 cone revivals and their one-flip repairs after nested stacking."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, pairwise, permutations
import json
from pathlib import Path

from deletion84 import SOURCE, find_path, hull_after, make_sphere

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location('stack_loss', HERE/'stack-loss.py')
stack_loss = module_from_spec(spec)
spec.loader.exec_module(stack_loss)


def stack(faces, face, vertex):
    faces.remove(face)
    faces.update(frozenset((*edge, vertex)) for edge in combinations(sorted(face), 2))


def lift(path, face, vertex):
    index = path.index(face)
    triangles = [frozenset((*side, vertex)) for side in combinations(sorted(face), 2)]
    for order in permutations(triangles):
        if index and len(path[index-1] & order[0]) != 2:
            continue
        if index+1 < len(path) and len(path[index+1] & order[-1]) != 2:
            continue
        path[index:index+1] = order
        return
    raise AssertionError('triangle expansion failed')


def check_path(path, faces):
    assert len(path) == len(faces) and set(path) == faces
    assert all(len(f & g) == 2 for f,g in pairwise(path))


def main():
    points = json.loads((SOURCE/'polytope.json').read_text())['vertices']
    original, blocks = make_sphere()
    hull, added = hull_after(points, original, 6)
    sectors = [[frozenset(f) for f in original[41*j:41*(j+1)] if 6 not in f]
               for j in range(4)]
    sectors[0].extend(map(frozenset, added))
    guards = [set(map(frozenset, block)) for block in blocks]
    faces = set(map(frozenset, hull))
    assert len(faces) == 162 and set().union(*map(set,sectors)) == faces

    valid = {}
    for j, box in enumerate(sectors):
        for face in box:
            sub = [list(b) for b in sectors]
            sub[j].remove(face)
            path = find_path(sub, guards, -1)
            if path:
                check_path(path, faces - {face})
                valid[face] = path
    used = {frozenset(face) for _,face,_ in stack_loss.STEPS}
    available = sorted(set(valid) - used, key=sorted)
    assert (len(valid), len(used & set(valid)), len(available)) == (59, 6, 53)

    schedule = []
    vertex = 83
    for apex, labels, double in stack_loss.STEPS:
        face = frozenset(labels)
        vertex += 1
        stack(faces, face, vertex)
        schedule.append((face, vertex))
        if double:
            child = (face - {apex}) | {vertex}
            vertex += 1
            stack(faces, child, vertex)
            schedule.append((child, vertex))
    assert vertex == 99
    for next_face in available:
        witness = list(valid[next_face])
        for f, v in schedule:
            lift(witness, f, v)
        check_path(witness, faces - {next_face})
        vertex += 1
        first = vertex
        stack(faces, next_face, vertex)
        schedule.append((next_face, vertex))
        check_path(witness, {f for f in faces if first not in f})

        a,b,_ = sorted(next_face)
        child = frozenset((a,b,first))
        vertex += 1
        repaired, z = stack_loss.repair(witness, first, child, vertex)
        stack(faces, child, vertex)
        schedule.append((child, vertex))
        incidence = {}
        for tetrahedron in repaired:
            for side in combinations(sorted(tetrahedron), 3):
                incidence[side] = incidence.get(side,0) + 1
        assert set(incidence.values()) <= {1,2}
        assert {frozenset(side) for side,count in incidence.items() if count==1} == faces
    assert vertex == 205 and len(faces) == 406 and len(repaired) == 403
    print('59 traceable facet deletions, 6 previously used, 53 available.')
    print('53 verified unique-tip paths and 53 verified one-flip path repairs.')
    print('Final hull:',vertex,'vertices,',len(repaired),'cells in the repaired path,',
          'new edge',sorted((z,vertex)))


if __name__ == '__main__':
    main()
