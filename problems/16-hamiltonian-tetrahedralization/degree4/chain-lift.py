"""Verify path substitutions locally and on whole four-connected sphere fixtures."""
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

local_check = run_path(str(Path(__file__).resolve().parents[1] /
                           'factors' / 'strip_cones.py'))['check']


def triangle(*corners):
    return frozenset(corners)


def edges(faces):
    return {tuple(sorted(e)) for f in faces for e in combinations(f, 2)}


def split(faces, side, count):
    a, b = side
    old = {f for f in faces if a in f and b in f}
    assert len(old) == 2
    fresh = max(set.union(set(), *faces)) + 1
    rim = [a, *range(fresh, fresh+count), b]
    rows = {}
    for f in old:
        pole, = f - {a, b}
        rows[f] = [triangle(pole, x, y) for x,y in zip(rim, rim[1:])]
    return (faces-old).union(*rows.values()), rows


def spanning_orders(faces):
    neighbors = {f: {g for g in faces if len(f & g) == 2} for f in faces}

    def extend(order, unused):
        if not unused:
            if tuple(sorted(order[0])) < tuple(sorted(order[-1])):
                yield order
        else:
            for g in neighbors[order[-1]] & unused:
                yield from extend(order+[g], unused-{g})
    for f in faces:
        yield from extend([f], faces-{f})


def replace(order, rows):
    result = []
    i = 0
    while i < len(order):
        if order[i] not in rows:
            result.append(order[i])
            i += 1
            continue
        end = i+1
        while end < len(order) and order[end] in rows:
            end += 1
        patch = [t for old in order[i:end] for t in rows[old]]
        entry = order[i-1:i] if i else []
        exit_face = order[end:end+1]
        # Independent finite search through this single patch, preserving all
        # exterior transitions and the placement of this visit in the order.
        for perm in permutations(patch):
            chain = entry + list(perm) + exit_face
            if all(len(a & b) == 2 for a,b in zip(chain, chain[1:])):
                result.extend(perm)
                break
        else:
            raise AssertionError('a local visit could not be lifted')
        i = end
    return result


def fixture(size):
    return {triangle(p, i, (i+1) % size)
            for p in (size,size+1) for i in range(size)}


def verify(faces):
    sides = edges(faces)
    corners = set.union(set(), *faces)
    # In a triangulated sphere every nonfacial three-cycle is separating.
    assert all(frozenset(t) in faces or any(tuple(sorted(e)) not in sides
               for e in combinations(t,2)) for t in combinations(corners,3))
    orders = lifted = 0
    for apex in corners:
        allowed = {f for f in faces if apex not in f}
        expansions = [split(faces, side, 2) for side in sides if apex not in side]
        for order in spanning_orders(allowed):
            orders += 1
            for new_faces, rows in expansions:
                result = replace(order, rows)
                assert len(set(result)) == len(result)
                assert set(result) == {f for f in new_faces if apex not in f}
                assert all(len(a & b)==2 for a,b in zip(result,result[1:]))
                lifted += 1
    return orders, lifted


if __name__ == '__main__':
    ends = [set(s) for k in range(3) for s in combinations((0,2),k)]
    local = (sum(local_check(False, pair) for pair in product(ends,repeat=2))
             + sum(local_check(True,pair) for pair in product(ends[:3],repeat=2))
             + sum(local_check(False,[e]) for e in ends))
    # Splitting a pole-rim edge of the pentagonal bipyramid changes the
    # cyclic arrangement of degree-four vertices beyond a single equator.
    modified, _ = split(fixture(5), (0,5), 1)
    cases = [fixture(4),fixture(5),fixture(6),modified]
    tests = [verify(faces) for faces in cases]
    print(local, 'local contact patterns;', len(cases), 'sphere fixtures;',
          sum(a for a,b in tests), 'old orders;',
          sum(b for a,b in tests), 'verified lifted paths')
