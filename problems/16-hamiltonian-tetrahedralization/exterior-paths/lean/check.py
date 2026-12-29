"""Recheck the integral input, linear certificate, nine points and six deletion paths.

This independent verifier uses Python integer arithmetic and no Lean library.
Optional --instance compares against a project input. Optional --census checks
the count of incidence-regular fillings and their geometric compatibility.
"""
import argparse
import ast
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
XYZ = [(2, 2, -1), (5, 0, 0), (0, 5, 0), (0, 0, 0),
       (3, 2, 1), (3, -1, 2), (-1, 1, 2), (0, 0, 5)]
PAIRS = [(0, 3), (1, 4), (2, 7), (5, 6), (8, 9), (10, 11)]
CELLS = list(combinations(range(8), 4))
FACES = list(combinations(range(8), 3))


def literal(module, name):
    """Read an explicit list of tuples, numerals and lists from Lean source."""
    text = (ROOT / 'src' / (module + '.lean')).read_text()
    start = re.search(r'^def ' + name + r'\s*:[^\n=]*:=\s*(?=\[)', text, re.M)
    assert start, name
    data = text[start.end():]
    level = 0
    for i, char in enumerate(data):
        if char == '[':
            level += 1
        if char == ']':
            level -= 1
            if level == 0:
                return ast.literal_eval(data[:i + 1])
    raise ValueError(name)


def digits(face):
    return ''.join(map(str, face))


def sign(x):
    return int(x > 0) - int(x < 0)


def permutation_sign(p):
    return (-1) ** sum(a > b for i, a in enumerate(p) for b in p[i + 1:])


TERMS = [(permutation_sign(p), p) for p in permutations(range(4))]


def det4(rows):
    """Use the 24 terms of a homogeneous 4-by-4 determinant."""
    return sum(s * rows[a][0] * rows[b][1] * rows[c][2] * rows[d][3]
               for s, (a, b, c, d) in TERMS)


@lru_cache(None)
def determinant(indices):
    return det4([(1,) + XYZ[i] for i in indices])


DET = {c: determinant(c) for c in CELLS}
INC = {f: {c: sign(determinant((*f, next(iter(set(c) - set(f))))))
           for c in CELLS if set(f) <= set(c)} for f in FACES}
RHS = {f: next(iter(row.values())) if len(set(row.values())) == 1 else 0
       for f, row in INC.items()}
HULL = [f for f in FACES if RHS[f]]
MARKS = [(HULL[i], HULL[j]) for i, j in PAIRS]
VOLUME = sum(abs(determinant((*f, 0))) for f in HULL)


def contact(cell, m):
    return any(set(f) <= set(cell) for f in MARKS[m])


def capacity(cell):
    return min(2, sum(contact(cell, m) for m in range(len(MARKS))))


def loss(cell):
    return sum(set(f) <= set(cell) for f in HULL) - capacity(cell)


def check_input(filename):
    if filename:
        data = json.loads(filename.read_text())
        assert data['i'] == 3923
        assert data['points'] == list(map(list, XYZ))
        assert data['pairs'] == list(map(list, PAIRS))
        print('Matched the input for type 3923 in', filename)
    assert literal('EightPoints', 'points') == XYZ
    assert literal('EightPoints', 'marks') == MARKS
    assert len(DET) == 70 and min(map(abs, DET.values())) > 0
    assert len(INC) == 56 and all(len(row) == 5 for row in INC.values())
    assert len(HULL) == 12 and sorted(f for m in MARKS for f in m) == HULL
    for i in range(8):
        assert set.intersection(*(set(f) for f in HULL if i in f)) == {i}
    print('All 70 determinants nonzero. Absolute range',
          min(map(abs, DET.values())), max(map(abs, DET.values())))
    print('Twelve triangular facets', *map(digits, HULL))
    print('Per-cell capacities', dict(sorted(Counter(map(capacity, CELLS)).items())))


def check_dual():
    weights = dict(literal('EightObstruction', 'lossForm'))
    hull_form = dict(literal('EightObstruction', 'hullForm'))
    assert hull_form == {f: RHS[f] for f in HULL}
    assert len(weights) == 7 and sum(w * RHS[f] for f, w in weights.items()) == 3
    charged = literal('EightObstruction', 'charged')
    extra = literal('EightObstruction', 'exceptional')
    assert len(set(charged)) == 10 and len(set(extra)) == 7
    for t in CELLS:
        value = sum(w * INC[f].get(t, 0) for f, w in weights.items())
        assert loss(t) == int(t in charged)
        assert loss(t) - value == int(t in extra)
    print('Seven-face certificate has value 3',
          *[f'{w:+d}*{digits(f)}' for f, w in weights.items()])
    print('Loss cells', *map(digits, charged))
    print('Surplus cells', *map(digits, extra))
    return extra


def numerators(q, t):
    """Signed row-replacement determinants are proportional to barycentric weights."""
    rows = [(1,) + XYZ[i] for i in t]
    row = (q[3], *q[:3])
    return [sign(DET[t]) * det4(rows[:i] + [row] + rows[i + 1:]) for i in range(4)]


def check_probes(extra):
    probes = literal('EightPacking', 'probes')
    assert len(probes) == 9
    assert len({tuple(Fraction(x, q[3]) for x in q[:3]) for q, _ in probes}) == 9
    charged, interiors = Counter(), Counter()
    for q, claims in probes:
        assert q[3] > 0 and len({t for t, _ in claims}) == len(claims)
        coeff = {t: numerators(q, t) for t in CELLS}
        hits = [t for t in CELLS if min(coeff[t]) > 0]
        interiors.update(hits)
        for t, w in claims:
            assert len(w) == 4 and min(w) > 0 and t in hits
            assert all(n * sum(w) == a * sum(coeff[t]) for n, a in zip(coeff[t], w))
            assert all(q[k] * sum(w) == q[3] * sum(a * XYZ[i][k] for a, i in zip(w, t))
                       for k in range(3))
            charged[t] += 1
        print('Strict hits', q, *map(digits, hits))
    assert sum(charged.values()) == 50 and sum(interiors.values()) == 57
    for t in CELLS:
        assert charged[t] == capacity(t)
        assert interiors[t] == capacity(t) + int(t in extra)
    print('All 50 assigned slots verified. The other seven hits match the surplus.')


@lru_cache(None)
def separate(a, b):
    """Find linear forms with one weak sign on a and the reverse sign on b.

    Every nonshared vertex has a strict sign in at least one chosen form.
    Adding the consistently oriented forms gives strict signs everywhere
    except the shared vertices, certifying exactly their common face.
    """
    left, right = set(a), set(b)
    remaining = left ^ right
    for f in combinations(sorted(left | right), 3):
        values = {i: determinant((*f, i)) for i in left | right}
        if any(all(e * values[i] >= 0 for i in left) and all(e * values[i] <= 0 for i in right)
               for e in (1, -1)):
            remaining = {i for i in remaining if not values[i]}
            if not remaining:
                return True
    return False


def check_mesh(cells):
    assert len(set(cells)) == len(cells)
    for f, row in INC.items():
        assert sum(row.get(t, 0) for t in cells) == RHS[f]
        assert sum(t in row for t in cells) in ((1,) if RHS[f] else (0, 2))
    for a, b in combinations(sorted(cells), 2):
        assert separate(a, b), (a, b)
    # Cone hull facets from vertex zero. Incident facets have zero contribution.
    assert sum(abs(DET[t]) for t in cells) == VOLUME == 225


def connected(a, b):
    if type(a) == type(b) == tuple:
        return len(set(a) & set(b)) == 3
    if type(a) == type(b) == int:
        return False
    return contact(a, b) if type(a) == tuple else contact(b, a)


def check_deletions():
    src = (ROOT / 'src/EightTests.lean').read_text()
    names = {letter.upper(): ast.literal_eval(t)
             for letter, t in re.findall(r'^def (\w) : Tet := (\(.*\))', src, re.M)}
    assert list(names) == list('ABCDEF')
    witness = list(names.values())
    check_mesh(witness)
    assert sum(map(capacity, witness)) == 9
    lines = re.findall(r'^  \((\(\(\d,\d,\d\),\(\d,\d,\d\)\)), \[([^\]]+)\]', src, re.M)
    assert len(lines) == 6
    for m, (facepair, path) in enumerate(lines):
        assert ast.literal_eval(facepair) == MARKS[m]
        seq = [names[x] if x in names else int(x[2:]) for x in path.split(',')]
        assert len(seq) == 11 and set(seq) == set(witness) | (set(range(6)) - {m})
        assert all(connected(a, b) for a, b in zip(seq, seq[1:]))
    print('Six-cell witness', *map(digits, witness))
    print('15 pair separations. Six times hull volume', VOLUME)
    print('Capacity nine. All six one-deletion paths use valid face adjacencies.')

    cross = (ROOT / 'src/EightCrossing.lean').read_text()
    additions = re.findall(r'^  \(label (\d),label (\d),\[([^\]]+)\]', cross, re.M)
    assert len(additions) == 15
    assert {(int(a), int(b)) for a, b, _ in additions} == set(combinations(range(6), 2))
    for left, right, path in additions:
        seq = [names[x] if x in names else int(x[2:]) for x in path.split(',')]
        assert len(seq) == 12 and set(seq) == set(witness) | set(range(6))
        extra = [{a, b} for a, b in zip(seq, seq[1:]) if not connected(a, b)]
        assert extra == [{int(left), int(right)}]
    print('Any one of the 15 extra exterior edges gives a valid 12-vertex path.')


def census():
    """Grow one exposed oriented triangle at a time. The proof does not use this."""
    rows = {(f, s): {t for t in INC[f] if INC[f][t] == s} for f in FACES for s in (1, -1)}
    faces = {t: tuple(combinations(t, 3)) for t in CELLS}
    counts = Counter()
    seen = set()

    def extend(selected, pool, need):
        if not need:
            # Any extra cell needs an opposite owner at every face.
            # Repeated removal of unsupported cells exhausts the residue.
            residual = set(pool)
            while residual:
                t = next((t for t in residual if any(not (rows[f, -INC[f][t]] & residual)
                                                       for f in faces[t])), None)
                assert t is not None
                residual.remove(t)
            key = tuple(sorted(selected))
            assert key not in seen
            seen.add(key)
            check_mesh(key)
            counts[sum(map(capacity, key))] += 1
            return
        f, s = min(sorted(need), key=lambda row: len(rows[row] & pool))
        for t in sorted(rows[f, s] & pool):
            updated = set(need)
            left = set(pool)
            for h in faces[t]:
                side = INC[h][t]
                left -= rows[h, side]
                if (h, side) in updated:
                    updated.remove((h, side))
                else:
                    assert not RHS[h] and (h, -side) not in updated
                    updated.add((h, -side))
            extend(selected + [t], left, updated)

    extend([], set(CELLS), {(f, RHS[f]) for f in HULL})
    assert counts == {6: 5, 7: 18, 8: 49, 9: 56}
    print('Optional incidence census', dict(sorted(counts.items())), len(seen), 'cell sets')
    print('All census entries pass the separation and volume tests.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', type=Path)
    parser.add_argument('--census', action='store_true')
    args = parser.parse_args()
    check_input(args.instance)
    check_probes(check_dual())
    check_deletions()
    if args.census:
        census()
