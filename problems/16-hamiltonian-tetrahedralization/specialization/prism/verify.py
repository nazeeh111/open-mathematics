"""Specialization census for the eight diagonal choices of the triangular prism."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "obstruction"))
from enumerate import complex_data, orient, triangulations

LABELS = "abcABC"
RIM = ("ab", "bc", "ca")
QUADS = tuple(frozenset(e + e.upper()) for e in RIM)
BASE = {"a": (0,0,0), "b": (10,0,0), "c": (0,10,0),
        "A": (0,0,10), "B": (10,0,10), "C": (0,10,10)}


def coordinates(s, r, u, t):
    points = BASE.copy()
    points.update(A=(u*t,0,10), B=(10-s*t,s*t,10), C=(0,10+r*t,10))
    return points


def determinants(points):
    return {frozenset(q):orient(*(points[v] for v in q)) for q in combinations(LABELS,4)}


def families(points):
    cells, compatible, interior, incidence = complex_data([points[v] for v in LABELS])
    return {frozenset(frozenset(LABELS[v] for v in cells[i]) for i in ids)
            for ids in triangulations(compatible, interior, incidence)}


def boundary_triangles(family):
    incidence = Counter(frozenset(f) for t in family for f in combinations(t,3))
    return {f for f, n in incidence.items() if n == 1}


def diagonals(boundary):
    bits = []
    for e, q in zip(RIM, QUADS):
        pair = [f for f in boundary if f <= q]
        assert len(pair) == 2
        diag = pair[0] & pair[1]
        if diag == frozenset((e[0],e[1].upper())):
            bits.append('1')
        else:
            assert diag == frozenset((e[1],e[0].upper()))
            bits.append('0')
    return ''.join(bits)


def path_cycle(family):
    path = False
    for run in permutations(family):
        if all(len(a & b) == 3 for a,b in zip(run,run[1:])):
            path = True
            if len(run[0] & run[-1]) == 3:
                return True, True
    return path, False


def main():
    base = families(BASE)
    signs = determinants(BASE)
    assert {f for f,h in signs.items() if not h} == set(QUADS)
    assert len(base) == 6 and {len(t) for t in base} == {3}
    assert all(path_cycle(t) == (True,False) for t in base)
    old = {diagonals(boundary_triangles(t)):t for t in base}
    assert set(old) == {'001','010','011','100','101','110'}
    census = {}
    for s,r,u in product((-1,1),repeat=3):
        points = coordinates(s,r,u,1)
        end = determinants(points)
        mid = determinants(coordinates(s,r,u,Fraction(1,2)))
        for q in end:
            # A four-point determinant is quadratic at most: the moving
            # points lie on one horizontal plane and their velocities are horizontal.
            beta = 4*mid[q] - signs[q] - end[q]  # twice the middle Bernstein coefficient
            assert beta*end[q] > 0 and signs[q]*end[q] >= 0
        nearby = families(points)
        choices = {diagonals(boundary_triangles(t)) for t in nearby}
        assert len(choices) == 1
        choice = choices.pop()
        assert choice not in census
        predicted = {t | frozenset(q for q,a,b in zip(QUADS,prior,choice) if a != b)
                     for prior,t in old.items()}
        assert predicted == nearby
        histogram = Counter(len(t & set(QUADS)) for t in nearby)
        counts = Counter(path_cycle(t) for t in nearby)
        census[choice] = ((s,r,u), [histogram[k] for k in range(4)],
                          sum(v for (hp,_),v in counts.items() if hp),
                          sum(v for (_,hc),v in counts.items() if hc))
    assert len(census) == 8
    print("diagonals   (s,r,u)      # fillings with 0,1,2,3 slivers   HP   HC")
    for bits,(vel,hist,hp,hc) in sorted(census.items()):
        assert hist == ([0,3,3,0] if bits in ('000','111') else [1,2,2,1])
        assert (hp,hc) == (6,3)
        print(bits, vel, hist, hp, hc)


if __name__ == "__main__":
    main()
