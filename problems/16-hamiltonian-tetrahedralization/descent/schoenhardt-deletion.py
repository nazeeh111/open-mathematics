"""A Hamiltonian mesh whose cap-tip-free subcomplex cannot extend after deletion."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from two_facets import cross, dot, facets

geometry = run_path(str(ROOT / "two-plane-join.py"))
enum = geometry["oracle"]
points = [
    (8, 0, 0),
    (-4, 4, 0),
    (-4, -4, 0),
    (8, -2, 4),
    (-1, 5, 4),
    (-7, -3, 4),
    (0, 0, -1),
]
cap = (0, 1, 2)
tip = 6
horns = frozenset(((0, 1, 3, 4), (1, 2, 4, 5), (0, 2, 3, 5)))
witness = [
    (0, 1, 3, 4),
    (0, 1, 3, 6),
    (0, 3, 5, 6),
    (3, 4, 5, 6),
    (1, 3, 4, 6),
    (1, 2, 4, 6),
    (1, 2, 4, 5),
    (2, 4, 5, 6),
    (0, 2, 5, 6),
    (0, 2, 3, 5),
]
repair = [
    (0, 1, 2, 6),
    (0, 1, 2, 3),
    (0, 1, 3, 4),
    (1, 2, 3, 4),
    (1, 2, 4, 5),
    (2, 3, 4, 5),
]


def all_meshes(vertices):
    t, compatible, interior, incidence = enum["complex_data"](vertices)
    return {
        frozenset(t[i] for i in mesh)
        for mesh in enum["triangulations"](compatible, interior, incidence)
    }


def volume(t):
    return enum["orient"](*(points[i] for i in t))


def lifting_row(t, k):
    d = volume(t)
    row = [0] * 7
    row[k] = d
    for j, v in enumerate(t):
        row[v] = -volume(t[:j] + (k,) + t[j + 1 :])
    # Set the first four affinely independent heights to zero by an affine
    # shift; scale the interpolation gap by a positive rational factor.
    factor = gcd(*row[4:]) * (1 if d > 0 else -1)
    return tuple(x // factor for x in row[4:])


def regular_heights(mesh):
    rows = sorted({lifting_row(t, k) for t in mesh for k in range(7) if k not in t})
    # Test vertices of the normalized system r.h >= 1. The three off-cell
    # conditions of any one tetrahedron have rank three modulo affine lifts.
    for x, y, z in combinations(rows, 3):
        yz, zx, xy = cross(y, z), cross(z, x), cross(x, y)
        determinant = dot(x, yz)
        if not determinant:
            continue
        # Cramer's rule, multiplying the height triple by |determinant|.
        h = tuple(
            sum(column) * (1 if determinant > 0 else -1) for column in zip(yz, zx, xy)
        )
        if all(dot(r, h) >= abs(determinant) for r in rows):
            heights = tuple(v // gcd(*h) for v in h)
            assert all(dot(r, heights) > 0 for r in rows)
            return heights
    return None


def main():
    assert all(volume(t) for t in combinations(range(7), 4))
    six = set(facets(points[:6]))
    seven = set(facets(points))
    assert len(six) == 8 and len(seven) == 10 and all(len(f) == 3 for f in six | seven)
    assert six - seven == {frozenset(cap)} and seven - six == {
        frozenset((*e, tip)) for e in combinations(cap, 2)
    }
    assert set().union(*six) == set(range(6)) and set().union(*seven) == set(range(7))
    geometry["verify"](points, witness)
    geometry["verify"](points, repair)
    assert frozenset(t for t in witness if tip not in t) == horns
    smaller = all_meshes(points[:6])
    larger = all_meshes(points)
    assert (len(smaller), len(larger)) == (6, 26)
    assert frozenset(witness) in larger and frozenset(repair) in larger
    assert all(enum["path_in_dual"](sorted(tets)) is not None for tets in larger)
    exposing = {m for m in larger if any(set(cap) <= set(t) for t in m)}
    assert exposing == {m | {(*cap, tip)} for m in smaller}
    blocked = {
        m
        for m in larger
        if not any({t for t in m if tip not in t} <= s for s in smaller)
    }
    assert blocked == {frozenset(witness)}
    assert Counter(len(s & horns) for s in smaller) == {1: 3, 2: 3}
    assert {horns - s for s in smaller if len(s & horns) == 2} == {
        frozenset((t,)) for t in horns
    }

    regular = {m for m in larger if regular_heights(m) is not None}
    assert larger - regular == blocked
    assert Counter(map(len, regular)) == {5: 3, 6: 6, 7: 7, 8: 6, 9: 3}
    bad_rows = [
        lifting_row(t, k)
        for t, k in [((0, 1, 3, 4), 5), ((0, 2, 3, 5), 4), ((1, 2, 4, 5), 3)]
    ]
    assert bad_rows == [(3, 2, 0), (2, -5, 0), (-5, 3, 0)] and all(
        sum(c) == 0 for c in zip(*bad_rows)
    )
    print(
        "25 regular lifts; the unique nonregular mesh is the unique incompatible deletion."
    )

    # A proposed owner of the top facet always duplicates one hull facet
    # already owned by a horn. Moreover it actually swallows part of the
    # old long diagonal indicated by the negative barycentric coordinate.
    for i, corner, diagonal_endpoint in [(0, 3, 1), (1, 4, 2), (2, 5, 0)]:
        tet = [i, 3, 4, 5]
        assert any(any(f <= set(tet) & set(h) for f in six) for h in horns)
        coefficients = [
            Fraction(volume(tet[:j] + [diagonal_endpoint] + tet[j + 1 :]), volume(tet))
            for j in range(4)
        ]
        assert sum(coefficients) == 1
        assert sorted(coefficients) == [
            Fraction(-20, 19),
            Fraction(8, 19),
            Fraction(12, 19),
            Fraction(1),
        ]
        assert coefficients[tet.index(corner)] < 0
    print(
        "All 26 full meshes are Hamiltonian; exactly one has nonextendable tip-free cells."
    )
    print("Six meshes retain 012: three retain one horn and three retain two.")
    print("Each pair of horns extends. All three skew long diagonals together do not.")


if __name__ == "__main__":
    main()
