#!/usr/bin/env python3
"""Check a parametric drawing of K3,4 plus a matching in the four-vertex side.

The positive slopes form one gap of the normalized pentagon palette. Its
order-five projective symmetry is transitive on the gaps, so this construction
gives a drawing with the pentagon palette plus any distinct sixth direction.
"""

from itertools import combinations

from search import ONE, PENTAGON, PHI, ZERO, add, mul, sign, sub


# Coordinates are affine polynomials in the extra slope t, in ascending order.
PHI_SQUARED = add(PHI, ONE)
NEG_PHI = sub(ZERO, PHI)
POINTS = (
    ((ZERO, ZERO), (ZERO, ZERO)),
    ((ONE, ZERO), (ZERO, ONE)),
    ((ONE, ZERO), (ZERO, ZERO)),
    ((ZERO, ZERO), (PHI, ONE)),
    ((NEG_PHI, NEG_PHI), (PHI_SQUARED, PHI_SQUARED)),
    ((ZERO, NEG_PHI), (PHI, PHI_SQUARED)),
    ((NEG_PHI, NEG_PHI), (PHI, ONE)),
)
EDGES = [(0, 1), (5, 6)] + [(u, v) for u in (0, 1, 5, 6) for v in (2, 3, 4)]


def affine_vector(vector):
    return tuple((coordinate, ZERO) for coordinate in vector)


def subtract_points(p, q):
    return tuple(tuple(sub(a, b) for a, b in zip(x, y)) for x, y in zip(p, q))


def product(p, q):
    return mul(p[0], q[0]), add(mul(p[0], q[1]), mul(p[1], q[0])), mul(p[1], q[1])


def determinant(p, q):
    return tuple(sub(a, b) for a, b in zip(product(p[0], q[1]), product(p[1], q[0])))


def dot(p, q):
    return tuple(add(a, b) for a, b in zip(product(p[0], q[0]), product(p[1], q[1])))


def same_sign(coefficients):
    """Certify that this polynomial has a strict, constant sign for t > 0."""
    signs = {sign(coefficient) for coefficient in coefficients} - {0}
    return len(signs) == 1


def positive(coefficients):
    signs = {sign(coefficient) for coefficient in coefficients} - {0}
    return signs == {1}


def verify():
    directions = tuple(map(affine_vector, PENTAGON)) + (((ONE, ZERO), (ZERO, ONE)),)
    used = set()
    for p, q in combinations(POINTS, 2):
        assert any(map(same_sign, subtract_points(p, q)))
    for u, v in EDGES:
        p, q = POINTS[u], POINTS[v]
        vector = subtract_points(q, p)
        direction, = (
            i for i, d in enumerate(directions) if determinant(vector, d) == (ZERO,) * 3
        )
        used.add(direction)
        for w, r in enumerate(POINTS):
            if w in (u, v):
                continue
            a, b = subtract_points(p, r), subtract_points(q, r)
            # A nonzero determinant excludes the supporting line. If the
            # points are collinear, positive dot product places r outside pq.
            assert same_sign(determinant(a, b)) or positive(dot(a, b)), (u, v, w)
    assert used == set(range(6))


if __name__ == "__main__":
    verify()
    print("Verified all six slopes and properness for every real t > 0.")
