"""Exact predicates on positive homogeneous integer coordinates."""
from itertools import combinations


def det(a, b, c, d):
    i, j, k, l = a
    p, q, r, s = b
    t, u, v, w = c
    x, y, z, h = d
    return ((i*q-j*p)*(v*h-w*z) - (i*r-k*p)*(u*h-w*y)
            + (i*s-l*p)*(u*z-v*y) + (j*r-k*q)*(t*h-w*x)
            - (j*s-l*q)*(t*z-v*x) + (k*s-l*r)*(t*y-u*x))


def orient(rows, face):
    return det(*(rows[v] for v in face))


def sgn(x):
    return int(x > 0) - int(x < 0)


def supports(rows, facets):
    assert all(len(row) == 4 and row[-1] > 0 and
               all(type(v) is int for v in row) for row in rows)
    signs = []
    assert len(facets) == len(set(facets)) == 2*len(rows)-4
    for f in facets:
        side = {sgn(orient(rows, [*f, i])) for i in range(len(rows)) if i not in f}
        assert side == {1} or side == {-1}, (f, side)
        signs.append(next(iter(side)))
    return signs


def general(rows):
    return all(det(*t) for t in combinations(rows, 4))


def perturb(rows, pole, sign, scale):
    # At the pole move the first coordinate at first order.
    # The moment curve is used at second order, so all minors are
    # nonzero polynomials even for degeneracies away from the section.
    out = []
    for v, row in enumerate(rows):
        w = row[-1]
        xyz = [scale*scale*q + w*(v+1)**(i+1) for i, q in enumerate(row[:3])]
        if v == pole:
            xyz[0] += sign*scale*w
        out.append([*xyz, w])
    return out
